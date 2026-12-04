import TwoAxisHelicoid.PaperMorreyClosedPhysicalDisk
import TwoAxisHelicoid.StableInteriorCurvature

noncomputable section
set_option maxHeartbeats 900000
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Bundle Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

def PhysicalStableHeightDisk.ordinaryMetric {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1):=euclideanChartMetric (cm1OpenDisk 1) Y.X Y.smooth Y.regular

def PhysicalStableHeightDisk.cartesian {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1):Fin 3→ℝ:=
  surfaceCartesianEquiv (Y.X p)

theorem PhysicalStableHeightDisk.cartesian_smooth {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y.cartesian :=
  surfaceCartesianEquiv.contDiff.contMDiff.comp (euclidean_chart_restriction_smooth (cm1OpenDisk 1) Y.X Y.smooth)

theorem PhysicalStableHeightDisk.cartesian_isometric {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T)
    (x:cm1OpenDisk 1) (v w:TangentSpace 𝓘(ℝ,ℂ) x) :
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y.cartesian) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y.cartesian) x w)=Y.ordinaryMetric.inner x v w := by
  have actual:coordinateToEuclidean ∘ Y.cartesian=(fun z:cm1OpenDisk 1=>Y.X z):=by funext u;exact surfaceEuclidean_toCartesian _
  rw [actual]
  rfl

private theorem cartesian_disk_smooth_at {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) (z:ℂ)(hz:z∈cm1OpenDisk 1):
    ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Y.X) z:=
    surfaceCartesianEquiv.contDiff.contDiffAt.comp z (Y.smooth.contDiffAt ((cm1OpenDisk 1).isOpen.mem_nhds hz))

theorem PhysicalStableHeightDisk.cartesian_regular {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T)
    (p:cm1OpenDisk 1):RegularImmersionChart Y.cartesian (chartAt ℂ p):=by
  apply open_surface_regular_atlas (cm1OpenDisk 1) (cartesian_disk_smooth_at Y) _ p
  intro z hz
  have d:HasFDerivAt Y.X (fderiv ℝ Y.X z) z:=((Y.smooth.contDiffAt ((cm1OpenDisk 1).isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  rw [(surfaceCartesianEquiv.hasFDerivAt.comp z d).fderiv]
  exact surfaceCartesianEquiv.injective.comp (Y.regular _ hz)

theorem PhysicalStableHeightDisk.cartesian_minimal {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T)
    (p:cm1OpenDisk 1):coordinateMeanCurvature (Y.cartesian ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=by
  apply open_surface_minimal_atlas (cm1OpenDisk 1) (X:=surfaceCartesianEquiv ∘ Y.X) _ p
  intro z hz
  have coords:=euclidean_coordinate_data_of_harmonic_conformal (Y.harmonic z hz) (Y.conformal z hz)
  obtain ⟨equal,orth⟩:=(conformalCoordinateDerivatives_iff_dot ((cartesian_disk_smooth_at Y z hz).differentiableAt (by simp))).mp coords.2
  exact conformal_harmonic_coordinate_mean_curvature_zero ((Y.harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap)
    rfl equal.symm orth

theorem PhysicalStableHeightDisk.ordinary_nonpositive {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T)
    (p:cm1OpenDisk 1) (v w:TangentSpace 𝓘(ℝ,ℂ) p):Y.ordinaryMetric.inner p (riemannOp (LeviCivita Y.ordinaryMetric) p v w w) v≤0:=
  conformal_chart_nonpositive_curvature (cm1OpenDisk 1) Y.smooth Y.harmonic Y.conformal Y.regular p v w

/-- All ordinary intrinsic points of radius R from a spatial center
have curvature uniformly bounded by 2C/R whenever the actual physical
boundary is more than 2R from that center. -/
theorem PhysicalClosedHeightDisk.curvature_bound_away_from_actual_boundary
    {T:E3→L[ℝ]ℝ} (Y:PhysicalClosedHeightDisk T) (p:cm1OpenDisk 1) {R:ℝ} (rp:0<R)
    (boundary:∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → 2*R<dist (Y.extension w) (Y.X p)) :
    IsCompact {q|riemannianEDistOf Y.ordinaryMetric p q≤ENNReal.ofReal (2*R)} ∧
      ∀ q:cm1OpenDisk 1,riemannianEDistOf Y.ordinaryMetric p q≤ENNReal.ofReal R →
        surfaceCurvatureScale Y.cartesian q≤2*universalStableCurvatureConstant/R := by
  let D:=cm1OpenDisk 1
  have sx:=euclidean_chart_restriction_smooth D Y.X Y.smooth
  have short:=isometric_immersion_edist_le_pullback Y.ordinaryMetric sx (fun x v=>by rfl)
  have compact:=compact_intrinsic_subdisk_of_boundary_distance D rfl Y.extension Y.ordinaryMetric
    (fun q:D=>Y.X q) (fun q hq=>Y.agree ⟨q,hq⟩) short p (by positivity : 0≤2*R)
    (by simp : dist (Y.X p) (Y.X p)+2*R≤2*R) boundary
  exact ⟨compact,fun _ hq=>stable_immersed_inner_ball_curvature Y.ordinaryMetric Y.cartesian_smooth Y.cartesian_isometric Y.cartesian_regular Y.cartesian_minimal Y.ordinary_nonpositive Y.stable p rp compact hq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalClosedHeightDisk.curvature_bound_away_from_actual_boundary
