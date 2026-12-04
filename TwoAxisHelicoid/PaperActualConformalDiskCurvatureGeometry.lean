import TwoAxisHelicoid.PaperLocalCompactPhysicalGaussChart
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
import TwoAxisHelicoid.MinimalNonpositiveCurvature
import TwoAxisHelicoid.OriginalCurvatureBlowup

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The Cartesian immersion of an actual conformal disk in Euclidean space. -/
def physicalDiskCartesian (Z:ℂ→E3)(q:cm1OpenDisk 1):Fin 3→ℝ:=surfaceCartesianEquiv (Z q)

/-- Harmonicity and conformal regularity supply the entire ordinary
induced metric and nonpositive sectional curvature on this open disk. -/
theorem actual_conformal_disk_curvature_geometry (Z:ℂ→E3)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)):
    let Y:=physicalDiskCartesian Z
    ∃g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1),ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y ∧
    (∀(q:cm1OpenDisk 1)(v w:TangentSpace 𝓘(ℝ,ℂ) q),inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q w)=g.inner q v w) ∧
    (∀q,RegularImmersionChart Y (chartAt ℂ q)) ∧
    (∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) ∧
    ∀(q:cm1OpenDisk 1)(v w:TangentSpace 𝓘(ℝ,ℂ) q),g.inner q (riemannOp (LeviCivita g) q v w w) v≤0:=by
  intro Y
  let D:=cm1OpenDisk 1
  have reg:∀z∈D,Injective (fderiv ℝ Z z):=fun z h=>(geo z h).2.2
  have smoothCart(z:ℂ)(hz:z∈D):ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) z:=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have sm:ContDiffOn ℝ ∞ Z D:=by
    intro z hz
    have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ Z)=Z:=funext fun _=>surfaceEuclidean_toCartesian _
    exact eq ▸ (coordinateToEuclidean.contDiff.contDiffAt.comp z (smoothCart z hz)).contDiffWithinAt
  let g:=euclideanChartMetric D Z sm reg
  have smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y:=
    surfaceCartesianEquiv.contDiff.contMDiff.comp (euclidean_chart_restriction_smooth D Z sm)
  have cart(z:ℂ)(hz:z∈D):ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) z:=
    surfaceCartesianEquiv.contDiff.contDiffAt.comp z (sm.contDiffAt (D.isOpen.mem_nhds hz))
  have metric(q:D)(v w:TangentSpace 𝓘(ℝ,ℂ) q):inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q w)=g.inner q v w:=by
    have eq:coordinateToEuclidean ∘ Y=(fun p:D=>Z p):=funext fun p=>surfaceEuclidean_toCartesian _
    rw [eq];rfl
  refine ⟨g,smooth,metric,?_,?_,?_⟩
  · intro p
    apply open_surface_regular_atlas D cart _ p
    intro z hz
    have d:HasFDerivAt Z (fderiv ℝ Z z) z:=((sm.contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [(surfaceCartesianEquiv.hasFDerivAt.comp z d).fderiv]
    exact surfaceCartesianEquiv.injective.comp (reg _ hz)
  · intro p
    apply open_surface_minimal_atlas D (X:=surfaceCartesianEquiv ∘ Z) _ p
    intro z hz
    have coords:=euclidean_coordinate_data_of_harmonic_conformal (geo z hz).1 (geo z hz).2.1
    obtain ⟨equal,orth⟩:=(conformalCoordinateDerivatives_iff_dot ((cart z hz).differentiableAt (by simp))).mp coords.2
    exact conformal_harmonic_coordinate_mean_curvature_zero ((geo z hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap) rfl equal.symm orth
  · exact conformal_chart_nonpositive_curvature D sm (fun z h=>(geo z h).1) (fun z h=>(geo z h).2.1) reg

/-- Rigid ambient rotations preserve the actual curvature scale of the
immersed disk, by equality of the induced metrics. -/
theorem physical_disk_curvature_rotation (Z:ℂ→E3)(O:E3≃ₗᵢ[ℝ]E3)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (p:cm1OpenDisk 1):surfaceCurvatureScale (physicalDiskCartesian (O ∘ Z)) p=surfaceCurvatureScale (physicalDiskCartesian Z) p:=by
  let D:=cm1OpenDisk 1
  let Y:=physicalDiskCartesian Z
  let Y':=physicalDiskCartesian (O ∘ Z)
  obtain ⟨g,sm,metric,reg,_,_⟩:=actual_conformal_disk_curvature_geometry Z geo
  obtain ⟨_,sm',_,reg',_,_⟩:=actual_conformal_disk_curvature_geometry (O ∘ Z) (fun z hz=>rotated_physical_harmonic_conformal_immersion O
    (geo z hz).1 (geo z hz).2.1 (geo z hz).2.2)
  have written(V:ℂ→E3):coordinateToEuclidean ∘ physicalDiskCartesian V=(fun q:D=>V q):=funext fun q=>surfaceEuclidean_toCartesian _
  have jet(V:ℂ→E3)(q:D):mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ physicalDiskCartesian V) q=fderiv ℝ V (q:ℂ):=by
    rw [written V,mfderiv_restrict_open,mfderiv_eq_fderiv]
    ext v;rfl
  have actual(q:D)(v w:TangentSpace 𝓘(ℝ,ℂ) q):inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y') q v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y') q w)=g.inner q v w:=by
    rw [←metric q v w]
    rw [jet (O ∘ Z) q,jet Z q]
    let T:=O.toContinuousLinearEquiv.toContinuousLinearMap
    have der:fderiv ℝ (O ∘ Z) (q:ℂ)=T.comp (fderiv ℝ Z q):=(T.hasFDerivAt.comp _ ((geo _ q.property).1.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [der]
    exact O.inner_map_map _ _
  exact (minimal_nonpos_curv_scale_eq g sm' actual p (reg' p)).trans (minimal_nonpos_curv_scale_eq g sm metric p (reg p)).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_disk_curvature_rotation
