import TwoAxisHelicoid.PaperHalfspaceLocalPullback
import TwoAxisHelicoid.PaperHalfspaceHeightMetric
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.PaperHalfspaceCenteredChart

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every connected smooth minimal immersion with positive height and
complete radially rescaled first fundamental form admits a smooth universal
cover from the real plane. Its original coordinates may be arbitrary and
the original induced metric may be incomplete. -/
theorem radial_complete_positive_minimal_immersion_plane_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
    (Y : M → Fin 3 → ℝ) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (im : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (T : E3 →L[ℝ] ℝ) (unit : ‖T‖≤1) (positive : ∀ p,0<T (coordinateToEuclidean (Y p)))
    (g rad : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual : ∀ p v w, g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (form : ∀ p v w,rad.inner p v w=(‖coordinateToEuclidean (Y p)‖^2)⁻¹*g.inner p v w)
    (complete : RiemannianMetricComplete rad) :
    ∃ F : ℂ → M, Surjective F ∧ IsCoveringMap F ∧ IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := by
  let X := coordinateToEuclidean ∘ Y
  have sx : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X := coordinateToEuclidean.contDiff.contMDiff.comp sm
  have regular := smooth_surface_regular_manifold_chart sm im
  obtain ⟨k,ck,metric⟩ := complete_height_metric_of_complete_radial_metric g rad complete X sx form T unit positive
  have K (q : M) : surfaceGaussianCurvature k q ≤ 0 := by
    obtain ⟨c,src,center,cm,iso⟩ := centered_real_minimal_isothermal_chart regular minimal q
    have target : (0:ℂ)∈c.target := center ▸ c.map_source src
    obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds target)
    let Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞ :=
      {toPartialEquiv:=c.symm.toPartialEquiv,open_source:=c.open_target,open_target:=c.open_source,
       contMDiffOn_toFun:=contMDiffOn_symm_of_mem_maximalAtlas cm,contMDiffOn_invFun:=contMDiffOn_of_mem_maximalAtlas cm}
    have inc : (cm1OpenDisk r:Set ℂ) ⊆ Φ.source := ball
    have data := real_minimal_isothermal_chart_harmonic sm im minimal iso
    have geo (z : ℂ) (h : z∈cm1OpenDisk r) := physical_geometry_of_harmonic_immersion_chart c data (ball h)
    let base : cm1OpenDisk r := ⟨0,mem_ball_self rp⟩
    have orig : Φ (base:ℂ)=q := by change c.symm 0=q; rw [←center,c.left_inv src]
    rw [←orig]
    exact height_rescaled_curvature_at_physical_disk X sx T positive k (fun y v w => (metric y v w).trans
      (congrArg (fun t:ℝ => ((T (X y))^2)⁻¹*t) (actual y v w))) Φ inc
      (fun z h => (geo z h).1) (fun z h => (geo z h).2.1) (fun z h => (geo z h).2.2) base
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let F := framedExpMap k p
  obtain ⟨cover,loc⟩ := complete_nonpositive_leaf_plane_cover k ck p
    (fun z => intrinsic_leaf_sectional_nonpos_of_gaussian k z (K z))
  refine ⟨F,?_,cover,loc⟩
  intro q
  obtain ⟨γ⟩ := PathConnectedSpace.joined (F 0) q
  obtain ⟨η,lifts,_⟩ := cover.exists_path_lifts γ.toContinuousMap 0 γ.source
  exact ⟨η 1,(congrFun lifts 1).trans γ.target⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_complete_positive_minimal_immersion_plane_cover
