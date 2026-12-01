import TwoAxisHelicoid.SharpSurfaceProjectedSegments
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

/-! Actual unit-time curves with acceleration bounded by the genuine
minimal principal curvature bound, constructed from a closed immersion. -/
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

theorem minimal_surface_sharp_tangent_segments {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {X : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding X)
    (regular : ∀ q,RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {B : ℝ} (positive : 0 ≤ B) (curvature : ∀ q,surfaceCurvatureScale X q ≤ B) :
    HasUnitTangentSegments (coordinateToTube ∘ X)
      (fun q=>coordinateToTube.comp (fderiv ℝ (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) ∅ B := by
  have shape : HasBoundedSurfaceWeingarten X (fun q=>chartAt ℂ q) ∅ B := by
    apply bounded_surface_weingarten_of_cross (fun q=>mem_chart_source ℂ q) regular
    intro q _
    exact (regular_minimal_chart_scale_bound_iff (regular q)
      ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (minimal q)).mpr (curvature q)
  exact actual_surface_unit_tangent_segments_sharp X embedded (fun q=>chartAt ℂ q)
    (fun q=>mem_chart_source ℂ q) regular positive shape

theorem tube_surface_unit_curve_travel {M : Type*} {X : M → Fin 3 → ℝ}
    {γ : ℝ → M} {w : ℝ → HelicoidTubeCoordinates} {q : M}
    (start : γ 0=q)
    (derivative : ∀ t∈Icc (0:ℝ) 1,HasDerivAt ((coordinateToTube ∘ X) ∘ γ) (w t) t)
    (speed : ∀ t∈Icc (0:ℝ) 1,(∑ i,(tubeCartesian (w t) i)^2) ≤ 1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    dist (coordinateToEuclidean (X (γ t))) (coordinateToEuclidean (X q)) ≤ t := by
  have hd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt (fun r=>coordinateToEuclidean (X (γ r)))
        (coordinateToEuclidean (tubeCartesian (w s))) s := by
    simpa only [Function.comp_def,tubeCartesian_coordinateToTube] using
      coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt s (tubeCartesian_hasDerivAt (derivative s hs))
  have bound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖coordinateToEuclidean (tubeCartesian (w s))‖ ≤ 1 := by
    have sq : ‖coordinateToEuclidean (tubeCartesian (w s))‖^2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact speed s hs
    nlinarith [norm_nonneg (coordinateToEuclidean (tubeCartesian (w s)))]
  simpa only [start,dist_eq_norm,one_mul,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs=>(hd s hs).hasDerivWithinAt)
      (fun s hs=>bound s (Ico_subset_Icc_self hs)) t ht

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.minimal_surface_sharp_tangent_segments
#print axioms TwoAxisHelicoid.tube_surface_unit_curve_travel
