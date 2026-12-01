import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.EmbeddedCurvaturePointPicking
import TwoAxisHelicoid.PhysicalMinimalSimilarity
import TwoAxisHelicoid.PositionalBoundedCurvatureGraph

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold

/-- Curvature in the same physical pitch normalization as the end-bound
predicate used by the original-conjecture reduction. -/
noncomputable def OriginalSmoothHelicoid.physicalCurvatureScale (s : OriginalSmoothHelicoid) :
    s.carrier → ℝ :=
  surfaceCurvatureScale (centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position)

theorem OriginalSmoothHelicoid.physicalCurvatureScale_continuous (s : OriginalSmoothHelicoid) :
    Continuous s.physicalCurvatureScale := by
  obtain ⟨_, regular, minimal⟩ := physical_frame_regular_minimal s
  exact surfaceCurvatureScale_continuous regular minimal

/-- The scalar bound is exactly the existing physical end-shape bound,
not a newly imposed replacement for it. -/
theorem original_end_curvature_iff_scalar_bound (s : OriginalSmoothHelicoid) :
    HasBoundedPhysicalEndCurvature s ↔
      ∃ (K : Set s.carrier) (B : ℝ), IsCompact K ∧ 0 ≤ B ∧
        ∀ q ∉ K, s.physicalCurvatureScale q ≤ B := by
  obtain ⟨_, regular, minimal⟩ := physical_frame_regular_minimal s
  constructor
  · rintro ⟨K, B, compact, positive, bound⟩
    refine ⟨K, B, compact, positive, ?_⟩
    intro q outside
    exact (regular_minimal_chart_scale_bound_iff (regular q)
      ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (minimal q)).mp (bound q outside)
  · rintro ⟨K, B, compact, positive, bound⟩
    refine ⟨K, B, compact, positive, ?_⟩
    intro q outside
    exact (regular_minimal_chart_scale_bound_iff (regular q)
      ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (minimal q)).mpr (bound q outside)

/-- Negating the desired bound gives large actual curvature arbitrarily
far out in the normalized physical image. Compactness is supplied by the
original proper embedding. -/
theorem original_unbounded_curvature_escapes (s : OriginalSmoothHelicoid)
    (unbounded : ¬ HasBoundedPhysicalEndCurvature s) :
    let X := coordinateToEuclidean ∘ centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    ∀ A B : ℝ, ∃ q : s.carrier, A ≤ ‖X q‖ ∧ B < s.physicalCurvatureScale q := by
  intro X A B
  have closed : IsClosedEmbedding X :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (physical_frame_regular_minimal s).1
  by_contra! noPoint
  apply unbounded
  apply (original_end_curvature_iff_scalar_bound s).mpr
  let K := X ⁻¹' closedBall 0 (max A 0)
  refine ⟨K, max B 0, closed.isProperMap.isCompact_preimage (isCompact_closedBall _ _),
    le_max_right _ _, ?_⟩
  intro q outside
  have far : max A 0 < ‖X q‖ := by
    by_contra! near
    exact outside (mem_closedBall_zero_iff.mpr near)
  exact (noPoint q ((le_max_left A 0).trans far.le)).trans (le_max_left B 0)

/-- The actual original surface supplies all assumptions of the weighted
point-selection argument. If its desired end-curvature bound failed, this
would produce escaping points and increasingly large controlled balls in
curvature units. Excluding the resulting blow-up remains a separate task. -/
theorem original_unbounded_curvature_point_selection (s : OriginalSmoothHelicoid)
    (unbounded : ¬ HasBoundedPhysicalEndCurvature s) :
    let X := coordinateToEuclidean ∘ centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    let κ := s.physicalCurvatureScale
    ∃ (p : ℕ → s.carrier) (r : ℕ → ℝ),
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ (n : ℝ) ≤ ‖X (p n)‖ ∧
        (n : ℝ) + 1 ≤ r n * κ (p n) ∧ 0 < κ (p n) ∧
        ∀ y : s.carrier, dist (X y) (X (p n)) ≤ r n → κ y ≤ 2 * κ (p n)) ∧
      Tendsto (fun n => ‖X (p n)‖) atTop atTop ∧
      Tendsto (fun n => r n * κ (p n)) atTop atTop ∧
      Tendsto (fun n => κ (p n)) atTop atTop := by
  intro X κ
  exact closed_embedding_unbounded_point_selection
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (physical_frame_regular_minimal s).1)
    s.physicalCurvatureScale_continuous (original_unbounded_curvature_escapes s unbounded)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.OriginalSmoothHelicoid.physicalCurvatureScale_continuous
#print axioms TwoAxisHelicoid.original_end_curvature_iff_scalar_bound
#print axioms TwoAxisHelicoid.original_unbounded_curvature_escapes
#print axioms TwoAxisHelicoid.original_unbounded_curvature_point_selection
