import TwoAxisHelicoid.OriginalCurvaturePointSelection
import TwoAxisHelicoid.CurvatureScaleDilation

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold

/-- The actual translated and dilated immersion, with no change to its
underlying surface or its real smooth atlas. -/
noncomputable def centeredCurvatureDilation {M : Type*}
    (Y : M → Fin 3 → ℝ) (p : M) (a : ℝ) : M → Fin 3 → ℝ :=
  fun q => a • (Y q - Y p)

theorem centeredCurvatureDilation_center {M : Type*}
    (Y : M → Fin 3 → ℝ) (p : M) (a : ℝ) :
    centeredCurvatureDilation Y p a p = 0 := by
  simp [centeredCurvatureDilation]

theorem centeredCurvatureDilation_closedEmbedding {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (p : M) {a : ℝ} (positive : 0 < a) :
    IsClosedEmbedding (centeredCurvatureDilation Y p a) := by
  exact ((Homeomorph.addRight (-Y p)).trans
    (Homeomorph.smulOfNeZero a positive.ne')).isClosedEmbedding.comp embedded

theorem centeredCurvatureDilation_euclidean_length {M : Type*}
    (Y : M → Fin 3 → ℝ) (p q : M) {a : ℝ} (positive : 0 < a) :
    ‖coordinateToEuclidean (centeredCurvatureDilation Y p a q)‖ =
      a * dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) := by
  rw [centeredCurvatureDilation, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos positive, map_sub, dist_eq_norm]

theorem centeredCurvatureDilation_curvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p q : M) {a : ℝ} (positive : 0 < a) :
    surfaceCurvatureScale (centeredCurvatureDilation Y p a) q =
      surfaceCurvatureScale Y q / a :=
  minimal_chart_curvature_scale_positive_dilation (regular q)
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (minimal q) positive (Y p)

/-- If the original surface had unbounded end curvature, it would give
actual rescaled smooth minimal embeddings with curvature one at their
centers and curvature at most two on balls whose radii tend to infinity.
The conclusion concerns the geometric curvature computed from derivatives,
not an abstract function chosen to satisfy these numerical inequalities.

This is a blow-up construction. A geometric contradiction for this sequence
is still required to prove the desired original end-curvature bound. -/
theorem original_unbounded_curvature_blowup (s : OriginalSmoothHelicoid)
    (unbounded : ¬ HasBoundedPhysicalEndCurvature s) :
    let Y := centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    ∃ (p : ℕ → s.carrier) (a R : ℕ → ℝ),
      (∀ n, 0 < a n ∧ 0 < R n ∧ (n : ℝ) + 1 ≤ R n ∧
        let Z := centeredCurvatureDilation Y (p n) (a n)
        IsClosedEmbedding Z ∧ Z (p n) = 0 ∧
        (∀ q, RegularImmersionChart Z (chartAt ℂ q)) ∧
        (∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
        surfaceCurvatureScale Z (p n) = 1 ∧
        ∀ q, ‖coordinateToEuclidean (Z q)‖ ≤ R n → surfaceCurvatureScale Z q ≤ 2) ∧
      Tendsto (fun n => ‖coordinateToEuclidean (Y (p n))‖) atTop atTop ∧
      Tendsto a atTop atTop ∧ Tendsto R atTop atTop := by
  intro Y
  obtain ⟨p, r, selected, escape, radii, scales⟩ :=
    original_unbounded_curvature_point_selection s unbounded
  let a : ℕ → ℝ := fun n => s.physicalCurvatureScale (p n)
  let R : ℕ → ℝ := fun n => r n * a n
  obtain ⟨embedded, regular, minimal⟩ := physical_frame_regular_minimal s
  refine ⟨p, a, R, ?_, escape, scales, radii⟩
  intro n
  obtain ⟨rp, _, _, radius, ap, bound⟩ := selected n
  refine ⟨ap, mul_pos rp ap, radius, ?_⟩
  let Z := centeredCurvatureDilation Y (p n) (a n)
  refine ⟨centeredCurvatureDilation_closedEmbedding embedded (p n) ap,
    centeredCurvatureDilation_center Y (p n) (a n),
    fun q => regular_chart_positive_dilation (regular q) ap (Y (p n)),
    fun q => coordinate_minimal_dilation_translation ap.ne' (Y (p n)) (minimal q), ?_, ?_⟩
  · rw [centeredCurvatureDilation_curvature regular minimal (p n) (p n) ap]
    exact div_self ap.ne'
  · intro q near
    have nearOriginal : dist (coordinateToEuclidean (Y q))
        (coordinateToEuclidean (Y (p n))) ≤ r n := by
      rw [centeredCurvatureDilation_euclidean_length Y (p n) q ap] at near
      change a n * _ ≤ r n * a n at near
      rw [mul_comm (r n)] at near
      exact (mul_le_mul_iff_right₀ ap).mp near
    rw [centeredCurvatureDilation_curvature regular minimal (p n) q ap]
    exact (div_le_iff₀ ap).mpr (bound q nearOriginal)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.centeredCurvatureDilation_closedEmbedding
#print axioms TwoAxisHelicoid.centeredCurvatureDilation_curvature
#print axioms TwoAxisHelicoid.original_unbounded_curvature_blowup
