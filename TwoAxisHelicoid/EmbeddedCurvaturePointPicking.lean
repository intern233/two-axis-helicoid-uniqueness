import TwoAxisHelicoid.MetricCurvaturePointPicking
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Basic

namespace TwoAxisHelicoid
open Set Metric Topology Filter
open scoped Topology

/-- Point selection in the actual ambient-distance balls of a closed
embedding. Compactness comes from properness of that embedding, not from
an additional curvature or intrinsic injectivity-radius hypothesis. -/
theorem closed_embedding_linear_point_selection
    {M E : Type*} [TopologicalSpace M] [MetricSpace E] [ProperSpace E]
    {X : M → E} (embedding : IsClosedEmbedding X) {f : M → ℝ}
    (continuous : Continuous f) (q : M) {R : ℝ} (positiveRadius : 0 < R)
    (positiveValue : 0 < f q) :
    ∃ (p : M) (r : ℝ),
      0 < r ∧ r ≤ R ∧ dist (X p) (X q) ≤ 2 * R ∧
      (∀ y : M, dist (X y) (X p) ≤ r → dist (X y) (X q) ≤ 2 * R) ∧
      R * f q ≤ r * f p ∧ 0 < f p ∧
      ∀ y : M, dist (X y) (X p) ≤ r → f y ≤ 2 * f p := by
  let : MetricSpace M := embedding.isEmbedding.comapMetricSpace X
  have compact : IsCompact (closedBall q (2 * R)) := by
    change IsCompact (X ⁻¹' closedBall (X q) (2 * R))
    exact embedding.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨p, r, rp, rR, inside, scale, fp, bound⟩ :=
    compact_ball_linear_point_selection positiveRadius compact continuous.continuousOn positiveValue
  have member : p ∈ closedBall q (2 * R) :=
    inside (mem_closedBall_self rp.le)
  exact ⟨p, r, rp, rR, member, fun y hy => inside hy, scale, fp, fun y hy => bound y hy⟩

/-- Failure of every end bound gives points escaping in physical space,
with controlled relative values on surrounding ambient balls. The products
`r n * f (p n)` grow at least linearly, so rescaling by the selected values
produces controlled balls of unbounded radius.

This is a selection result, not a compactness theorem for rescaled minimal
surfaces and not an assertion that unbounded curvature is impossible. -/
theorem closed_embedding_unbounded_point_selection
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [ProperSpace E]
    {X : M → E} (embedding : IsClosedEmbedding X) {f : M → ℝ}
    (continuous : Continuous f)
    (unbounded : ∀ A B : ℝ, ∃ q : M, A ≤ ‖X q‖ ∧ B < f q) :
    ∃ (p : ℕ → M) (r : ℕ → ℝ),
      (∀ n, 0 < r n ∧ r n ≤ 1 ∧ (n : ℝ) ≤ ‖X (p n)‖ ∧
        (n : ℝ) + 1 ≤ r n * f (p n) ∧ 0 < f (p n) ∧
        ∀ y : M, dist (X y) (X (p n)) ≤ r n → f y ≤ 2 * f (p n)) ∧
      Tendsto (fun n => ‖X (p n)‖) atTop atTop ∧
      Tendsto (fun n => r n * f (p n)) atTop atTop ∧
      Tendsto (fun n => f (p n)) atTop atTop := by
  classical
  have select (n : ℕ) : ∃ (p : M) (r : ℝ),
      0 < r ∧ r ≤ 1 ∧ (n : ℝ) ≤ ‖X p‖ ∧
      (n : ℝ) + 1 ≤ r * f p ∧ 0 < f p ∧
      ∀ y : M, dist (X y) (X p) ≤ r → f y ≤ 2 * f p := by
    obtain ⟨q, far, large⟩ := unbounded ((n : ℝ) + 2) ((n : ℝ) + 1)
    have positive : 0 < f q := lt_trans (by positivity) large
    obtain ⟨p, r, rp, r1, distance, _, scale, fp, bound⟩ :=
      closed_embedding_linear_point_selection embedding continuous q (by norm_num : (0 : ℝ) < 1) positive
    have farp : (n : ℝ) ≤ ‖X p‖ := by
      have triangle := norm_sub_norm_le (X q) (X p)
      rw [← dist_eq_norm, dist_comm] at triangle
      norm_num at distance
      linarith
    have product : (n : ℝ) + 1 ≤ r * f p := by
      have scale' : f q ≤ r * f p := by simpa only [one_mul] using scale
      exact large.le.trans scale'
    exact ⟨p, r, rp, r1, farp, product, fp, bound⟩
  choose p r data using select
  have castLimit : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have positionLimit : Tendsto (fun n => ‖X (p n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (data n).2.2.1) castLimit
  have productLimit : Tendsto (fun n => r n * f (p n)) atTop atTop := by
    apply tendsto_atTop_mono _ castLimit
    intro n
    linarith [(data n).2.2.2.1]
  have valueLimit : Tendsto (fun n => f (p n)) atTop atTop := by
    apply tendsto_atTop_mono _ productLimit
    intro n
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (data n).2.1 (data n).2.2.2.2.1.le
  exact ⟨p, r, data, positionLimit, productLimit, valueLimit⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.closed_embedding_linear_point_selection
#print axioms TwoAxisHelicoid.closed_embedding_unbounded_point_selection
