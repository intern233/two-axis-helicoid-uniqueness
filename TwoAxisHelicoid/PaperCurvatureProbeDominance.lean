import TwoAxisHelicoid.PaperContinuousCurvatureScore
import TwoAxisHelicoid.PaperSelectBlowdownDirection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

variable {P E ι : Type*} [TopologicalSpace P] [Nonempty P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- An actual high-curvature mark in the inner half-ball strictly exceeds
the probe score on any competitor ball on which curvature is bounded. -/
theorem rescaled_curvature_mark_strictly_wins (X : P → E) (proper : IsProperMap X)
    {κ : P → ℝ} (ck : Continuous κ) {v w : E} {r t C : ℝ} (rp : 0<r) (tp : 0<t)
    (cp : 0≤C)
    (high : ∃ p, dist (t • X p) v < r/2 ∧ 2*(t*C) < κ p)
    (low : ∀ p, dist (t • X p) w < r → κ p ≤ t*C) :
    blowdownCurvatureScore X κ w r t < blowdownCurvatureScore X κ v r t := by
  obtain ⟨p,small,big⟩ := high
  have tC : 0 ≤ t*C := mul_nonneg tp.le cp
  have upper : blowdownCurvatureScore X κ w r t ≤ r*(t*C) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q,rfl⟩
    unfold blowdownCurvatureWeight
    by_cases near : dist (t • X q) w < r
    · exact mul_le_mul (max_le rp.le (sub_le_self _ dist_nonneg)) (max_le tC (low q near))
        (le_max_left _ _) rp.le
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt near)),zero_mul]
      exact mul_nonneg rp.le tC
  have weight : r*(t*C) < blowdownCurvatureWeight X κ v r t p := by
    have bpos : 0<κ p := (mul_nonneg (by norm_num : 0≤(2:ℝ)) tC).trans_lt big
    have rho : r/2 ≤ max 0 (r-dist (t • X p) v) := (by linarith : r/2≤r-dist (t • X p) v).trans (le_max_right _ _)
    unfold blowdownCurvatureWeight
    rw [max_eq_right bpos.le]
    calc
      r*(t*C) = (r/2)*(2*(t*C)) := by ring
      _ < (r/2)*κ p := mul_lt_mul_of_pos_left big (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right rho bpos.le
  exact upper.trans_lt (weight.trans_le (le_csSup (proper_scale_curvature_score X proper ck v r tp).1 (mem_range_self p)))

/-- The same candidate dominates at every sufficiently small physical
scale. The upper bound C may depend on the extracted test sequence. -/
theorem one_curvature_direction_at_all_scales [Finite ι] (markers : ι → E)
    (X : P → E) (proper : IsProperMap X) {κ : P → ℝ} (ck : Continuous κ)
    {r : ℝ} (rp : 0<r)
    (sample : ∀ a : ℕ → ℝ, (∀ n,0<a n) → Tendsto a atTop (𝓝 0) →
      ∃ n i C, 0≤C ∧
        (∃ p, dist (a n • X p) (markers i) < r/2 ∧ 2*(a n*C)<κ p) ∧
        ∀ j, j≠i → ∀ p, dist (a n • X p) (markers j) < r → κ p ≤ a n*C) :
    ∃ i, ∃ R : ℝ, 0<R ∧ ∀ t∈Ioo (0:ℝ) R, ∀ j, j≠i →
      blowdownCurvatureScore X κ (markers j) r t < blowdownCurvatureScore X κ (markers i) r t := by
  apply continuous_scores_select_one_direction (fun i => blowdownCurvatureScore X κ (markers i) r)
    (fun i _ tp => (proper_scale_curvature_score X proper ck (markers i) r tp).2)
  intro a pos shrink
  obtain ⟨n,i,C,cp,big,bound⟩ := sample a pos shrink
  exact ⟨n,i,fun j h => rescaled_curvature_mark_strictly_wins X proper ck rp (pos n) cp big (bound j h)⟩

end TwoAxisHelicoid.Paper
