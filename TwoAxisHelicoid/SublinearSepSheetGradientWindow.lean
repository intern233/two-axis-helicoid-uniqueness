import TwoAxisHelicoid.SublinearSepSheetGradientEstimate
import TwoAxisHelicoid.SublinearSeparationExactGrowth

/-!
# CM I (II.2.13) and (II.2.14) without hypotheses, on CM's window

With `sublinear_sep_sheet_grad_estimate` (the linear estimate between the
sheets, `SublinearSepSheetGradientEstimate sublinearSepSheetGradientConstant`)
the conditional theorems of `SublinearSeparationGradient` and
`SublinearSeparationExactGrowth` hold unconditionally:

* `sublinear_sep_sheet_grad_log_gradient`: `|∇_z log w|² ≤ α²` on
  `|z - log R| ≤ 6`;
* `sublinear_sep_sheet_grad_exact_growth`:
  `w(log s + iθ) ≤ (s/R)^α w(log R + iθ)` for `|θ| ≤ π`, `R ≤ s ≤ 2R`.

**The window.** The disk `|z - log R| ≤ 6` does not contain CM's middle sheet
`Σ^{0,2π}_{R,2R} = {log R ≤ Re z ≤ log 2R, 0 ≤ Im z ≤ 2π}`: its far corner
`log 2R + 2πi` is at distance `√(log² 2 + 4π²) ≈ 6.32`. Applying the estimate
between the sheets on the Cartesian disk of radius `|e^a|/4` (instead of
`|e^a|/2`) keeps the logarithm branch within `3/8` of `a`, so the closeness of
`w` on `|z - log R| ≤ 7` (`sublinear_sep_separation_close`) is used only at
points within `1/2` of `a`. This gives, with the same number of sheets:

* `sublinear_sep_sheet_grad_log_gradient_wide_of_estimate` (conditional on any
  `SublinearSepSheetGradientEstimate C`) and
  `sublinear_sep_sheet_grad_log_gradient_wide` (unconditional):
  `|∇_z log w|² ≤ α²` on `|z - log R| ≤ 13/2`;
* `sublinear_sep_sheet_grad_log_gradient_middle_sheet`: the same on CM's
  `Σ^{0,2π}_{R,2R}`, and `sublinear_sep_sheet_grad_log_gradient_recentered`:
  on the disk `|z - (log R + πi)| ≤ 33/10` recentered at `log R + πi`, which
  contains `Σ^{0,2π}_{R,2R}` (`sublinear_sep_sheet_grad_middle_sheet_mem_recentered`);
* `sublinear_sep_sheet_grad_exact_growth_wide`:
  `w(log s + iθ) ≤ (s/R)^α w(log R + iθ)` for `|θ| ≤ 2π`, `R ≤ s ≤ 2R`; with
  `0 ≤ θ ≤ 2π` this is (II.2.14) on CM's `Σ^{0,2π}_{R,2R}`
  (`sublinear_sep_sheet_grad_exact_growth_middle_sheet`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-! ## Unconditional versions of the conditional theorems -/

/-- **CM I (II.2.13), separation part, unconditional** (on `|z - log R| ≤ 6`). -/
theorem sublinear_sep_sheet_grad_log_gradient {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall (Real.log R : ℂ) 6,
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 :=
  sublinear_sep_log_gradient_of_sheet_estimate sublinearSepSheetGradientConstant_pos
    sublinear_sep_sheet_grad_estimate hα

/-- **CM I (II.2.14), exact form, unconditional** (rays `|θ| ≤ π`). -/
theorem sublinear_sep_sheet_grad_exact_growth {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ θ : ℝ, |θ| ≤ Real.pi → ∀ s : ℝ, R ≤ s → s ≤ 2 * R →
        sublinearSepSeparation u ((Real.log s : ℂ) + θ * I) ≤
          (s / R) ^ α * sublinearSepSeparation u ((Real.log R : ℂ) + θ * I) :=
  sublinear_sep_exact_growth_of_sheet_estimate sublinearSepSheetGradientConstant_pos
    sublinear_sep_sheet_grad_estimate hα

/-! ## The window -/

/-- The logarithm branch on the quarter disk stays within `1/2` of `a`. -/
theorem sublinear_sep_sheet_grad_branch_quarter {a w : ℂ}
    (inside : w ∈ ball (0 : ℂ) (‖exp a‖ / 4)) :
    logarithmicGraphBranch a w ∈ ball a (1 / 2) := by
  have positive : 0 < ‖exp a‖ := norm_pos_iff.mpr (exp_ne_zero a)
  have small : ‖w / exp a‖ < 1 / 4 := by
    rw [norm_div]
    apply (div_lt_iff₀ positive).mpr
    have h := mem_ball_zero_iff.mp inside
    linarith
  rw [mem_ball, dist_eq_norm]
  change ‖(a + log (1 + w / exp a)) - a‖ < 1 / 2
  rw [add_sub_cancel_left]
  exact (norm_log_one_add_half_le_self (by linarith)).trans_lt (by linarith)

/-- **CM I (II.2.13) on `|z - log R| ≤ 13/2`, from the estimate between the
sheets.** -/
theorem sublinear_sep_sheet_grad_log_gradient_wide_of_estimate {C : ℝ} (hC : 0 < C)
    (estimate : SublinearSepSheetGradientEstimate C) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall (Real.log R : ℂ) (13 / 2),
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = α / (8 * C) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨N, hN, close⟩ := sublinear_sep_separation_close hη
  refine ⟨N, hN, ?_⟩
  intro R u graph positive a ha
  have diskSub := sublinear_sep_disk_sub (R := R) hN
  have aSheet := diskSub (closedBall_subset_closedBall (by norm_num) ha)
  have wa : 0 < sublinearSepSeparation u a := positive a aSheet
  have epos : 0 < ‖exp a‖ := norm_pos_iff.mpr (exp_ne_zero a)
  have rpos : 0 < ‖exp a‖ / 4 := by positivity
  have quarterHalf : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 4), x ∈ ball (0 : ℂ) (‖exp a‖ / 2) :=
    fun x hx => ball_subset_ball (by linarith) hx
  have ballStep : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 2),
      x ∈ ball (0 : ℂ) (‖exp (a + logarithmicGraphStep)‖ / 2) :=
    fun x hx => by rw [logarithmicGraph_horizontal_period]; exact hx
  have g₁ : ∀ y ∈ ball a 1, y ∈ sublinearSepGraphRegion R N :=
    fun y hy => sublinear_sep_ball_graphRegion aSheet (Or.inl hy)
  have g₂ : ∀ y ∈ ball (a + logarithmicGraphStep) 1, y ∈ sublinearSepGraphRegion R N :=
    fun y hy => sublinear_sep_ball_graphRegion aSheet (Or.inr hy)
  -- the Cartesian branches of the two sheets
  have data₁ := logarithmic_minimal_graph_cartesian_branch (a := a)
    (fun y hy => graph.smooth y (g₁ y hy)) (fun y hy => graph.minimal y (g₁ y hy))
  have data₂ := logarithmic_minimal_graph_cartesian_branch (a := a + logarithmicGraphStep)
    (fun y hy => graph.smooth y (g₂ y hy)) (fun y hy => graph.minimal y (g₂ y hy))
  have sep : ∀ x, u (logarithmicGraphBranch (a + logarithmicGraphStep) x) -
      u (logarithmicGraphBranch a x) = sublinearSepSeparation u (logarithmicGraphBranch a x) :=
    fun x => by simp only [sublinearSepSeparation, sublinear_sep_branch_step]
  have inBall₁ : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 2), logarithmicGraphBranch a x ∈ ball a 1 :=
    fun x hx => (logarithmicGraphBranch_control hx).1
  have inBall₂ : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 2),
      logarithmicGraphBranch (a + logarithmicGraphStep) x ∈ ball (a + logarithmicGraphStep) 1 :=
    fun x hx => (logarithmicGraphBranch_control (ballStep x hx)).1
  -- the lower bound on the quarter disk
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp (-(2 * η)) * sublinearSepSeparation u a := ⟨_, rfl⟩
  have below : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 4),
      m < sublinearSepSeparation u (logarithmicGraphBranch a x) := by
    intro x hx
    have hsx : logarithmicGraphBranch a x ∈ closedBall (Real.log R : ℂ) 7 := by
      have h1 := sublinear_sep_sheet_grad_branch_quarter hx
      rw [mem_ball] at h1
      rw [mem_closedBall] at ha ⊢
      calc dist (logarithmicGraphBranch a x) (Real.log R : ℂ)
          ≤ dist (logarithmicGraphBranch a x) a + dist a (Real.log R : ℂ) := dist_triangle _ _ _
        _ ≤ 1 / 2 + 13 / 2 := add_le_add h1.le ha
        _ = 7 := by norm_num
    have key := close R u graph positive a (closedBall_subset_closedBall (by norm_num) ha)
      (logarithmicGraphBranch a x) hsx
    have e1 : Real.exp (-(2 * η)) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    have e2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    calc m = Real.exp (-(2 * η)) * sublinearSepSeparation u a := hm
      _ < Real.exp (-η) * sublinearSepSeparation u a := mul_lt_mul_of_pos_right e1 wa
      _ ≤ Real.exp (-η) * (Real.exp η * sublinearSepSeparation u (logarithmicGraphBranch a x)) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = sublinearSepSeparation u (logarithmicGraphBranch a x) := by
          rw [← mul_assoc, e2, one_mul]
  -- apply the estimate between the sheets on the quarter disk
  have hyp := estimate (fun x => u (logarithmicGraphBranch a x) + m)
    (fun x => u (logarithmicGraphBranch (a + logarithmicGraphStep) x)) (‖exp a‖ / 4) rpos
    (fun x hx => by
      have hx2 := quarterHalf x hx
      refine ⟨(data₁ x hx2).1.add contDiffAt_const, (data₂ x (ballStep x hx2)).1,
        sublinear_sep_minimal_add_const m (data₁ x hx2).2.1, (data₂ x (ballStep x hx2)).2.1,
        ?_, ?_, ?_⟩
      · have e : sublinearSepGradSq (fun x => u (logarithmicGraphBranch a x) + m) x =
            sublinearSepGradSq (fun y => u (logarithmicGraphBranch a y)) x := by
          unfold sublinearSepGradSq
          rw [fderiv_add_const]
        rw [e]
        exact sublinear_sep_branch_slope graph hx2 (g₁ _ (inBall₁ x hx2))
      · exact sublinear_sep_branch_slope graph (ballStep x hx2) (g₂ _ (inBall₂ x hx2))
      · have h1 := below x hx
        have h2 := sep x
        linarith)
  beta_reduce at hyp
  have lhs : (fun x => u (logarithmicGraphBranch (a + logarithmicGraphStep) x) -
      (u (logarithmicGraphBranch a x) + m)) =
        fun x => sublinearSepSeparation u (logarithmicGraphBranch a x) - m := by
    funext x
    rw [← sep x]
    ring
  rw [lhs, sublinear_sep_gradSq_sub_const] at hyp
  have zero_mem : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp a‖ / 2) := mem_ball_self (by positivity)
  have wdiff : DifferentiableAt ℝ (sublinearSepSeparation u) a :=
    (sublinear_sep_separation_contDiffAt (graph.smooth a (g₁ a (mem_ball_self one_pos)))
      (graph.smooth _ (g₂ _ (mem_ball_self one_pos)))).differentiableAt (by simp)
  rw [sublinear_sep_branch_gradSq zero_mem (by rw [logarithmicGraphBranch_center]; exact wdiff)]
    at hyp
  simp only [logarithmicGraphBranch_center] at hyp
  have v0 : u (a + logarithmicGraphStep) - (u a + m) = sublinearSepSeparation u a - m := by
    simp only [sublinearSepSeparation]
    ring
  rw [v0] at hyp
  -- hyp : e^{-2 Re a} |∇w(a)|² ≤ (C (w(a) - m) / (|e^a| / 4))²
  have ex : Real.exp (2 * (-a).re) * Real.exp a.re ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, neg_re,
      show 2 * -a.re + (a.re + a.re) = 0 by ring, Real.exp_zero]
  have hEa := Real.exp_pos a.re
  have step1 : sublinearSepGradSq (sublinearSepSeparation u) a =
      (Real.exp (2 * (-a).re) * sublinearSepGradSq (sublinearSepSeparation u) a) *
        Real.exp a.re ^ 2 := by
    rw [mul_comm (Real.exp _) _, mul_assoc, ex, mul_one]
  have step2 := mul_le_mul_of_nonneg_right hyp (sq_nonneg (Real.exp a.re))
  have step3 : (C * (sublinearSepSeparation u a - m) / (‖exp a‖ / 4)) ^ 2 * Real.exp a.re ^ 2 =
      16 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := by
    rw [Complex.norm_exp]
    field_simp
    ring
  have Gbound : sublinearSepGradSq (sublinearSepSeparation u) a ≤
      16 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := by
    rw [step1]
    linarith
  -- conclude
  have gap : sublinearSepSeparation u a - m ≤ 2 * η * sublinearSepSeparation u a := by
    have h := Real.add_one_le_exp (-(2 * η))
    rw [hm]
    nlinarith
  have gap0 : 0 ≤ sublinearSepSeparation u a - m := by
    rw [hm]
    have : Real.exp (-(2 * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rw [sublinear_sep_gradSq_log wdiff wa, div_le_iff₀ (by positivity)]
  have sq : (sublinearSepSeparation u a - m) ^ 2 ≤ (2 * η * sublinearSepSeparation u a) ^ 2 :=
    pow_le_pow_left₀ gap0 gap 2
  have hηC : 16 * C ^ 2 * (2 * η) ^ 2 = α ^ 2 := by
    rw [hηdef]
    field_simp
    ring
  calc sublinearSepGradSq (sublinearSepSeparation u) a
      ≤ 16 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := Gbound
    _ ≤ 16 * C ^ 2 * (2 * η * sublinearSepSeparation u a) ^ 2 :=
        mul_le_mul_of_nonneg_left sq (by positivity)
    _ = α ^ 2 * sublinearSepSeparation u a ^ 2 := by rw [← hηC]; ring

/-- **CM I (II.2.13) on `|z - log R| ≤ 13/2`, unconditional.** -/
theorem sublinear_sep_sheet_grad_log_gradient_wide {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall (Real.log R : ℂ) (13 / 2),
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 :=
  sublinear_sep_sheet_grad_log_gradient_wide_of_estimate sublinearSepSheetGradientConstant_pos
    sublinear_sep_sheet_grad_estimate hα

/-- The strip `log R ≤ Re z ≤ log 2R`, `|Im z| ≤ 2π` lies in `|z - log R| ≤ 13/2`;
in particular CM's middle sheet `Σ^{0,2π}_{R,2R}` does. -/
theorem sublinear_sep_sheet_grad_strip_mem {R : ℝ} (hR : 0 < R) {z : ℂ}
    (low : Real.log R ≤ z.re) (high : z.re ≤ Real.log (2 * R)) (hz : |z.im| ≤ 2 * Real.pi) :
    z ∈ closedBall (Real.log R : ℂ) (13 / 2) := by
  rw [mem_closedBall, dist_eq_norm]
  have hlog : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) hR.ne'
  have two : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have pi := Real.pi_lt_d2
  have sq : ‖z - (Real.log R : ℂ)‖ ^ 2 = (z.re - Real.log R) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have bound : ‖z - (Real.log R : ℂ)‖ ^ 2 ≤ (13 / 2) ^ 2 := by
    rw [sq]
    have h1 : (z.re - Real.log R) ^ 2 ≤ (7 / 10) ^ 2 := by nlinarith
    have h2 : z.im ^ 2 ≤ (63 / 10) ^ 2 := by
      have h3 : |z.im| ≤ 63 / 10 := by linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp bound

/-- **CM I (II.2.13) on CM's middle sheet `Σ^{0,2π}_{R,2R}`, unconditional.** -/
theorem sublinear_sep_sheet_grad_log_gradient_middle_sheet {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a : ℂ, Real.log R ≤ a.re → a.re ≤ Real.log (2 * R) → 0 ≤ a.im → a.im ≤ 2 * Real.pi →
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 := by
  obtain ⟨N, hN, grad⟩ := sublinear_sep_sheet_grad_log_gradient_wide hα
  refine ⟨N, hN, ?_⟩
  intro R u hR graph positive a low high bottom top
  apply grad R u graph positive a
  apply sublinear_sep_sheet_grad_strip_mem hR low high
  rw [abs_of_nonneg bottom]
  exact top

/-- The disk `|z - (log R + πi)| ≤ 33/10` recentered at `log R + πi` contains
CM's middle sheet `Σ^{0,2π}_{R,2R}`. -/
theorem sublinear_sep_sheet_grad_middle_sheet_mem_recentered {R : ℝ} (hR : 0 < R) {z : ℂ}
    (low : Real.log R ≤ z.re) (high : z.re ≤ Real.log (2 * R)) (bottom : 0 ≤ z.im)
    (top : z.im ≤ 2 * Real.pi) :
    z ∈ closedBall ((Real.log R : ℂ) + Real.pi * I) (33 / 10) := by
  rw [mem_closedBall, dist_eq_norm]
  have hlog : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) hR.ne'
  have two : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have pi := Real.pi_lt_d2
  have pi' := Real.pi_gt_three
  have sq : ‖z - ((Real.log R : ℂ) + Real.pi * I)‖ ^ 2 =
      (z.re - Real.log R) ^ 2 + (z.im - Real.pi) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have bound : ‖z - ((Real.log R : ℂ) + Real.pi * I)‖ ^ 2 ≤ (33 / 10) ^ 2 := by
    rw [sq]
    have h1 : (z.re - Real.log R) ^ 2 ≤ (7 / 10) ^ 2 := by nlinarith
    have h2 : (z.im - Real.pi) ^ 2 ≤ (315 / 100) ^ 2 := by nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp bound

/-- The recentered disk lies in `|z - log R| ≤ 13/2`. -/
theorem sublinear_sep_sheet_grad_recentered_sub (R : ℝ) :
    closedBall ((Real.log R : ℂ) + Real.pi * I) (33 / 10) ⊆
      closedBall (Real.log R : ℂ) (13 / 2) := by
  intro z hz
  rw [mem_closedBall] at hz ⊢
  have hc : dist ((Real.log R : ℂ) + Real.pi * I) (Real.log R : ℂ) = Real.pi := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have pi := Real.pi_lt_d2
  calc dist z (Real.log R : ℂ)
      ≤ dist z ((Real.log R : ℂ) + Real.pi * I) +
        dist ((Real.log R : ℂ) + Real.pi * I) (Real.log R : ℂ) := dist_triangle _ _ _
    _ ≤ 33 / 10 + Real.pi := by rw [hc]; linarith
    _ ≤ 13 / 2 := by linarith

/-- **CM I (II.2.13) on the disk recentered at `log R + πi`, unconditional.**
The disk `|z - (log R + πi)| ≤ 33/10` contains `Σ^{0,2π}_{R,2R}`. -/
theorem sublinear_sep_sheet_grad_log_gradient_recentered {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall ((Real.log R : ℂ) + Real.pi * I) (33 / 10),
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 := by
  obtain ⟨N, hN, grad⟩ := sublinear_sep_sheet_grad_log_gradient_wide hα
  exact ⟨N, hN, fun R u graph positive a ha =>
    grad R u graph positive a (sublinear_sep_sheet_grad_recentered_sub R ha)⟩

/-- **CM I (II.2.14), exact form, on rays `|θ| ≤ 2π`, unconditional.** -/
theorem sublinear_sep_sheet_grad_exact_growth_wide {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ θ : ℝ, |θ| ≤ 2 * Real.pi → ∀ s : ℝ, R ≤ s → s ≤ 2 * R →
        sublinearSepSeparation u ((Real.log s : ℂ) + θ * I) ≤
          (s / R) ^ α * sublinearSepSeparation u ((Real.log R : ℂ) + θ * I) := by
  obtain ⟨N, hN, grad⟩ := sublinear_sep_sheet_grad_log_gradient_wide hα
  refine ⟨N, hN, ?_⟩
  intro R u hR graph positive θ hθ s hs₁ hs₂
  have hs : 0 < s := lt_of_lt_of_le hR hs₁
  have diskSub := sublinear_sep_disk_sub (R := R) hN
  have hlog₁ : Real.log R ≤ Real.log s := Real.log_le_log hR hs₁
  have hlog₂ : Real.log s ≤ Real.log (2 * R) := Real.log_le_log hs hs₂
  set γ : ℝ → ℂ := fun x => (x : ℂ) + θ * I with hγ
  set L : ℂ → ℝ := fun z => Real.log (sublinearSepSeparation u z) with hL
  have onDisk : ∀ x ∈ Icc (Real.log R) (Real.log s),
      γ x ∈ closedBall (Real.log R : ℂ) (13 / 2) := by
    intro x hx
    apply sublinear_sep_sheet_grad_strip_mem hR
    · simp [hγ, hx.1]
    · simp only [hγ, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      exact hx.2.trans hlog₂
    · simpa [hγ] using hθ
  have inSheet : ∀ x ∈ Icc (Real.log R) (Real.log s), γ x ∈ sublinearSepSheetRegion R N :=
    fun x hx => diskSub (closedBall_subset_closedBall (by norm_num) (onDisk x hx))
  have Lsmooth : ∀ x ∈ Icc (Real.log R) (Real.log s), ContDiffAt ℝ 1 L (γ x) := by
    intro x hx
    obtain ⟨-, -, -, -, wsmooth⟩ := sublinear_sep_separation_equation graph
    exact ((wsmooth _ (inSheet x hx)).of_le (by simp)).log (positive _ (inSheet x hx)).ne'
  have path : ∀ x : ℝ, HasDerivAt γ 1 x := fun x => by
    have h := ((hasDerivAt_id x).ofReal_comp).add_const ((θ : ℂ) * I)
    simpa [hγ] using h
  have deriv : ∀ x ∈ Icc (Real.log R) (Real.log s),
      HasDerivAt (fun x => L (γ x)) (fderiv ℝ L (γ x) 1) x := fun x hx =>
    ((Lsmooth x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (path x)
  have bound : ∀ x ∈ Icc (Real.log R) (Real.log s), fderiv ℝ L (γ x) 1 ≤ α := by
    intro x hx
    have g := grad R u graph positive (γ x) (onDisk x hx)
    have h1 : fderiv ℝ L (γ x) 1 ^ 2 ≤ α ^ 2 := by
      have := sq_nonneg (fderiv ℝ L (γ x) I)
      unfold sublinearSepGradSq at g
      linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 hα.le)
  have mvt := (convex_Icc (Real.log R) (Real.log s)).image_sub_le_mul_sub_of_deriv_le
    (f := fun x => L (γ x))
    (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(deriv x (interior_subset hx)).deriv]
      exact bound x (interior_subset hx))
    (Real.log R) (left_mem_Icc.mpr hlog₁) (Real.log s) (right_mem_Icc.mpr hlog₁) hlog₁
  have wR : 0 < sublinearSepSeparation u (γ (Real.log R)) :=
    positive _ (inSheet _ (left_mem_Icc.mpr hlog₁))
  have wS : 0 < sublinearSepSeparation u (γ (Real.log s)) :=
    positive _ (inSheet _ (right_mem_Icc.mpr hlog₁))
  have ratio : (s / R) ^ α = Real.exp (α * (Real.log s - Real.log R)) := by
    rw [Real.rpow_def_of_pos (div_pos hs hR), Real.log_div hs.ne' hR.ne', mul_comm]
  change sublinearSepSeparation u (γ (Real.log s)) ≤
    (s / R) ^ α * sublinearSepSeparation u (γ (Real.log R))
  rw [ratio]
  calc sublinearSepSeparation u (γ (Real.log s))
      = Real.exp (L (γ (Real.log s))) := (Real.exp_log wS).symm
    _ ≤ Real.exp (α * (Real.log s - Real.log R) + L (γ (Real.log R))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (α * (Real.log s - Real.log R)) *
          sublinearSepSeparation u (γ (Real.log R)) := by
        rw [Real.exp_add, hL, Real.exp_log wR]

/-- **CM I (II.2.14) on CM's middle sheet `Σ^{0,2π}_{R,2R}`, unconditional**:
`w(log s + iθ) ≤ (s/R)^α w(log R + iθ)` for `0 ≤ θ ≤ 2π`, `R ≤ s ≤ 2R`. -/
theorem sublinear_sep_sheet_grad_exact_growth_middle_sheet {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi → ∀ s : ℝ, R ≤ s → s ≤ 2 * R →
        sublinearSepSeparation u ((Real.log s : ℂ) + θ * I) ≤
          (s / R) ^ α * sublinearSepSeparation u ((Real.log R : ℂ) + θ * I) := by
  obtain ⟨N, hN, growth⟩ := sublinear_sep_sheet_grad_exact_growth_wide hα
  refine ⟨N, hN, fun R u hR graph positive θ h0 h1 s hs₁ hs₂ =>
    growth R u hR graph positive θ ?_ s hs₁ hs₂⟩
  rw [abs_of_nonneg h0]
  exact h1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_log_gradient
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_exact_growth
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_branch_quarter
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_log_gradient_wide_of_estimate
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_log_gradient_wide
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_strip_mem
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_log_gradient_middle_sheet
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_middle_sheet_mem_recentered
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_recentered_sub
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_log_gradient_recentered
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_exact_growth_wide
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_exact_growth_middle_sheet
