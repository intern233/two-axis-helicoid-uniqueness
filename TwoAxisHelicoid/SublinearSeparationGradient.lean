import TwoAxisHelicoid.SublinearSeparationGrowth

/-!
# The pointwise bound (II.2.13) from a linear estimate between the sheets

CM I (II.2.13) is the pointwise bound `ρ |∇ log w| ≤ α` on the middle sheets
(CM IV uses it as `ρ |∇w| / |w| ≤ α`). In log-polar coordinates it reads
`|∇_z log w| ≤ α`.

`sublinear_sep_separation_close` shows that `w` is within a factor `e^η` of
`w(a)` on the unit disk around `a`. A *linear* estimate between the sheets,
`SublinearSepSheetGradientEstimate C`: for two ordered smooth minimal graphs
`v₁ < v₂` over `D_r(0)` with slopes at most `1/2`,
`|∇(v₂ - v₁)(0)| ≤ C (v₂ - v₁)(0) / r`
(Harnack plus the interior gradient estimate for the separation equation; the
linear form of CM II Lemma 2.11), applied to the Cartesian branches
`v₁ = u ∘ logarithmicGraphBranch a`, `v₂ = u ∘ logarithmicGraphBranch (a + 2πi)`
shifted by the constant `m = e^{-2η} w(a)`, then gives
`|∇_z w(a)| ≤ 2 C (w(a) - m) ≤ 4 C η w(a)`
(`sublinear_sep_log_gradient_of_sheet_estimate`).

The estimate `SublinearSepSheetGradientEstimate` is **not** proved here: the
repository has Harnack for the separation (`minimal_graph_separation_harnack`)
and only the interpolation form `O(√(ρ H))` of the gradient bound
(`planar_minimal_graph_separation_estimate`). It is the precise remaining input
for (II.2.13).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- **The linear estimate between the sheets** (hypothesis, not proved here):
for two ordered smooth minimal graphs over `D_r(0)` with slopes at most `1/2`,
`|∇(v₂ - v₁)(0)|² ≤ (C (v₂ - v₁)(0) / r)²`. -/
def SublinearSepSheetGradientEstimate (C : ℝ) : Prop :=
  ∀ (v₁ v₂ : ℂ → ℝ) (r : ℝ), 0 < r →
    (∀ x ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ v₁ x ∧ ContDiffAt ℝ ∞ v₂ x ∧
      MinimalGraphEquation v₁ x ∧ MinimalGraphEquation v₂ x ∧
      sublinearSepGradSq v₁ x ≤ 1 / 4 ∧ sublinearSepGradSq v₂ x ≤ 1 / 4 ∧ v₁ x < v₂ x) →
    sublinearSepGradSq (fun x => v₂ x - v₁ x) 0 ≤ (C * (v₂ 0 - v₁ 0) / r) ^ 2

/-- The real derivative of the logarithm branch. -/
theorem sublinear_sep_branch_hasFDerivAt {a x : ℂ} (hx : x ∈ ball (0 : ℂ) (‖exp a‖ / 2)) :
    HasFDerivAt (logarithmicGraphBranch a)
      (sublinearSepExpDeriv (-(logarithmicGraphBranch a x))) x := by
  have hne : exp a ≠ 0 := exp_ne_zero a
  have positive : 0 < ‖exp a‖ := norm_pos_iff.mpr hne
  have small : ‖x / exp a‖ < 1 / 2 := by
    rw [norm_div]
    apply (div_lt_iff₀ positive).mpr
    have h := mem_ball_zero_iff.mp hx
    linarith
  have slit : 1 + x / exp a ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith)
  have h1 : HasDerivAt (fun y : ℂ => 1 + y / exp a) (1 / exp a) x :=
    ((hasDerivAt_id x).div_const (exp a)).const_add 1
  have hd : HasDerivAt (logarithmicGraphBranch a) (1 / exp a / (1 + x / exp a)) x :=
    (h1.clog slit).const_add a
  have key : 1 / exp a / (1 + x / exp a) = exp (-(logarithmicGraphBranch a x)) := by
    rw [exp_neg, (logarithmicGraphBranch_control hx).2.2]
    have h2 : exp a + x ≠ 0 := by
      intro h0
      have : 1 + x / exp a = 0 := by
        rw [show 1 + x / exp a = (exp a + x) / exp a by field_simp, h0, zero_div]
      exact slitPlane_ne_zero slit this
    field_simp
  have hF := hd.hasFDerivAt.restrictScalars ℝ
  rw [key] at hF
  exact hF

/-- Gradients through the logarithm branch: `|∇(f ∘ s)|² = e^{-2 Re s} |∇f ∘ s|²`. -/
theorem sublinear_sep_branch_gradSq {f : ℂ → ℝ} {a x : ℂ}
    (hx : x ∈ ball (0 : ℂ) (‖exp a‖ / 2))
    (hf : DifferentiableAt ℝ f (logarithmicGraphBranch a x)) :
    sublinearSepGradSq (fun y => f (logarithmicGraphBranch a y)) x =
      Real.exp (2 * (-(logarithmicGraphBranch a x)).re) *
        sublinearSepGradSq f (logarithmicGraphBranch a x) := by
  have hd : fderiv ℝ (fun y => f (logarithmicGraphBranch a y)) x =
      (fderiv ℝ f (logarithmicGraphBranch a x)).comp
        (sublinearSepExpDeriv (-(logarithmicGraphBranch a x))) :=
    (hf.hasFDerivAt.comp x (sublinear_sep_branch_hasFDerivAt hx)).fderiv
  obtain ⟨r1, rI⟩ := sublinear_sep_rotate_apply (fderiv ℝ f (logarithmicGraphBranch a x))
    (-(logarithmicGraphBranch a x))
  unfold sublinearSepGradSq
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sublinear_sep_expDeriv_apply, sublinear_sep_expDeriv_apply, one_mul, r1, rI,
    ← complex_exp_norm_sq (-(logarithmicGraphBranch a x))]
  ring

/-- The branch around `a + 2πi` is the branch around `a` shifted by one turn. -/
theorem sublinear_sep_branch_step (a x : ℂ) :
    logarithmicGraphBranch (a + logarithmicGraphStep) x =
      logarithmicGraphBranch a x + logarithmicGraphStep := by
  unfold logarithmicGraphBranch
  rw [logarithmicGraph_horizontal_period a]
  ring

/-- The minimal graph equation is invariant under vertical translation. -/
theorem sublinear_sep_minimal_add_const {v : ℂ → ℝ} {x : ℂ} (m : ℝ)
    (minimal : MinimalGraphEquation v x) : MinimalGraphEquation (fun y => v y + m) x := by
  have slope (d : ℂ) : graphSlope (fun y => v y + m) d = graphSlope v d := by
    funext y
    unfold graphSlope
    rw [fderiv_add_const]
  unfold MinimalGraphEquation at minimal ⊢
  simp only [slope]
  exact minimal

theorem sublinear_sep_gradSq_sub_const (g : ℂ → ℝ) (m : ℝ) (x : ℂ) :
    sublinearSepGradSq (fun y => g y - m) x = sublinearSepGradSq g x := by
  unfold sublinearSepGradSq
  rw [fderiv_sub_const]

/-- The slope bound for a Cartesian branch of a sheet. -/
theorem sublinear_sep_branch_slope {u : ℂ → ℝ} {Ω : Set ℂ} (graph : SublinearSepMinimalGraph u Ω)
    {b x : ℂ} (hx : x ∈ ball (0 : ℂ) (‖exp b‖ / 2)) (hb : logarithmicGraphBranch b x ∈ Ω) :
    sublinearSepGradSq (fun y => u (logarithmicGraphBranch b y)) x ≤ 1 / 4 := by
  rw [sublinear_sep_branch_gradSq hx ((graph.smooth _ hb).differentiableAt (by simp))]
  have g := graph.gradient _ hb
  have e : Real.exp (2 * (-(logarithmicGraphBranch b x)).re) *
      Real.exp (2 * (logarithmicGraphBranch b x).re) = 1 := by
    rw [neg_re, ← Real.exp_add, show 2 * -(logarithmicGraphBranch b x).re +
      2 * (logarithmicGraphBranch b x).re = 0 by ring, Real.exp_zero]
  calc Real.exp (2 * (-(logarithmicGraphBranch b x)).re) *
        sublinearSepGradSq u (logarithmicGraphBranch b x)
      ≤ Real.exp (2 * (-(logarithmicGraphBranch b x)).re) *
        (Real.exp (2 * (logarithmicGraphBranch b x).re) / 4) :=
        mul_le_mul_of_nonneg_left g (Real.exp_pos _).le
    _ = 1 / 4 := by rw [mul_div_assoc', e]

/-- **CM I (II.2.13) from the linear estimate between the sheets.** If
`SublinearSepSheetGradientEstimate C` holds, then for every `α > 0` there is
`N` such that the separation of every multivalued minimal graph as in
`sublinear_sep_separation_close` satisfies `|∇_z log w|² ≤ α²` on the disk
`|z - log R| ≤ 6`, which contains the middle sheet `Σ^{0,2π}_{R,2R}`; that is,
`ρ |∇ log w| ≤ α` there. -/
theorem sublinear_sep_log_gradient_of_sheet_estimate {C : ℝ} (hC : 0 < C)
    (estimate : SublinearSepSheetGradientEstimate C) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall (Real.log R : ℂ) 6,
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ α ^ 2 := by
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = α / (4 * C) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨N, hN, close⟩ := sublinear_sep_separation_close hη
  refine ⟨N, hN, ?_⟩
  intro R u graph positive a ha
  have diskSub := sublinear_sep_disk_sub (R := R) hN
  have aSheet := diskSub (closedBall_subset_closedBall (by norm_num) ha)
  have wa : 0 < sublinearSepSeparation u a := positive a aSheet
  have rpos : 0 < ‖exp a‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero a)
    positivity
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
  -- the lower bound on the unit disk
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp (-(2 * η)) * sublinearSepSeparation u a := ⟨_, rfl⟩
  have below : ∀ x ∈ ball (0 : ℂ) (‖exp a‖ / 2),
      m < sublinearSepSeparation u (logarithmicGraphBranch a x) := by
    intro x hx
    have hsx : logarithmicGraphBranch a x ∈ closedBall (Real.log R : ℂ) 7 := by
      have h1 := inBall₁ x hx
      rw [mem_ball] at h1
      rw [mem_closedBall] at ha ⊢
      calc dist (logarithmicGraphBranch a x) (Real.log R : ℂ)
          ≤ dist (logarithmicGraphBranch a x) a + dist a (Real.log R : ℂ) := dist_triangle _ _ _
        _ ≤ 1 + 6 := add_le_add h1.le ha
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
  -- apply the estimate between the sheets
  have hyp := estimate (fun x => u (logarithmicGraphBranch a x) + m)
    (fun x => u (logarithmicGraphBranch (a + logarithmicGraphStep) x)) (‖exp a‖ / 2) rpos
    (fun x hx => by
      refine ⟨(data₁ x hx).1.add contDiffAt_const, (data₂ x (ballStep x hx)).1,
        sublinear_sep_minimal_add_const m (data₁ x hx).2.1, (data₂ x (ballStep x hx)).2.1,
        ?_, ?_, ?_⟩
      · have e : sublinearSepGradSq (fun x => u (logarithmicGraphBranch a x) + m) x =
            sublinearSepGradSq (fun y => u (logarithmicGraphBranch a y)) x := by
          unfold sublinearSepGradSq
          rw [fderiv_add_const]
        rw [e]
        exact sublinear_sep_branch_slope graph hx (g₁ _ (inBall₁ x hx))
      · exact sublinear_sep_branch_slope graph (ballStep x hx) (g₂ _ (inBall₂ x hx))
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
  have zero_mem : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp a‖ / 2) := mem_ball_self rpos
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
  -- hyp : e^{-2 Re a} |∇w(a)|² ≤ (C (w(a) - m) / (|e^a| / 2))²
  have ex : Real.exp (2 * (-a).re) * Real.exp a.re ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, neg_re,
      show 2 * -a.re + (a.re + a.re) = 0 by ring, Real.exp_zero]
  have hEa := Real.exp_pos a.re
  have step1 : sublinearSepGradSq (sublinearSepSeparation u) a =
      (Real.exp (2 * (-a).re) * sublinearSepGradSq (sublinearSepSeparation u) a) *
        Real.exp a.re ^ 2 := by
    rw [mul_comm (Real.exp _) _, mul_assoc, ex, mul_one]
  have step2 := mul_le_mul_of_nonneg_right hyp (sq_nonneg (Real.exp a.re))
  have step3 : (C * (sublinearSepSeparation u a - m) / (‖exp a‖ / 2)) ^ 2 * Real.exp a.re ^ 2 =
      4 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := by
    rw [Complex.norm_exp]
    field_simp
    ring
  have Gbound : sublinearSepGradSq (sublinearSepSeparation u) a ≤
      4 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := by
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
  have hηC : 4 * C ^ 2 * (2 * η) ^ 2 = α ^ 2 := by
    rw [hηdef]
    field_simp
    ring
  calc sublinearSepGradSq (sublinearSepSeparation u) a
      ≤ 4 * C ^ 2 * (sublinearSepSeparation u a - m) ^ 2 := Gbound
    _ ≤ 4 * C ^ 2 * (2 * η * sublinearSepSeparation u a) ^ 2 :=
        mul_le_mul_of_nonneg_left sq (by positivity)
    _ = α ^ 2 * sublinearSepSeparation u a ^ 2 := by rw [← hηC]; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_branch_hasFDerivAt
#print axioms TwoAxisHelicoid.sublinear_sep_branch_gradSq
#print axioms TwoAxisHelicoid.sublinear_sep_log_gradient_of_sheet_estimate
