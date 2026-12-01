import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.ProjIcc

/-!
# CM I §II.1, step T8 (A7): a differentiable angle lift

For a `C¹` curve `P : [s₀, s₁] → ℂ ∖ {0}` there is a continuous angle `β` with
`P = |P| e^{iβ}` whose increment is `∫ Im (P′ / P)` (`almost_flat_normal_angle_lift`). The angle
is built from the logarithmic primitive `L(s) = ∫_{s₀}^{s} P′/P`: `P e^{-L}` has derivative
zero, so `P = P(s₀) e^{L}` and `β = arg P(s₀) + Im L`. This is how CM's "the Gauss map of the
projected curve covers `S¹` three times" (T8) is turned into an inequality: the increment of
`β` is estimated pointwise through `Im (P′/P) = Im (P̄ P′) / |P|²`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped Interval Topology

/-- **Angle lift (A7).** A `C¹` curve `P` in `ℂ ∖ {0}` on `[s₀, s₁]` has a continuous angle
`β` with `P = |P| e^{iβ}` and `β s₁ - β s₀ = ∫ Im (P′ / P)`. -/
theorem almost_flat_normal_angle_lift {P P' : ℝ → ℂ} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (derivative : ∀ s ∈ Icc s₀ s₁, HasDerivAt P (P' s) s)
    (continuous' : ContinuousOn P' (Icc s₀ s₁))
    (nonzero : ∀ s ∈ Icc s₀ s₁, P s ≠ 0) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Icc s₀ s₁) ∧
      (∀ s ∈ Icc s₀ s₁, P s = (‖P s‖ : ℂ) * Complex.exp ((β s : ℂ) * I)) ∧
      β s₁ - β s₀ = ∫ s in s₀..s₁, (P' s / P s).im := by
  have continuousP : ContinuousOn P (Icc s₀ s₁) := fun s hs =>
    (derivative s hs).continuousAt.continuousWithinAt
  have continuousG : ContinuousOn (fun s => P' s / P s) (Icc s₀ s₁) :=
    continuous'.div continuousP nonzero
  let g : ℝ → ℂ := IccExtend hs (fun s : Icc s₀ s₁ => P' s / P s)
  have gcont : Continuous g :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp continuousG)
  have geq : ∀ s ∈ Icc s₀ s₁, g s = P' s / P s := fun s hσ => IccExtend_of_mem hs _ hσ
  let Lf : ℝ → ℂ := fun s => ∫ σ in s₀..s, g σ
  have Lderiv : ∀ s, HasDerivAt Lf (g s) s := fun s =>
    (gcont.integral_hasStrictDerivAt s₀ s).hasDerivAt
  have Lcont : Continuous Lf := continuous_iff_continuousAt.mpr fun s => (Lderiv s).continuousAt
  let Q : ℝ → ℂ := fun s => P s * Complex.exp (-Lf s)
  have Qderiv : ∀ s ∈ Icc s₀ s₁, HasDerivAt Q 0 s := by
    intro s hs
    have e := (Lderiv s).neg.cexp
    have prod := (derivative s hs).mul e
    convert prod using 1
    rw [geq s hs]
    have hP := nonzero s hs
    have hdiv : P s * (P' s / P s) = P' s := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ (P' s) hP
    linear_combination (Complex.exp (-Lf s)) * hdiv
  have Qconst : ∀ s ∈ Icc s₀ s₁, Q s = Q s₀ :=
    constant_of_has_deriv_right_zero (fun s hs => (Qderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (Qderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have L0 : Lf s₀ = 0 := intervalIntegral.integral_same
  have Pform : ∀ s ∈ Icc s₀ s₁, P s = P s₀ * Complex.exp (Lf s) := by
    intro s hs
    have h := Qconst s hs
    simp only [Q, L0, neg_zero, Complex.exp_zero, mul_one] at h
    calc P s = P s * Complex.exp (-Lf s) * Complex.exp (Lf s) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = P s₀ * Complex.exp (Lf s) := by rw [h]
  have expSplit : ∀ z : ℂ, Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp ((z.im : ℂ) * I) := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.exp_add, Complex.ofReal_exp]
  refine ⟨fun s => Complex.arg (P s₀) + (Lf s).im, ?_, ?_, ?_⟩
  · exact (continuous_const.add (Complex.continuous_im.comp Lcont)).continuousOn
  · intro s hs
    rw [Pform s hs, norm_mul, Complex.norm_exp, expSplit (Lf s)]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (P s₀)]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · have integrable : IntervalIntegrable g volume s₀ s₁ := gcont.intervalIntegrable s₀ s₁
    have commute := Complex.imCLM.intervalIntegral_comp_comm integrable
    simp only [Complex.imCLM_apply] at commute
    simp only [L0, Complex.zero_im, add_zero]
    rw [add_sub_cancel_left]
    show (∫ σ in s₀..s₁, g σ).im = _
    rw [← commute]
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hs] at hσ
    simp only [geq σ hσ]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_angle_lift
