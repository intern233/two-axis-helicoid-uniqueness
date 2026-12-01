import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Two quantitative facts about `Real.smoothTransition`: its derivative is
positive on `(0, 1)`, and it is quartically flat at `1`:
`1 - 200 s⁴ ≤ smoothTransition (1 - s)` for `0 ≤ s ≤ 1/2`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology

theorem tube_expNegInvGlue_eq {y : ℝ} (hy : 0<y) : expNegInvGlue y=Real.exp (-y⁻¹) := by
  simp [expNegInvGlue,not_le.2 hy]

theorem tube_expNegInvGlue_hasDerivAt {y : ℝ} (hy : 0<y) :
    HasDerivAt expNegInvGlue (Real.exp (-y⁻¹)*(y^2)⁻¹) y := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-y⁻¹)*(-(-(y^2)⁻¹))) y :=
    ((hasDerivAt_inv hy.ne').neg).exp
  rw [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with z hz
  exact tube_expNegInvGlue_eq hz

theorem tube_smoothTransition_hasDerivAt {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹)*(x^2)⁻¹*(Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹))-
        Real.exp (-x⁻¹)*(Real.exp (-x⁻¹)*(x^2)⁻¹+-(Real.exp (-(1-x)⁻¹)*((1-x)^2)⁻¹)))/
          (Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹))^2) x := by
  have ga : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹)*(x^2)⁻¹) x := by
    have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹)*(-(-(x^2)⁻¹))) x :=
      ((hasDerivAt_inv h0.ne').neg).exp
    rwa [neg_neg] at h
  have gb : HasDerivAt (fun y : ℝ => Real.exp (-(1-y)⁻¹))
      (-(Real.exp (-(1-x)⁻¹)*((1-x)^2)⁻¹)) x := by
    have h := ((((hasDerivAt_id' x).const_sub 1).inv (sub_pos.2 h1).ne').neg).exp
    convert h using 1
    simp only [Pi.neg_apply,Pi.inv_apply]
    ring
  have den : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)+Real.exp (-(1-y)⁻¹))
      (Real.exp (-x⁻¹)*(x^2)⁻¹+-(Real.exp (-(1-x)⁻¹)*((1-x)^2)⁻¹)) x := ga.add gb
  have q := ga.fun_div den (by positivity)
  apply q.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  simp only [Real.smoothTransition,tube_expNegInvGlue_eq hy.1,tube_expNegInvGlue_eq (sub_pos.2 hy.2)]

theorem tube_smoothTransition_deriv_pos {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    0<deriv Real.smoothTransition x := by
  rw [(tube_smoothTransition_hasDerivAt h0 h1).deriv]
  have ea := Real.exp_pos (-x⁻¹)
  have eb := Real.exp_pos (-(1-x)⁻¹)
  have hx : 0<(x^2)⁻¹ := by positivity
  have hy : 0<((1-x)^2)⁻¹ := by
    have : 0<1-x := by linarith
    positivity
  apply div_pos _ (by positivity)
  have : Real.exp (-x⁻¹)*(x^2)⁻¹*(Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹))-
      Real.exp (-x⁻¹)*(Real.exp (-x⁻¹)*(x^2)⁻¹+-(Real.exp (-(1-x)⁻¹)*((1-x)^2)⁻¹))=
        Real.exp (-x⁻¹)*Real.exp (-(1-x)⁻¹)*((x^2)⁻¹+((1-x)^2)⁻¹) := by ring
  rw [this]
  positivity

/-- Quartic flatness of the transition at `1`. -/
theorem tube_smoothTransition_quartic {s : ℝ} (h0 : 0≤s) (h1 : s≤1/2) :
    1-200*s^4≤Real.smoothTransition (1-s) := by
  rcases h0.eq_or_lt with rfl|hs
  · simp
  have hA : expNegInvGlue (1-s)=Real.exp (-(1-s)⁻¹) := tube_expNegInvGlue_eq (by linarith)
  have hB : expNegInvGlue (1-(1-s))=Real.exp (-s⁻¹) := by
    rw [sub_sub_cancel]
    exact tube_expNegInvGlue_eq hs
  have Apos := Real.exp_pos (-(1-s)⁻¹)
  have Bpos := Real.exp_pos (-s⁻¹)
  have Abound : 1/8≤Real.exp (-(1-s)⁻¹) := by
    have h2 : -2≤-(1-s)⁻¹ := by
      have : (1-s)⁻¹≤2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have e2 : 1/8≤Real.exp (-2) := by
      have big : Real.exp 2<8 := by
        have e1 := Real.exp_one_lt_d9
        have split : Real.exp 2=Real.exp 1*Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [split]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg,one_div,inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
      exact big.le
    exact le_trans e2 (Real.exp_le_exp.mpr h2)
  have Bbound : Real.exp (-s⁻¹)≤24*s^4 := by
    have e4 := Real.pow_div_factorial_le_exp s⁻¹ (inv_pos.2 hs).le 4
    have f4 : ((Nat.factorial 4 : ℕ) : ℝ)=24 := by norm_num [Nat.factorial]
    rw [f4] at e4
    have hs0 : s≠0 := hs.ne'
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (24*s^4)⁻¹=(s⁻¹)^4/24 := by field_simp
      _≤Real.exp s⁻¹ := e4
  unfold Real.smoothTransition
  rw [hA,hB,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 Abound),mul_nonneg (pow_nonneg h0 4) Bpos.le]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_smoothTransition_deriv_pos
#print axioms TwoAxisHelicoid.tube_smoothTransition_quartic
