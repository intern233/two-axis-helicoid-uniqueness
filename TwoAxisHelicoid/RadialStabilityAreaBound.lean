import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory

/-- Exact one-dimensional identity underlying the intrinsic radial
stability estimate. The derivatives are actual derivatives of L; no
Gauss--Bonnet or geometric area identification is asserted here. -/
theorem radial_stability_linear_cutoff_identity
    {L L₁ L₂ : ℝ → ℝ} {R : ℝ} (positive : 0<R)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂) :
    (∫ r in (0:ℝ)..R, L r/R^2-2*(1-r/R)^2*L₂ r)=
      2*L₁ 0+4*L 0/R-(3/R^2)*(∫ r in (0:ℝ)..R, L r) := by
  have nonzero : R≠0 := positive.ne'
  have continuousL : Continuous L := continuous_iff_continuousAt.mpr
    (fun r => (first r).continuousAt)
  let F := fun r : ℝ => -2*(1-r/R)^2*L₁ r-(4/R)*(1-r/R)*L r
  have derivative (r : ℝ) : HasDerivAt F (4*L r/R^2-2*(1-r/R)^2*L₂ r) r := by
    have linear : HasDerivAt (fun t : ℝ => 1-t/R) (-1/R) r := by
      simpa only [Pi.sub_apply,id_eq,zero_sub,neg_div] using!
        (hasDerivAt_const r 1).sub ((hasDerivAt_id r).div_const R)
    convert (((linear.pow 2).const_mul (-2)).mul (second r)).sub
      ((linear.const_mul (4/R)).mul (first r)) using 1; simp only [Pi.pow_apply]; ring
  have continuousIntegrand : Continuous (fun r => 4*L r/R^2-2*(1-r/R)^2*L₂ r) := by
    fun_prop
  have integralF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (fun r _ => derivative r) (continuousIntegrand.intervalIntegrable 0 R)
  have endpoint : F R-F 0=2*L₁ 0+4*L 0/R := by
    simp only [F,div_self nonzero,sub_self,zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,sub_zero,zero_div,sub_zero,one_pow,mul_one]
    ring
  rw [endpoint] at integralF
  calc
    (∫ r in (0:ℝ)..R, L r/R^2-2*(1-r/R)^2*L₂ r) =
        (∫ r in (0:ℝ)..R, (4*L r/R^2-2*(1-r/R)^2*L₂ r)-(3/R^2)*L r) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = (∫ r in (0:ℝ)..R, 4*L r/R^2-2*(1-r/R)^2*L₂ r)-
        (3/R^2)*(∫ r in (0:ℝ)..R, L r) := by
      have weighted : IntervalIntegrable (fun r => (3/R^2)*L r) volume 0 R :=
        (continuousL.const_mul (3/R^2)).intervalIntegrable 0 R
      rw [intervalIntegral.integral_sub (continuousIntegrand.intervalIntegrable 0 R)
        weighted,intervalIntegral.integral_const_mul]
    _ = _ := by rw [integralF]

/-- The scalar radial stability inequality yields quadratic area growth
once the actual polar length function and its initial derivative have
been identified. Geometric producers remain separate obligations. -/
theorem radial_stability_quadratic_area_bound
    {L L₁ L₂ : ℝ → ℝ} {R : ℝ} (positive : 0<R)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂)
    (atOrigin : L 0=0) (initialLength : L₁ 0=2*Real.pi)
    (stable : 0≤∫ r in (0:ℝ)..R, L r/R^2-2*(1-r/R)^2*L₂ r) :
    (∫ r in (0:ℝ)..R, L r)≤(4*Real.pi/3)*R^2 := by
  rw [radial_stability_linear_cutoff_identity positive first second continuousSecond,
    atOrigin,initialLength,mul_zero,zero_div,add_zero] at stable
  have factor : 0<3/R^2 := by positivity
  have bound := (le_div_iff₀ factor).mpr (show (∫ r in (0:ℝ)..R, L r)*(3/R^2)≤4*Real.pi by linarith)
  convert bound using 1; field_simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_stability_quadratic_area_bound
