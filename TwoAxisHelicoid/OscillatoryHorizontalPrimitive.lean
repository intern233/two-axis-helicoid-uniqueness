module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public section

namespace TwoAxisHelicoid
open Complex Set Filter Topology

/-- Integrating the inverse-square majorant gives a uniform bound along the entire ray. -/
theorem inverse_square_primitive_is_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F D : ℝ → E} {C : ℝ} (cn : 0≤C)
    (est : ∀ᶠ t in atTop, HasDerivAt F (D t) t ∧ ‖D t‖≤C/t^2) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ‖F t‖≤L := by
  obtain ⟨a,tail⟩ := eventually_atTop.mp (est.and (eventually_gt_atTop (0:ℝ)))
  let B := fun t : ℝ => ‖F a‖+C*(a⁻¹-t⁻¹)
  have dB (t : ℝ) (ht : a≤t) : HasDerivAt B (C/t^2) t := by
    have d := (((hasDerivAt_inv (tail t ht).2.ne').const_sub a⁻¹).const_mul C).const_add ‖F a‖
    simpa only [B,neg_neg,div_eq_mul_inv] using d
  refine ⟨‖F a‖+C*a⁻¹,?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  have b : ‖F t‖≤B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a:=a) (b:=t)
      (fun x hx => (tail x hx.1).1.1.continuousAt.continuousWithinAt)
      (fun x hx => (tail x hx.1).1.1.hasDerivWithinAt)
      (by simp [B]) (fun x hx => (dB x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (dB x hx.1).hasDerivWithinAt) (fun x hx => (tail x hx.1).1.2) ⟨ht,le_rfl⟩
  dsimp [B] at b
  nlinarith only [b,mul_nonneg cn (inv_nonneg.mpr (tail t ht).2.le)]

/-- An oscillatory horizontal velocity with a smooth amplitude in inverse
height has a bounded primitive. This is the purely imaginary frequency
case of the two horizontal level rays of a measured helicoidal end. -/
theorem oscillatory_horizontal_primitive_bounded {W A : ℝ → ℂ} {a : ℝ} (na : a≠0)
    (ca : ContinuousAt A 0) (da : ∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ A x)
    (sa : ContinuousAt (deriv A) 0)
    (vel : ∀ᶠ t in atTop, HasDerivAt W (exp (((a*t:ℝ):ℂ)*I)*A t⁻¹) t) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ‖W t‖≤L := by
  let μ : ℂ := (a:ℂ)*I
  let U := fun t : ℝ => exp (((a*t:ℝ):ℂ)*I)
  let P := fun t : ℝ => μ⁻¹ * U t * A t⁻¹
  let F := fun t : ℝ => W t-P t
  let D := fun t : ℝ => μ⁻¹*U t*deriv A t⁻¹*((t^2)⁻¹:ℝ)
  have ne : μ≠0 := mul_ne_zero (ofReal_ne_zero.mpr na) I_ne_zero
  have unit (t : ℝ) : ‖U t‖=1 := norm_exp_ofReal_mul_I _
  have dU (t : ℝ) : HasDerivAt U (μ*U t) t := by
    have h := (((hasDerivAt_id t).const_mul a).ofReal_comp.mul_const I)
    have d := (Complex.hasDerivAt_exp (((a*t:ℝ):ℂ)*I)).scomp t h
    simpa [Function.comp_def,U,μ,smul_eq_mul] using! d
  have invlim : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have test : ∀ᶠ t in atTop, HasDerivAt F (D t) t := by
    filter_upwards [vel,invlim.eventually da,eventually_gt_atTop (0:ℝ)] with t dw ds pt
    let j : ℂ := (((t^2)⁻¹:ℝ):ℂ)
    have dA : HasDerivAt (fun s : ℝ => A s⁻¹) ((-j)*deriv A t⁻¹) t := by
      simpa only [j,Function.comp_def,Complex.real_smul,Complex.ofReal_neg] using!
        ds.hasDerivAt.scomp t (hasDerivAt_inv pt.ne')
    have dp : HasDerivAt P ((μ⁻¹*(μ*U t))*A t⁻¹+(μ⁻¹*U t)*((-j)*deriv A t⁻¹)) t :=
      ((dU t).const_mul μ⁻¹).mul dA
    have eq : D t=U t*A t⁻¹-((μ⁻¹*(μ*U t))*A t⁻¹+(μ⁻¹*U t)*((-j)*deriv A t⁻¹)) := by
      change μ⁻¹*U t*deriv A t⁻¹*j=_
      rw [←mul_assoc μ⁻¹ μ,inv_mul_cancel₀ ne,one_mul]
      ring
    rw [eq]
    exact dw.sub dp
  let C := ‖μ⁻¹‖*(‖deriv A 0‖+1)
  have bound : ∀ᶠ t in atTop, ‖D t‖≤C/t^2 := by
    filter_upwards [(sa.tendsto.comp invlim).norm.eventually_lt_const (lt_add_one ‖deriv A 0‖)] with t small
    dsimp [D,C]
    rw [norm_mul,norm_mul,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small.le (norm_nonneg _)) (inv_nonneg.mpr (sq_nonneg t))
  obtain ⟨L,est⟩ := inverse_square_primitive_is_bounded (C:=C) (by dsimp [C]; positivity) (test.and bound)
  refine ⟨L+‖μ⁻¹‖*(‖A 0‖+1),?_⟩
  filter_upwards [est,(ca.tendsto.comp invlim).norm.eventually_lt_const (lt_add_one ‖A 0‖)] with t et at'
  have hp : ‖P t‖≤‖μ⁻¹‖*(‖A 0‖+1) := by
    dsimp [P]
    rw [norm_mul,norm_mul,unit,mul_one]
    exact mul_le_mul_of_nonneg_left at'.le (norm_nonneg _)
  calc
    ‖W t‖ = ‖F t+P t‖ := by simp [F]
    _ ≤ ‖F t‖+‖P t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add et hp
end TwoAxisHelicoid
