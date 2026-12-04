import TwoAxisHelicoid.OscillatoryHorizontalPrimitive
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology

/-- A quadratic unit phase gives bounded horizontal displacement even when
its amplitude has a nonzero limiting value. The amplitude is evaluated in
an inverse ray coordinate and may be complex. -/
theorem quadratic_oscillatory_ray_bounded {W A : ℝ → ℂ} {a : ℝ} (na : a ≠ 0)
    (an : AnalyticAt ℝ A 0)
    (vel : ∀ᶠ t in atTop, HasDerivAt W (exp (((a*t^2:ℝ):ℂ)*I)*A t⁻¹) t) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ‖W t‖ ≤ L := by
  let μ : ℂ := (2*a:ℝ)*I
  let U := fun t : ℝ => exp (((a*t^2:ℝ):ℂ)*I)
  let J := fun u : ℝ => (u:ℂ)*A u
  let P := fun t : ℝ => μ⁻¹*U t*J t⁻¹
  let F := fun t : ℝ => W t-P t
  let D := fun t : ℝ => μ⁻¹*U t*deriv J t⁻¹*((t^2)⁻¹:ℝ)
  have ne : μ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) na)) I_ne_zero
  have aj : AnalyticAt ℝ J 0 := (Complex.ofRealCLM.analyticAt 0).mul an
  have unit (t : ℝ) : ‖U t‖=1 := norm_exp_ofReal_mul_I _
  have dU (t : ℝ) : HasDerivAt U (μ*(t:ℂ)*U t) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul a).ofReal_comp.mul_const I)
    have d := (Complex.hasDerivAt_exp (((a*t^2:ℝ):ℂ)*I)).scomp t h
    convert d using 1
    · rfl
    · simp [U,μ,smul_eq_mul]
      ring
  have invlim : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have test : ∀ᶠ t in atTop, HasDerivAt F (D t) t := by
    filter_upwards [vel,invlim.eventually aj.eventually_analyticAt,eventually_gt_atTop (0:ℝ)] with t dw atJ pt
    let j : ℂ := (((t^2)⁻¹:ℝ):ℂ)
    have dJ : HasDerivAt (fun s : ℝ => J s⁻¹) ((-j)*deriv J t⁻¹) t := by
      simpa only [j,Function.comp_def,Complex.real_smul,Complex.ofReal_neg] using!
        atJ.differentiableAt.hasDerivAt.scomp t (hasDerivAt_inv pt.ne')
    have dp := ((dU t).const_mul μ⁻¹).mul dJ
    have eq : D t = U t*A t⁻¹ -
        (μ⁻¹*(μ*(t:ℂ)*U t)*J t⁻¹ + μ⁻¹*U t*((-j)*deriv J t⁻¹)) := by
      change μ⁻¹*U t*deriv J t⁻¹*j = _
      dsimp [J]
      push_cast
      field_simp [ne,ofReal_ne_zero.mpr pt.ne']
      ring
    rw [eq]
    exact dw.sub dp
  let C := ‖μ⁻¹‖*(‖deriv J 0‖+1)
  have bound : ∀ᶠ t in atTop, ‖D t‖≤C/t^2 := by
    filter_upwards [(aj.deriv.continuousAt.tendsto.comp invlim).norm.eventually_lt_const
      (lt_add_one ‖deriv J 0‖)] with t small
    dsimp [D,C]
    rw [norm_mul,norm_mul,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small.le (norm_nonneg _)) (inv_nonneg.mpr (sq_nonneg t))
  obtain ⟨L,est⟩ := inverse_square_primitive_is_bounded (C:=C) (by dsimp [C]; positivity) (test.and bound)
  refine ⟨L+‖μ⁻¹‖*(‖J 0‖+1),?_⟩
  filter_upwards [est,(aj.continuousAt.tendsto.comp invlim).norm.eventually_lt_const (lt_add_one ‖J 0‖)] with t et ht
  have hp : ‖P t‖ ≤ ‖μ⁻¹‖*(‖J 0‖+1) := by
    dsimp [P]
    rw [norm_mul,norm_mul,unit,mul_one]
    exact mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)
  exact (show ‖W t‖ ≤ ‖F t‖+‖P t‖ by simpa [F] using norm_add_le (F t) (P t)).trans (add_le_add et hp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_oscillatory_ray_bounded
