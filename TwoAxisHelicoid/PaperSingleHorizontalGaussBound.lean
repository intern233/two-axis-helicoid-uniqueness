import TwoAxisHelicoid.NullGaussAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set

/-- For a true null differential, one fixed horizontal derivative and the
height lower bound control both signs of the logarithmic Gauss modulus. -/
theorem real_gauss_log_bound_by_one_horizontal_derivative {p : Fin 3 → ℂ}
    (null : ComplexNull p) (height : 1 ≤ ‖p 2‖) {j : ℂ} (gauss : nullGauss p = exp j) :
    Real.exp |j.re| ≤ 1 + 2 * ‖p 0‖ := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le height)
  let g := exp j
  have pair := (null_gauss_reconstruct null nz).1
  rw [gauss,one_div] at pair
  have prod : (g⁻¹-g)*p 2=p 0*2 := (div_eq_iff (by norm_num : (2:ℂ)≠0)).mp pair
  have bd : ‖g⁻¹-g‖ ≤ 2*‖p 0‖ := calc
    _ ≤ ‖g⁻¹-g‖*‖p 2‖ := le_mul_of_one_le_right (norm_nonneg _) height
    _ = 2*‖p 0‖ := by rw [←norm_mul,prod,norm_mul]; simp [mul_comm]
  have normG : ‖g‖ = Real.exp j.re := norm_exp _
  have normInv : ‖g⁻¹‖ = Real.exp (-j.re) := by rw [norm_inv,normG,Real.exp_neg]
  rcases le_total 0 j.re with pos|neg
  · rw [abs_of_nonneg pos,←normG]
    have t := norm_sub_le g⁻¹ (g⁻¹-g)
    rw [sub_sub_cancel] at t
    linarith [show ‖g⁻¹‖≤1 by rw [normInv]; exact Real.exp_le_one_iff.mpr (by linarith)]
  · rw [abs_of_nonpos neg,←normInv]
    have t := norm_add_le (g⁻¹-g) g
    rw [sub_add_cancel] at t
    linarith [show ‖g‖≤1 by rw [normG]; exact Real.exp_le_one_iff.mpr neg]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_gauss_log_bound_by_one_horizontal_derivative
