import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology
open scoped RealInnerProductSpace ContDiff

/-- A velocity at most linear in spatial radius bounds the derivative
of a proper logarithmic radial exhaustion, including at the origin. -/
theorem log_radial_height_derivative_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℝ → E} {w : E} {t ε : ℝ} (pos : 0 < ε) (D : HasDerivAt X w t)
    (bound : ε*‖w‖ ≤ 1+‖X t‖) :
    DifferentiableAt ℝ (fun s => Real.log (1+‖X s‖^2)) t ∧
      ‖deriv (fun s => Real.log (1+‖X s‖^2)) t‖ ≤ 4/ε := by
  have non : 0 < 1 + ‖X t‖^2 := by positivity
  have derivLog := (D.norm_sq.const_add 1).log non.ne'
  refine ⟨derivLog.differentiableAt,?_⟩
  rw [derivLog.deriv,Real.norm_eq_abs,abs_div,abs_of_pos non,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  rw [div_le_div_iff₀ non pos]
  have cs := abs_real_inner_le_norm (X t) w
  have left : 2 * (abs (inner ℝ (X t) w)) * ε ≤ 2*(‖X t‖*‖w‖)*ε := by gcongr
  have mid : 2*‖X t‖*(ε*‖w‖) ≤ 2*‖X t‖*(1+‖X t‖) := by gcongr
  nlinarith only [left,mid,sq_nonneg (‖X t‖-1),sq_nonneg ‖X t‖]

theorem log_radial_height_interval_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℝ → E} {J : Set ℝ} (conv : Convex ℝ J) {ε : ℝ} (pos : 0 < ε)
    (dx : ∀ t∈J, DifferentiableAt ℝ X t) (speed : ∀ t∈J, ε*‖deriv X t‖ ≤ 1+‖X t‖) :
    ∀ a∈J, ∀ b∈J, |Real.log (1+‖X b‖^2)-Real.log (1+‖X a‖^2)| ≤ (4/ε)*|b-a| := by
  intro a ha b hb
  have data t ht := log_radial_height_derivative_bound pos (dx t ht).hasDerivAt (speed t ht)
  exact conv.norm_image_sub_le_of_norm_deriv_le (fun t ht => (data t ht).1) (fun t ht => (data t ht).2) ha hb
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_radial_height_interval_estimate
