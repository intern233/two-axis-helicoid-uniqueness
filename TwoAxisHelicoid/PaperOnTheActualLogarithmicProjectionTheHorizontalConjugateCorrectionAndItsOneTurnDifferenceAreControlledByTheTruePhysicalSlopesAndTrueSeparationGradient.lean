import TwoAxisHelicoid.PaperOneActualGlobalHolomorphicHorizontalComponentHasQuadraticallySmallSlopeOnEveryPointOfAnEntireConnectedTrueMaterialLogarithmicSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- No height offset enters the correction law. Even its absolute size is second order in the true Cartesian slope. -/
theorem the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound(p v:ℂ):
    ‖horizontalGraphConjugateError p v‖≤2*‖p‖^2*‖v‖:=by
  have h:=the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum p 0 v (by simp)
  have z:horizontalGraphConjugateError 0 v=0:=by simp [horizontalGraphConjugateError,horizontalGraphAreaFactor]
  rw [z,sub_zero,norm_zero,add_zero,sub_zero] at h
  nlinarith only [h]
/-- The single physical component selected on a connected material sheet has a quadratic absolute derivative; at identical projected points its two derivatives differ by the product of the true physical slope and the actual slope difference. -/
theorem the_horizontal_correction_on_an_actual_unwrapped_graph_has_an_absolute_quadratic_derivative_and_a_one_turn_derivative_difference_controlled_by_the_actual_cartesian_separation_gradient
    (f h:ℂ→ℂ)(E:ℂ→ℂ)(U:Set ℂ)
    (law:∀z∈U,∀v,fderiv ℝ f z v=horizontalGraphConjugateError (h z) (v*E z)):
    (∀z∈U,∀v,‖fderiv ℝ f z v‖≤2*‖h z‖^2*‖v‖*‖E z‖) ∧
    (∀z∈U,∀z'∈U,E z=E z'→‖h z'‖≤1→∀v,
      ‖fderiv ℝ f z v-fderiv ℝ f z' v‖≤2*(‖h z‖+‖h z'‖)*‖h z-h z'‖*‖v‖*‖E z‖):=by
  constructor
  · intro z hz v
    rw [law _ hz]
    simpa only [norm_mul,mul_assoc] using the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound (h z) (v*E z)
  · intro z hz z' hz' e small v
    rw [law _ hz,law _ hz',←e]
    simpa only [norm_mul,mul_assoc] using the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum (h z) (h z') (v*E z) small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_horizontal_correction_on_an_actual_unwrapped_graph_has_an_absolute_quadratic_derivative_and_a_one_turn_derivative_difference_controlled_by_the_actual_cartesian_separation_gradient
