import TwoAxisHelicoid.PaperEveryComplexTraceWithinOneEighthOfAMovingRoundPhaseHasASingleValuedContinuousRealArgumentInItsActualLocalGauge
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology unitInterval
theorem any_projected_trace_within_one_eighth_of_a_single_round_turn_and_its_true_closing_trace_in_the_endpoint_disk_have_continuous_real_arguments_with_exact_total_increment_two_pi
    (γ δ:C(unitInterval,ℂ)){r:ℝ}(rp:0<r)(φ:ℝ)(front:δ 0=γ 1)(back:δ 1=γ 0)
    (moving:∀t:unitInterval,dist (γ t) ((r:ℂ)*Complex.exp (((φ+2*Real.pi*t.val:ℝ):ℂ)*Complex.I))≤r/8)
    (closing:∀t:unitInterval,dist (δ t) ((r:ℂ)*Complex.exp ((φ:ℂ)*Complex.I))≤r/8):
    ∃A B:C(unitInterval,ℝ),
      (∀t:unitInterval,γ t=(‖γ t‖:ℂ)*Complex.exp ((A t:ℂ)*Complex.I) ∧
        δ t=(‖δ t‖:ℂ)*Complex.exp ((B t:ℂ)*Complex.I)) ∧ A 1=B 0 ∧ B 1=A 0+2*Real.pi:=by
  let θ:C(unitInterval,ℝ):=⟨fun t=>φ+2*Real.pi*t.val,by fun_prop⟩
  let ψ:C(unitInterval,ℝ):=⟨fun _=>φ+2*Real.pi,continuous_const⟩
  have peri:Complex.exp (((φ+2*Real.pi:ℝ):ℂ)*Complex.I)=Complex.exp ((φ:ℂ)*Complex.I):=by
    push_cast;rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have θ₀:θ 0=φ:=by simp [θ]
  have θ₁:θ 1=φ+2*Real.pi:=by simp [θ]
  obtain ⟨A,af⟩:=any_trace_remaining_within_one_eighth_of_a_positive_radius_about_a_moving_circle_point_has_a_continuous_argument_given_by_the_true_phase_plus_the_principal_argument_of_its_rotated_position γ θ rp moving
  obtain ⟨B,bf⟩:=any_trace_remaining_within_one_eighth_of_a_positive_radius_about_a_moving_circle_point_has_a_continuous_argument_given_by_the_true_phase_plus_the_principal_argument_of_its_rotated_position δ ψ rp (fun t=>by change dist (δ t) ((r:ℂ)*Complex.exp (((φ+2*Real.pi:ℝ):ℂ)*Complex.I))≤r/8;rw [peri];exact closing t)
  refine ⟨A,B,fun t=>⟨(af t).2,(bf t).2⟩,?_,?_⟩
  · rw [(af 1).1,(bf 0).1,front,θ₁];rfl
  · rw [(bf 1).1,(af 0).1,back,θ₀]
    change φ+2*Real.pi+Complex.arg (γ 0/Complex.exp (((φ+2*Real.pi:ℝ):ℂ)*Complex.I))=φ+Complex.arg (γ 0/Complex.exp ((φ:ℂ)*Complex.I))+2*Real.pi
    rw [peri];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_projected_trace_within_one_eighth_of_a_single_round_turn_and_its_true_closing_trace_in_the_endpoint_disk_have_continuous_real_arguments_with_exact_total_increment_two_pi
