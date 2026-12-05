import TwoAxisHelicoid.PaperAnEntireAngularlyPeriodicHolomorphicFunctionOnTheLogarithmicCoverWithStrictlySubunitRadialGrowthAtBothEndsHasNoNonconstantMode
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology
open scoped Topology
theorem an_entire_full_turn_periodic_function_controlled_by_a_strictly_subunit_exponential_of_absolute_log_radius_is_constant
    (F:ℂ→ℂ)(df:Differentiable ℂ F)(per:Periodic F (2*Real.pi*I)){B k:ℝ}(sk:k<1)
    (bound:∀z:ℂ,‖F z‖ ≤ B*Real.exp (k*|z.re|)):
    ∃a:ℂ,∀z,F z=a:=by
  apply an_entire_full_turn_periodic_holomorphic_function_with_strictly_subunit_radial_growth_in_both_directions_is_constant F df per
  · have rt:Tendsto Complex.re (comap Complex.re atBot) atBot:=tendsto_comap
    have lim:Tendsto (fun z:ℂ=>B*Real.exp ((1-k)*z.re)) (comap Complex.re atBot) (𝓝 0):=by
      simpa using ((Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (sub_pos.mpr sk)).mpr rt)).const_mul B)
    apply squeeze_zero' (Eventually.of_forall (fun z=>mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) _ lim
    filter_upwards [rt.eventually_le_atBot (0:ℝ)] with z hz
    calc ‖F z‖*Real.exp z.re ≤ B*Real.exp (k*|z.re|)*Real.exp z.re:=mul_le_mul_of_nonneg_right (bound z) (Real.exp_pos _).le
      _=B*Real.exp ((1-k)*z.re):=by rw [abs_of_nonpos hz,mul_assoc,←Real.exp_add];ring_nf
  · have rt:Tendsto Complex.re (comap Complex.re atTop) atTop:=tendsto_comap
    have lim:Tendsto (fun z:ℂ=>B*Real.exp ((k-1)*z.re)) (comap Complex.re atTop) (𝓝 0):=by
      simpa using ((Real.tendsto_exp_atBot.comp (rt.const_mul_atTop_of_neg (sub_neg.mpr sk))).const_mul B)
    apply squeeze_zero' (Eventually.of_forall (fun z=>div_nonneg (norm_nonneg _) (Real.exp_pos _).le)) _ lim
    filter_upwards [rt.eventually_ge_atTop (0:ℝ)] with z hz
    calc ‖F z‖/Real.exp z.re ≤ B*Real.exp (k*|z.re|)/Real.exp z.re:=div_le_div_of_nonneg_right (bound z) (Real.exp_pos _).le
      _=B*Real.exp ((k-1)*z.re):=by rw [abs_of_nonneg hz,mul_div_assoc,←Real.exp_sub];ring_nf
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_full_turn_periodic_function_controlled_by_a_strictly_subunit_exponential_of_absolute_log_radius_is_constant
