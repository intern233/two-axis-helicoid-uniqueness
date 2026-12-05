import TwoAxisHelicoid.PaperTheExactAngularDerivativeOfAGenuineHolomorphicHeightTakesItsActualFullTurnAverageAtAnInteriorAngleAndItsOneTurnDifferenceIsTheAngularDerivativeOfTheTrueGap
import TwoAxisHelicoid.PaperEveryPositiveTrueFullTurnGapOnAnEntireExteriorLogarithmicHalfPlaneHasAQuantitativeInverseQuadraticAngularLowerBoundFromItsOwnReferenceGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
def relativeActualAngularHeightDeficit (F:ℂ→ℂ)(z:ℂ):ℝ:=|actualSignedAngularHeightDeficit F z|/(actualComplexFullTurnGap F z).re
theorem the_true_angular_height_derivative_bound_and_strict_physical_turn_order_on_the_whole_exterior_log_halfplane_bound_the_relative_angular_deficit_by_only_a_quadratic_angular_factor
    (F:ℂ→ℂ)(af:AnalyticOnNhd ℂ F {z|0<z.re})(order:∀z:ℂ,0<z.re → 0<(actualComplexFullTurnGap F z).re)
    {B α:ℝ}(bp:0<B)(angular:∀z:ℂ,1≤z.re → |actualAngularHeightDerivative F z|≤B*Real.exp (α*z.re)):
    ∃C>0,∀z:ℂ,1≤z.re → relativeActualAngularHeightDeficit F z≤C*(1+‖z‖)^2*Real.exp (α*z.re):=by
  let D:=actualComplexFullTurnGap F
  have d1:0<(D 1).re:=order 1 (by norm_num)
  have ad:AnalyticOnNhd ℂ D {z|0<z.re}:=by
    intro z hz
    have pos:0<(z+2*Real.pi*I).re:=by simpa using hz
    exact ((af _ pos).comp (f:=fun w:ℂ=>w+2*Real.pi*I) (x:=z) (analyticAt_id.add analyticAt_const)).sub (af _ hz)
  refine ⟨4*B/(D 1).re,div_pos (by positivity) d1,?_⟩
  intro z hz
  have zp:0<z.re:=zero_lt_one.trans_le hz
  have dp:0<(D z).re:=order z zp
  obtain ⟨t,_,mv⟩:=(at_each_actual_full_turn_of_a_holomorphic_height_an_interior_angular_derivative_equals_its_true_mean_and_the_angular_derivative_changes_by_the_real_full_turn_gap_differential F z (fun t ht=>(af _ (by change 0<(z+(t:ℂ)*I).re;simpa using zp)).differentiableAt)).1
  have bound:|(D z).re/(2*Real.pi)|≤B*Real.exp (α*z.re):=by
    change |(actualComplexFullTurnGap F z).re/(2*Real.pi)|≤_
    rw [←mv]
    simpa only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using angular (z+(t:ℂ)*I) (by simpa using hz)
  have ed:|actualSignedAngularHeightDeficit F z|≤2*(B*Real.exp (α*z.re)):=by
    apply (abs_sub _ _).trans
    linarith only [angular z hz,bound]
  have low:=( a_positive_holomorphic_full_turn_increment_on_the_right_halfplane_has_at_every_logarithmic_position_an_inverse_quadratic_lower_bound_given_by_its_own_reference_gap D ad order zp)
  have nz:‖z+1‖≤1+‖z‖:=by simpa only [norm_one,add_comm] using norm_add_le z (1:ℂ)
  have l:(D 1).re≤2*(1+‖z‖)^2*(D z).re:=by
    calc (D 1).re ≤ (D 1).re*z.re:=le_mul_of_one_le_right d1.le hz
         _≤2*‖z+1‖^2*(D z).re:=low
         _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nz 2) (by norm_num)) dp.le
  apply (div_le_iff₀ dp).mpr
  have mult:=mul_le_mul_of_nonneg_left l (show 0≤2*(B*Real.exp (α*z.re)) by positivity)
  calc |actualSignedAngularHeightDeficit F z| ≤ 2*(B*Real.exp (α*z.re)):=ed
       _ ≤ (4*B/(D 1).re*(1+‖z‖)^2*Real.exp (α*z.re))*(D z).re:=by
         calc _ ≤ (2*(B*Real.exp (α*z.re))*(2*(1+‖z‖)^2*(D z).re))/(D 1).re:=(le_div_iff₀ d1).mpr (by simpa only [mul_comm (2*(B*Real.exp (α*z.re))) (D 1).re] using mult)
              _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_angular_height_derivative_bound_and_strict_physical_turn_order_on_the_whole_exterior_log_halfplane_bound_the_relative_angular_deficit_by_only_a_quadratic_angular_factor
