import TwoAxisHelicoid.PaperAUniformSubcriticalBoundOnTheActualAngularHeightDerivativeOfAnOrderedHolomorphicSheetForcesOnlyAQuadraticAngularLossInItsRelativeFullTurnDeficit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem translation_to_any_deep_logarithmic_seed_preserves_the_exact_holomorphic_turn_gap_angular_derivative_and_deficit_and_supplies_a_growing_ordered_analytic_disk
    (F:ℂ→ℂ)(af:AnalyticOnNhd ℂ F {z|0<z.re})(order:∀z:ℂ,0<z.re → 0<(actualComplexFullTurnGap F z).re)
    (w:ℂ)(deep:2*(2*Real.pi+2)<w.re):
    let G(z:ℂ):=F (w+z)
    let R:=w.re/2
    (∀z,actualComplexFullTurnGap G z=actualComplexFullTurnGap F (w+z) ∧ actualSignedAngularHeightDeficit G z=actualSignedAngularHeightDeficit F (w+z)) ∧
    DifferentiableOn ℂ G (ball 0 (R+2*Real.pi+1)) ∧ (∀z∈ball 0 R,0<(actualComplexFullTurnGap G z).re) ∧ (∀z∈ball 0 R,1≤(w+z).re):=by
  intro G R
  have shift(z:ℂ):actualComplexFullTurnGap G z=actualComplexFullTurnGap F (w+z):=by simp only [G,actualComplexFullTurnGap,add_assoc]
  have pos(z:ℂ)(hz:z∈ball 0 (R+2*Real.pi+1)):0<(w+z).re:=by
    have b:=Complex.abs_re_le_norm z
    have d:=mem_ball_zero_iff.mp hz
    rw [Complex.add_re]
    dsimp only [R] at d
    linarith only [d,deep,neg_le_abs z.re,b]
  have far(z:ℂ)(hz:z∈ball 0 R):1≤(w+z).re:=by
    have a:=Complex.abs_re_le_norm z
    have d:=mem_ball_zero_iff.mp hz
    rw [Complex.add_re]
    dsimp only [R] at d
    linarith only [d,deep,neg_le_abs z.re,a,Real.pi_pos]
  refine ⟨fun z=>⟨shift z,?_⟩,fun z hz=>?_,fun z hz=>?_,far⟩
  · dsimp only [actualSignedAngularHeightDeficit,actualAngularHeightDerivative]
    rw [shift,show deriv G z=deriv F (w+z) from deriv_comp_const_add F w z]
  · exact ((af _ (pos z hz)).comp (f:=fun t:ℂ=>w+t) (x:=z) (analyticAt_const.add analyticAt_id)).differentiableAt.differentiableWithinAt
  · rw [shift];exact order _ (zero_lt_one.trans_le (far z hz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.translation_to_any_deep_logarithmic_seed_preserves_the_exact_holomorphic_turn_gap_angular_derivative_and_deficit_and_supplies_a_growing_ordered_analytic_disk
