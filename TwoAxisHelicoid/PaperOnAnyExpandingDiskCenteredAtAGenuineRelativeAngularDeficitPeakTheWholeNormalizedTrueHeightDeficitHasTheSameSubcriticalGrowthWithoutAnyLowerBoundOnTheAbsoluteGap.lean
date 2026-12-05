import TwoAxisHelicoid.PaperTranslatingAHolomorphicHeightToAnyDeepLogarithmicSeedPreservesItsTrueTurnGapAngularDerivativeAndDeficitAndGivesGrowingAnalyticDisksWithTheSameOrder
import TwoAxisHelicoid.PaperAWeightedPeakSelectionOnIncreasingHorizontalHalfPlanesControlsAllTranslatedAngularDeficitsByTheSameSubcriticalExponentialAndKeepsTheirCentersDeep
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem at_any_genuine_deep_relative_angular_deficit_peak_a_single_uniform_real_angular_deficit_bound_holds_on_its_whole_inner_logarithmic_disk
    (F:ℂ→ℂ)(af:AnalyticOnNhd ℂ F {z|0<z.re})(order:∀z:ℂ,0<z.re → 0<(actualComplexFullTurnGap F z).re)
    (w:ℂ)(deep:2*(2*Real.pi+2)<w.re){θ:ℝ}
    (positive:0<relativeActualAngularHeightDeficit F w)
    (peak:∀z:ℂ,1≤z.re → relativeActualAngularHeightDeficit F z ≤ 2*relativeActualAngularHeightDeficit F w*Real.exp (θ*dist z w)):
    let G(z:ℂ):=F (w+z)
    let a:=|actualSignedAngularHeightDeficit F w|
    (0<a) ∧ ∀z:ℂ,‖z‖ ≤ w.re/8 → |actualSignedAngularHeightDeficit G z/a| ≤ 4*Real.exp (θ*‖z‖):=by
  intro G a
  let D:=actualComplexFullTurnGap F
  let R:=w.re/2
  have wp:0<w.re:=by linarith only [deep,Real.pi_pos]
  have rp:0<R:=half_pos wp
  have p0:0<(D w).re:=order _ wp
  have ap:0<a:=(div_pos_iff_of_pos_right p0).mp positive
  refine ⟨ap,?_⟩
  obtain ⟨shift,_,_,far⟩:=translation_to_any_deep_logarithmic_seed_preserves_the_exact_holomorphic_turn_gap_angular_derivative_and_deficit_and_supplies_a_growing_ordered_analytic_disk F af order w deep
  have dD:DifferentiableOn ℂ (fun t:ℂ=>D (w+t)) (ball 0 R):=by
    intro t ht
    have pos:0<(w+t).re:=zero_lt_one.trans_le (far t ht)
    have far':0<(w+t+2*Real.pi*I).re:=by simpa using pos
    have a1:AnalyticAt ℂ D (w+t):=((af _ far').comp (f:=fun q:ℂ=>q+2*Real.pi*I) (x:=w+t) (analyticAt_id.add analyticAt_const)).sub (af _ pos)
    exact (a1.comp (f:=fun q:ℂ=>w+q) (x:=t) (analyticAt_const.add analyticAt_id)).differentiableAt.differentiableWithinAt
  intro z hz
  have small:‖z‖ ≤ R/4:=by dsimp only [R];linarith
  have inner:z∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr (by linarith)
  have ds:=a_holomorphic_positive_real_increment_on_an_actual_disk_has_on_its_central_half_a_linear_complex_oscillation_bound_in_terms_of_its_own_marked_real_value (fun t:ℂ=>D (w+t)) rp dD (fun t ht=>order _ (zero_lt_one.trans_le (far t ht))) (show dist z 0≤R/2 by rw [dist_zero_right];linarith)
  simp only [add_zero,dist_zero_right] at ds
  have top:4*‖z‖*(D w).re/R ≤ (D w).re:=by
    apply (div_le_iff₀ rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*‖z‖ ≤ R by linarith) p0.le]
  have b:(D (w+z)).re ≤ 2*(D w).re:=by
    have t:=Complex.re_le_norm (D (w+z)-D w)
    rw [Complex.sub_re] at t
    linarith only [t,ds,top]
  have pt:0<(D (w+z)).re:=order _ (zero_lt_one.trans_le (far z inner))
  have dist:dist (w+z) w=‖z‖:=by simp only [dist_eq_norm,add_sub_cancel_left]
  rw [(shift z).2,abs_div,abs_of_pos ap]
  have ratio:=peak (w+z) (far z inner)
  rw [dist] at ratio
  have lim:|actualSignedAngularHeightDeficit F (w+z)| ≤ (2*(a/(D w).re)*Real.exp (θ*‖z‖))*(D (w+z)).re:=(div_le_iff₀ pt).mp ratio
  apply (div_le_iff₀ ap).mpr
  calc |actualSignedAngularHeightDeficit F (w+z)| ≤ (2*(a/(D w).re)*Real.exp (θ*‖z‖))*(D (w+z)).re:=lim
       _ ≤ (2*(a/(D w).re)*Real.exp (θ*‖z‖))*(2*(D w).re):=mul_le_mul_of_nonneg_left b (by positivity)
       _=4*Real.exp (θ*‖z‖)*a:=by field_simp;norm_num
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_genuine_deep_relative_angular_deficit_peak_a_single_uniform_real_angular_deficit_bound_holds_on_its_whole_inner_logarithmic_disk
