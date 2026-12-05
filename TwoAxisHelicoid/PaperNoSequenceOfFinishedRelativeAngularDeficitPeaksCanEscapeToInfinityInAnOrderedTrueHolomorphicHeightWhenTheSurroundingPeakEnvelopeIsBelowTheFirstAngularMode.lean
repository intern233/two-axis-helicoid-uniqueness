import TwoAxisHelicoid.PaperOnAnyExpandingDiskCenteredAtAGenuineRelativeAngularDeficitPeakTheWholeNormalizedTrueHeightDeficitHasTheSameSubcriticalGrowthWithoutAnyLowerBoundOnTheAbsoluteGap
import TwoAxisHelicoid.PaperTheTrueAngularDerivativeOfAnySequenceOfActualOrderedHolomorphicHeightsAgreesAsymptoticallyWithItsFullTurnAverageWheneverItsNormalizedDeficitHasStrictlySubcriticalRadialGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem an_ordered_holomorphic_height_on_the_whole_right_logarithmic_halfplane_has_no_deep_nonvanishing_relative_angular_deficit_peaks_with_subcritical_exponential_surrounding_growth
    {ι:Type*}(l:Ultrafilter ι)(F:ℂ→ℂ)(af:AnalyticOnNhd ℂ F {z|0<z.re})(order:∀z:ℂ,0<z.re → 0<(actualComplexFullTurnGap F z).re)
    (w:ι→ℂ)(far:Tendsto (fun i=>(w i).re) (l:Filter ι) atTop){θ c:ℝ}(t0:0≤θ)(t1:θ<1)(cp:0<c)
    (peak:∀i,c ≤ relativeActualAngularHeightDeficit F (w i) ∧ ∀z:ℂ,1≤z.re → relativeActualAngularHeightDeficit F z ≤ 2*relativeActualAngularHeightDeficit F (w i)*Real.exp (θ*dist z (w i))):False:=by
  let G(i:ι)(z:ℂ):=F (w i+z)
  let a(i:ι):=|actualSignedAngularHeightDeficit F (w i)|
  let R(i:ι):=(w i).re/2
  have rad:Tendsto R (l:Filter ι) atTop:=far.atTop_div_const (by norm_num)
  have deep:=far.eventually_gt_atTop (2*(2*Real.pi+2))
  have field:∀ᶠ i in (l:Filter ι),0<a i ∧ DifferentiableOn ℂ (G i) (ball 0 (R i+2*Real.pi+1)) ∧
      (∀z∈ball 0 (R i),0<(actualComplexFullTurnGap (G i) z).re) ∧ (actualComplexFullTurnGap (G i) 0).re≤(1/c)*a i:=by
    filter_upwards [deep] with i hi
    obtain ⟨shift,diff,pos,_⟩:=translation_to_any_deep_logarithmic_seed_preserves_the_exact_holomorphic_turn_gap_angular_derivative_and_deficit_and_supplies_a_growing_ordered_analytic_disk F af order (w i) hi
    have b:= at_any_genuine_deep_relative_angular_deficit_peak_a_single_uniform_real_angular_deficit_bound_holds_on_its_whole_inner_logarithmic_disk F af order (w i) hi (cp.trans_le (peak i).1) (peak i).2
    have right:0<(actualComplexFullTurnGap F (w i)).re:=order _ (by linarith only [hi,Real.pi_pos])
    refine ⟨b.1,diff,pos,?_⟩
    rw [(shift 0).1,add_zero]
    have q: c*(actualComplexFullTurnGap F (w i)).re ≤ a i:=(le_div_iff₀ right).mp (peak i).1
    calc _≤a i/c:=(le_div_iff₀ cp).mpr ((mul_comm _ _).trans_le q)
         _=_:=by ring
  let e(i:ι)(z:ℂ):=actualSignedAngularHeightDeficit (G i) z/a i
  have eu(r:ℝ):∀ᶠ i in (l:Filter ι),∀z:ℂ,‖z‖≤r → |e i z|≤4*Real.exp (θ*‖z‖):=by
    filter_upwards [deep,far.eventually_gt_atTop (8*r)] with i hi wide z small
    exact (at_any_genuine_deep_relative_angular_deficit_peak_a_single_uniform_real_angular_deficit_bound_holds_on_its_whole_inner_logarithmic_disk F af order _ hi (cp.trans_le (peak i).1) (peak i).2).2 z (by linarith only [small,wide])
  have bounds(r:ℝ):∃M:ℝ,∀ᶠ i in (l:Filter ι),∀z∈ball (0:ℂ) r,|e i z|≤M:=by
    refine ⟨4*Real.exp (θ*r),(eu r).mono ?_⟩
    intro i reg z hz
    have h:‖z‖≤r:=(mem_ball_zero_iff.mp hz).le
    exact (reg _ h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t0)) (by norm_num))
  let B:=4*Real.exp (θ*(2*Real.pi))
  have bp:0<B:=by dsimp only [B];positivity
  have rate(z:ℂ)(z0:0≤z.im)(zt:z.im≤2*Real.pi):∀ᶠ i in (l:Filter ι),|e i z|≤B*Real.exp (θ*|z.re|):=by
    have nz:‖z‖≤|z.re|+2*Real.pi:=by
      calc ‖z‖=‖(z.re:ℂ)+(z.im:ℂ)*I‖:=by rw [Complex.re_add_im]
           _≤‖(z.re:ℂ)‖+‖(z.im:ℂ)*I‖:=norm_add_le _ _
           _≤|z.re|+2*Real.pi:=by simpa [Real.norm_eq_abs,abs_of_nonneg z0] using add_le_add_left zt |z.re|
    filter_upwards [eu ‖z‖] with i localfield
    apply (localfield z le_rfl).trans
    calc 4*Real.exp (θ*‖z‖) ≤ 4*Real.exp (θ*(|z.re|+2*Real.pi)):=by gcongr
         _=B*Real.exp (θ*|z.re|):=by dsimp only [B];rw [mul_add,Real.exp_add];ring
  have van:=for_a_sequence_of_genuine_ordered_holomorphic_heights_the_actual_angular_derivative_equals_its_full_turn_mean_asymptotically_after_any_locally_bounded_subcritical_radial_normalization l G a R rad field bp t0 t1 bounds rate 0
  have one:∀ᶠ i in (l:Filter ι),|e i 0|=1:=by
    filter_upwards [deep] with i hi
    obtain ⟨trans,_,_,_⟩:=translation_to_any_deep_logarithmic_seed_preserves_the_exact_holomorphic_turn_gap_angular_derivative_and_deficit_and_supplies_a_growing_ordered_analytic_disk F af order (w i) hi
    have hp:=(at_any_genuine_deep_relative_angular_deficit_peak_a_single_uniform_real_angular_deficit_bound_holds_on_its_whole_inner_logarithmic_disk F af order _ hi (cp.trans_le (peak i).1) (peak i).2).1
    dsimp only [e,G,a]
    rw [abs_div,(trans 0).2,add_zero,abs_abs,div_self (ne_of_gt hp)]
  have lim:Tendsto (fun i=>|e i 0|) (l:Filter ι) (𝓝 0):=by simpa only [abs_zero] using van.abs
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (one.mono (fun _ h=>h.symm))) lim)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_ordered_holomorphic_height_on_the_whole_right_logarithmic_halfplane_has_no_deep_nonvanishing_relative_angular_deficit_peaks_with_subcritical_exponential_surrounding_growth
