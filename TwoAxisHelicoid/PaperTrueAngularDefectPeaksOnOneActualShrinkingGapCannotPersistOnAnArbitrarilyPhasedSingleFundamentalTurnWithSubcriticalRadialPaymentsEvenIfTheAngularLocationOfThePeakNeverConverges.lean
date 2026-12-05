import TwoAxisHelicoid.PaperAContinuousPeriodicAngularLimitInheritsTheExactSubcriticalRadialEnvelopeFromJustOneMovingFundamentalTurnByCheckingTwoRepresentativesOfEachAngle
import TwoAxisHelicoid.PaperEachLocallyUniformAngularVelocityLimitOfTrueOrderedPhysicalMinimalGraphsHasOneExactMeanOnEveryTurnAndIsPeriodicallySingleValuedBeforeAnyRadialGrowthAssumption
import TwoAxisHelicoid.PaperAfterDividingByAnyAngularPeakScaleThatPaysTheTrueCentralGapAllNormalizedAngularVelocityJumpsAreAutomaticallyLocallyBoundedOnEveryRecenteredWindowOfGenuineMinimalSheets
import TwoAxisHelicoid.PaperTheRealAngularVelocityOfAnySequenceOfActualOrderedPhysicalMinimalLogarithmicGraphsAsymptoticallyEqualsItsOwnFullTurnMeanAfterAnyLocallyBoundedNormalizationWithSubcriticalRadialGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff
theorem any_single_material_fundamental_turn_containing_a_selected_defect_peak_at_any_phase_is_enough_to_exclude_subcritical_radial_growth_of_its_true_relative_angular_velocity
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ){C k:ℝ}(cp:0<C)(k0:0≤k)(k1:k<1)(L:ℝ)(b:ℕ→ℝ):
    let T:=2*Real.pi
    let p:=T • I
    let A(i:ℕ)(z:ℂ):=fderiv ℝ (h i) (w i+z) I
    let D(i:ℕ)(z:ℂ):=h i (w i+z+p)-h i (w i+z)
    let a(i:ℕ):=|A i 0-D i 0/T|
    (∀i,b i∈Icc (-T) 0) → (∀i,0<D i 0 ∧ 0<a i) → (∀ᶠ i in (l:Filter ℕ),D i 0/a i≤L) →
    (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
       ContDiffAt ℝ ∞ (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
       sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ 0<D i z) →
    (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,b i≤z.im → z.im≤b i+T →
       |A i z|≤ C *Real.exp (k*|z.re|)*(a i/D i 0)*D i z) →
    (∀R:ℝ,∃B:ℝ,0≤B ∧ ∀s>0,∀ᶠ t in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      (∀j,|parabolicD j (h t) (w t+z)|≤ s *Real.exp (w t+z).re) ∧
         ∀i j,|parabolicD i (parabolicD j (h t)) (w t+z)|≤ B *Real.exp (w t+z).re) →
    False:=by
  intro T p A D a phase pos paid field strip jets
  let F:=fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)
  have tp:0<T:=by dsimp only [T];positivity
  have rel:∀R>0,TendstoUniformlyOn (fun i z=>D i z/D i 0) (fun _=>1) (l:Filter ℕ) (closedBall (0:ℂ) R):=the_actual_relative_turn_increment_on_any_ordered_genuine_shallow_minimal_sheet_converges_to_one_uniformly_on_each_fixed_closed_logarithmic_disk l h w T (fun R=>(field R).mono (fun _ f z hz=>⟨(f _ hz).1.of_le (by norm_num),(f _ hz).2.1,(f _ hz).2.2.1,sub_pos.mp (f _ hz).2.2.2⟩))
  have actual(R:ℝ):∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,b i≤z.im → z.im≤b i+T → |F i z|≤(2*C)*Real.exp (k*|z.re|):=by
    let S:=|R|+1
    have sp:0<S:=by dsimp only [S];positivity
    have larger:R≤S:=by dsimp only [S];linarith only [le_abs_self R]
    filter_upwards [strip R,Metric.tendstoUniformlyOn_iff.mp (rel S sp) 1 zero_lt_one] with i obs ratio z hz lo hi
    have frac:=ratio z (ball_subset_closedBall (ball_subset_ball larger hz))
    change |1-D i z/D i 0|<1 at frac
    have close:D i z/D i 0≤2:=by linarith only [(abs_lt.mp frac).1]
    have price:C*Real.exp (k*|z.re|)*(D i z/D i 0)≤C*Real.exp (k*|z.re|)*2:=mul_le_mul_of_nonneg_left close (mul_nonneg cp.le (Real.exp_pos _).le)
    change |A i z/a i|≤_
    rw [abs_div,abs_of_pos (pos i).2]
    apply (div_le_iff₀ (pos i).2).mpr ((obs _ hz lo hi).trans ?_)
    calc _=(C*Real.exp (k*|z.re|)*(D i z/D i 0))*a i:=by ring
         _≤(C*Real.exp (k*|z.re|)*2)*a i:=mul_le_mul_of_nonneg_right price (pos i).2.le
         _=_:=by ring
  have localBound:∀R:ℝ,∃M:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,|F i z|≤M:=by
    apply a_budget_on_one_arbitrarily_phased_real_angular_turn_containing_the_marker_and_locally_bounded_true_turn_jumps_propagates_to_every_bounded_logarithmic_window F tp b phase _ (when_the_true_central_gap_is_paid_by_the_chosen_angular_normalization_all_angular_velocity_jumps_on_compact_logarithmic_windows_are_uniformly_bounded_directly_from_the_actual_ordered_minimal_graph l h w a (fun i=>(pos i).2) L paid field)
    intro R
    refine ⟨2*C*Real.exp (k*R),?_⟩
    filter_upwards [actual R] with i obs z hz lo hi
    exact (obs _ hz lo hi).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp hz).le) k0)) (by positivity))
  obtain ⟨v,hv,conv⟩:=genuine_normalized_angular_velocities_of_minimal_physical_logarithmic_sheets_with_vanishing_scale_normalized_slopes_and_bounded_normalized_hessians_have_an_entire_harmonic_locally_uniform_limit l h w a (fun i=>(pos i).2) (fun R=>by
    obtain ⟨M,bd⟩:=localBound R
    exact ⟨M,(field R).and bd |>.mono (fun _ f z hz=>⟨(f.1 _ hz).1,(f.1 _ hz).2.1,f.2 _ hz⟩)⟩) jets
  have cont:Continuous v:=continuous_iff_continuousAt.mpr (fun z=>(hv z (mem_univ _)).1.continuousAt)
  have lim(z:ℂ):Tendsto (fun i=>F i z) (l:Filter ℕ) (𝓝 (v z)):=conv.tendsto_at (mem_univ _)
  obtain ⟨V,av,mean,per⟩:=each_continuous_locally_uniform_limit_of_normalized_true_angular_velocities_on_exhausting_ordered_physical_sheets_has_a_single_common_turn_integral_and_is_periodic_even_without_a_radial_growth_bound l h w a v cont tp conv (fun R=>(field R).mono (fun _ f z hz=>⟨(f _ hz).1.of_le (by norm_num),(f _ hz).2.1,(f _ hz).2.2.1,sub_pos.mp (f _ hz).2.2.2⟩))
  have rate:= a_periodic_limit_of_real_angular_observables_inherits_its_radial_bound_from_one_arbitrarily_moving_fundamental_turn_containing_the_mark_even_if_the_selected_phases_never_converge F v tp b phase lim per (fun x=>2*C*Real.exp (k*|x|)) actual
  have vals:=an_entire_real_harmonic_function_with_the_same_integral_across_all_full_angular_turns_and_subcritical_radial_growth_on_one_turn_is_constant_everywhere v hv V mean (show 0<2*C by positivity) k0 k1 rate
  have tend:Tendsto (fun i=>F i 0-D i 0/a i/T) (l:Filter ℕ) (𝓝 0):=by
    have q:=(lim 0).sub ((av 0).div_const T)
    simpa only [vals 0,T,sub_self] using q
  have one(i:ℕ):|F i 0-D i 0/a i/T|=1:=by
    change |A i 0/a i-D i 0/a i/T|=1
    rw [show A i 0/a i-D i 0/a i/T=(A i 0-D i 0/T)/a i by ring,abs_div,abs_of_pos (pos i).2]
    exact div_self (pos i).2.ne'
  have small:Tendsto (fun i=>|F i 0-D i 0/a i/T|) (l:Filter ℕ) (𝓝 0):=by simpa only [abs_zero] using tend.abs
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall (fun i=>(one i).symm))) small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_single_material_fundamental_turn_containing_a_selected_defect_peak_at_any_phase_is_enough_to_exclude_subcritical_radial_growth_of_its_true_relative_angular_velocity
