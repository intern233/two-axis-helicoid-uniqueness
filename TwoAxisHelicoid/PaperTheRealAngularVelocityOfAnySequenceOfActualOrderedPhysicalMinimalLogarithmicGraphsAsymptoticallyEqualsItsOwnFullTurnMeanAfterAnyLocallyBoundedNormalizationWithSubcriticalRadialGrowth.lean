import TwoAxisHelicoid.PaperEveryActualFullTurnGapOfASequenceOfPhysicalLogarithmicGraphsDividedByTheSameAngularVelocityScaleConvergesExactlyToTheFiniteAngularMeanIntegralOfItsTrueContinuousLimit
import TwoAxisHelicoid.PaperAnEntireHarmonicLimitOfTrueAngularVelocitiesWithTheSameMeanOnEveryPhysicalFullTurnAndStrictlySubcriticalRadialGrowthMustEqualThatMeanPointwise
import TwoAxisHelicoid.PaperForAnyTrueOrderedAngularFullTurnOfAnActualShallowMinimalGraphItsRelativePhysicalSeparationBecomesSpatiallyConstantOnRecenteredExhaustingLogarithmicDisks
import TwoAxisHelicoid.PaperAnyLocallyBoundedNormalizationOfTheActualAngularVelocityOfRecenteredShallowMinimalSheetsWithVanishingPhysicalSlopeAndBoundedNormalizedHessianHasAnEntireHarmonicLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff Interval
theorem for_true_physically_ordered_minimal_graphs_with_vanishing_normalized_slope_the_normalized_material_angular_derivative_agrees_with_the_true_full_turn_mean_at_every_fixed_offset_if_the_first_radial_mode_is_excluded
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(pos:∀i,0<a i){B k:ℝ}(bp:0<B)(k0:0≤k)(k1:k<1):
    let T:=2*Real.pi
    let F:=fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)
    let D:=fun i z=>h i (w i+z+T • I)-h i (w i+z)
    (∀R:ℝ,∃M:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
       ContDiffAt ℝ ∞ (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
       sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ 0<D i z ∧ |F i z|≤M) →
    (∀R:ℝ,∃C:ℝ,0≤C ∧ ∀s>0,∀ᶠ t in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      (∀j,|parabolicD j (h t) (w t+z)|≤ s *Real.exp (w t+z).re) ∧
         ∀i j,|parabolicD i (parabolicD j (h t)) (w t+z)|≤ C *Real.exp (w t+z).re) →
    (∀z:ℂ,0≤z.im → z.im≤T → ∀ᶠ i in (l:Filter ℕ),|F i z|≤ B *Real.exp (k*|z.re|)) →
    ∀z:ℂ,Tendsto (fun i=>F i z-(D i z/a i)/T) (l:Filter ℕ) (𝓝 0):=by
  intro T F D model jets rate
  have tp:0<T:=by dsimp only [T];positivity
  obtain ⟨v,hv,cv⟩:=genuine_normalized_angular_velocities_of_minimal_physical_logarithmic_sheets_with_vanishing_scale_normalized_slopes_and_bounded_normalized_hessians_have_an_entire_harmonic_locally_uniform_limit l h w a pos (fun R=>by
    obtain ⟨M,ok⟩:=model R
    exact ⟨M,ok.mono fun _ fi z hz=>⟨(fi _ hz).1,(fi _ hz).2.1,(fi _ hz).2.2.2.2⟩⟩) jets
  have con:Continuous v:=continuous_iff_continuousAt.mpr (fun x=>(hv x (mem_univ _)).1.continuousAt)
  have atv(z:ℂ):Tendsto (fun i=>F i z) (l:Filter ℕ) (𝓝 (v z)):=cv.tendsto_at (mem_univ _)
  let V(z:ℂ):=∫t in 0..T,v (z+t • I)
  have avg(z:ℂ):Tendsto (fun i=>D i z/a i) (l:Filter ℕ) (𝓝 (V z)):=by
    have lim:=the_full_turn_height_increment_divided_by_the_same_true_angular_velocity_scale_converges_to_the_exact_integral_of_the_locally_uniform_angular_limit l h w a v con (fun R=>((model R).choose_spec).mono (fun _ f z hz=>(f _ hz).1.of_le (by norm_num))) cv z tp
    simpa only [D,V,add_assoc] using lim
  have rel:∀z:ℂ,Tendsto (fun i=>D i z/D i 0) (l:Filter ℕ) (𝓝 1):=the_actual_relative_height_increment_across_one_ordered_turn_of_each_genuine_shallow_physical_graph_converges_to_one_at_every_fixed_offset_on_its_recentered_logarithmic_disks l h w T (fun R=>((model R).choose_spec).mono (fun i f z hz=>⟨(f _ hz).1.of_le (by norm_num),(f _ hz).2.1,(f _ hz).2.2.1,sub_pos.mp (f _ hz).2.2.2.1⟩))
  have center:∀ᶠ i in (l:Filter ℕ),0<D i 0:=((model 1).choose_spec).mono fun _ fi=>(fi 0 (mem_ball_self zero_lt_one)).2.2.2.1
  have identical(z:ℂ):V z=V 0:=by
    have product: Tendsto (fun i=>D i z/D i 0*(D i 0/a i)) (l:Filter ℕ) (𝓝 (V 0)):=by simpa only [one_mul] using (rel z).mul (avg 0)
    apply tendsto_nhds_unique (avg z) (product.congr' ?_)
    filter_upwards [center] with i ne
    field_simp [ne.ne']
  have growth(z:ℂ)(zl:0≤z.im)(zh:z.im≤T):|v z|≤B*Real.exp (k*|z.re|):=le_of_tendsto (atv z).abs (rate z zl zh)
  have vals:=an_entire_real_harmonic_function_with_the_same_integral_across_all_full_angular_turns_and_subcritical_radial_growth_on_one_turn_is_constant_everywhere v hv (V 0) identical bp k0 k1 growth
  intro z
  have both:=(atv z).sub ((avg z).div_const T)
  simpa only [vals z,identical z,T,sub_self] using both
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_true_physically_ordered_minimal_graphs_with_vanishing_normalized_slope_the_normalized_material_angular_derivative_agrees_with_the_true_full_turn_mean_at_every_fixed_offset_if_the_first_radial_mode_is_excluded
