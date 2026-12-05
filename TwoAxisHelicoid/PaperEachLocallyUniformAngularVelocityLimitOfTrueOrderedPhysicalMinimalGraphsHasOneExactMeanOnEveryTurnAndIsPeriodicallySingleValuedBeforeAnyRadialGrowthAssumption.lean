import TwoAxisHelicoid.PaperEveryActualFullTurnGapOfASequenceOfPhysicalLogarithmicGraphsDividedByTheSameAngularVelocityScaleConvergesExactlyToTheFiniteAngularMeanIntegralOfItsTrueContinuousLimit
import TwoAxisHelicoid.PaperAnEntireHarmonicLimitOfTrueAngularVelocitiesWithTheSameMeanOnEveryPhysicalFullTurnAndStrictlySubcriticalRadialGrowthMustEqualThatMeanPointwise
import TwoAxisHelicoid.PaperForAnyTrueOrderedAngularFullTurnOfAnActualShallowMinimalGraphItsRelativePhysicalSeparationBecomesSpatiallyConstantOnRecenteredExhaustingLogarithmicDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ContDiff Interval
theorem each_continuous_locally_uniform_limit_of_normalized_true_angular_velocities_on_exhausting_ordered_physical_sheets_has_a_single_common_turn_integral_and_is_periodic_even_without_a_radial_growth_bound
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(v:ℂ→ℝ)(con:Continuous v){T:ℝ}(tp:0<T)
    (cv:TendstoLocallyUniformlyOn (fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)) v (l:Filter ℕ) univ)
    (field:∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      ContDiffAt ℝ 2 (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
      sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ h i (w i+z)<h i (w i+z+T • I)):
    let D:=fun i z=>h i (w i+z+T • I)-h i (w i+z)
    ∃C:ℝ,(∀z:ℂ,Tendsto (fun i=>D i z/a i) (l:Filter ℕ) (𝓝 C)) ∧
       (∀z:ℂ,(∫t in 0..T,v (z+t • I))=C) ∧ Periodic v (T • I):=by
  intro D
  let V(z:ℂ):=∫t in 0..T,v (z+t • I)
  have avg(z:ℂ):Tendsto (fun i=>D i z/a i) (l:Filter ℕ) (𝓝 (V z)):=by
    have lim:=the_full_turn_height_increment_divided_by_the_same_true_angular_velocity_scale_converges_to_the_exact_integral_of_the_locally_uniform_angular_limit l h w a v con (fun R=>(field R).mono (fun _ f z hz=>(f _ hz).1)) cv z tp
    simpa only [D,V,add_assoc] using lim
  have rel:= the_actual_relative_height_increment_across_one_ordered_turn_of_each_genuine_shallow_physical_graph_converges_to_one_at_every_fixed_offset_on_its_recentered_logarithmic_disks l h w T field
  have center:∀ᶠ i in (l:Filter ℕ),0<D i 0:=(field 1).mono fun _ fi=>sub_pos.mpr (fi 0 (mem_ball_self zero_lt_one)).2.2.2
  have identical(z:ℂ):V z=V 0:=by
    have product:Tendsto (fun i=>D i z/D i 0*(D i 0/a i)) (l:Filter ℕ) (𝓝 (V 0)):=by simpa only [one_mul] using (rel z).mul (avg 0)
    apply tendsto_nhds_unique (avg z) (product.congr' ?_)
    filter_upwards [center] with i ne
    field_simp [ne.ne']
  refine ⟨V 0,fun z=>(identical z) ▸ avg z,identical,?_⟩
  exact a_continuous_real_function_with_the_same_angular_window_integral_at_every_complex_mark_is_periodic_in_the_actual_window_width v con T (V 0) identical
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_continuous_locally_uniform_limit_of_normalized_true_angular_velocities_on_exhausting_ordered_physical_sheets_has_a_single_common_turn_integral_and_is_periodic_even_without_a_radial_growth_bound
