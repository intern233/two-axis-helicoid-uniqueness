import TwoAxisHelicoid.PaperChangingOnlyTheVerticalSignOfATruePhysicalLogarithmicGraphPreservesZeroMeanCurvatureItsCartesianSlopeAndAllRelevantAbsoluteFirstAndSecondHeightJets
import TwoAxisHelicoid.PaperEveryTrueAngularRotationAndVerticalTranslationOfOneShallowLogarithmicMinimalGraphPreservesItsPhysicalSlopeBoundAndExactNonlinearFluxEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_two_actual_spiral_handednesses_both_yield_a_genuine_ordered_minimal_pair_with_gap_exactly_the_absolute_physical_turn_jump_and_the_same_absolute_angular_velocity
    (s:Bool)(h:ℂ→ℝ)(U:Set ℂ)(op:IsOpen U)(t:ℝ)
    (jet:∀z∈U,∀w∈({z,z+t • I}:Set ℂ),ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ sublinearSepGradSq h w≤Real.exp (2*w.re)/4)
    (order:∀z∈U,if s then h z<h (z+t • I) else h (z+t • I)<h z):
    let g:=verticallyOrientedPhysicalLogHeight s h
    CMLogSeparationPair g (fun w=>g (w+t • I)) U ∧
      (∀z∈U,g (z+t • I)-g z=|h (z+t • I)-h z|) ∧
      ∀z,|fderiv ℝ g z I|=|fderiv ℝ h z I|:=by
  intro g
  have atP(z:ℂ)(hz:z∈U)(w:ℂ)(hw:w∈({z,z+t • I}:Set ℂ)):
      ContDiffAt ℝ 2 g w ∧ SublinearSepLogMinimal g w ∧ sublinearSepGradSq g w≤Real.exp (2*w.re)/4:=by
    obtain ⟨smooth,zero,small⟩:=jet z hz w hw
    obtain ⟨sg,mg,pg,_⟩:=both_genuine_vertical_orientations_of_a_physical_minimal_logarithmic_sheet_have_the_same_zero_mean_curvature_small_slope_and_absolute_first_and_second_logarithmic_jets s h w smooth zero
    have s2:ContDiffAt ℝ 2 g w:=sg.of_le (by simp)
    exact ⟨s2,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point s2 mg,pg ▸ small⟩
  have lo(z:ℂ)(hz:z∈U):=atP z hz z (by simp)
  have hi(z:ℂ)(hz:z∈U):=all_angular_offsets_and_vertical_translations_preserve_the_exact_logarithmic_minimal_graph_jets_and_true_cartesian_gradient_bound g t 0 z (atP z hz (z+t • I) (by simp))
  have high(z:ℂ)(hz:z∈U):ContDiffAt ℝ 2 (fun w=>g (w+t • I)) z ∧ SublinearSepLogMinimal (fun w=>g (w+t • I)) z ∧ sublinearSepGradSq (fun w=>g (w+t • I)) z≤Real.exp (2*z.re)/4:=by simpa only [add_zero] using hi z hz
  have ord(z:ℂ)(hz:z∈U):g z<g (z+t • I) ∧ g (z+t • I)-g z=|h (z+t • I)-h z|:=by
    have hh:=order z hz
    cases s
    · change -h z < -h (z+t • I) ∧ -h (z+t • I)- -h z=_
      change h (z+t • I)<h z at hh
      rw [abs_of_neg (sub_neg.mpr hh)]
      exact ⟨neg_lt_neg hh,by ring⟩
    · change h z<h (z+t • I) ∧ h (z+t • I)-h z=_
      change h z<h (z+t • I) at hh
      exact ⟨hh,(abs_of_pos (sub_pos.mpr hh)).symm⟩
  refine ⟨⟨op,fun z hz=>(lo z hz).1,fun z hz=>(high z hz).1,fun z hz=>(lo z hz).2.1,fun z hz=>(high z hz).2.1,fun z hz=>(lo z hz).2.2,fun z hz=>(high z hz).2.2,fun z hz=>(ord z hz).1⟩,fun z hz=>(ord z hz).2,?_⟩
  intro z
  cases s
  · change |fderiv ℝ (fun q=> -h q) z I|=_
    rw [fderiv_fun_neg]
    exact abs_neg _
  · rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_actual_spiral_handednesses_both_yield_a_genuine_ordered_minimal_pair_with_gap_exactly_the_absolute_physical_turn_jump_and_the_same_absolute_angular_velocity
