import TwoAxisHelicoid.PaperPositivityOfARealOrderedPairOfPhysicalMinimalGraphsControlsTheAbsoluteRelativeDeviationOfItsTrueGapFromItsCentralGapOnEveryNestedLogarithmicSubdisk
import TwoAxisHelicoid.PaperTheTrueFullGradientOfTheSeparationOfAnyTwoOrderedSmallSlopeLogarithmicMinimalGraphsIsPointwiseBoundedByAUniversalConstantTimesTheirPositiveHeightGap
import TwoAxisHelicoid.PaperAtEachTransverseMarkOfAnArbitrarilyRecenteredRawEndAnyActualLeafLiftOfAnAnalyticProjectedGermIsAnalyticMinimalAndDifferentiatesIntoTheTranslatedTangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem on_a_true_log_disk_of_radius_four_to_the_k_the_full_gradient_of_the_strictly_positive_actual_gap_is_bounded_by_a_universal_geometric_factor_to_the_k_times_the_gap_itself
    (f g:ℂ→ℝ)(a:ℂ)(k:ℕ):
    let R:ℝ:=4^k
    let d:=g a-f a
    let θ:=angularVelocityOscillationFactor
    (∀h∈({f,g}:Set (ℂ→ℝ)),∀z∈ball a R,ContDiffAt ℝ ∞ h z ∧
      coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4) →
    (∀z∈ball a R,f z<g z) →
      sublinearSepGradSq (fun z=>g z-f z) a≤(4*sublinearSepSheetGradientConstant*θ^k*d)^2:=by
  intro R d θ fields order
  have FAC:=actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval
  have tp:0<θ^k:=pow_pos FAC.1 _
  have Rp:0<R:=by dsimp [R];positivity
  have dp:0<d:=sub_pos.mpr (order _ (mem_ball_self Rp))
  let b:=(1-2*θ^k)*d
  let F:=fun z=>f z+b
  have rough(h:ℂ→ℝ)(hh:h∈({f,g}:Set (ℂ→ℝ)))(z:ℂ)(hz:z∈ball a R):ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4:=by
    obtain ⟨smooth,_,eq,size⟩:=fields h hh z hz
    exact ⟨smooth.of_le (by simp),eq,size⟩
  have floor:=the_actual_positive_gap_between_two_shallow_true_minimal_sheets_is_bounded_below_by_one_minus_the_universal_oscillation_factor_to_the_nth_power_times_the_central_gap_on_each_nested_logarithmic_subdisk f g a Rp (rough f (by simp)) (rough g (by simp)) (fun z h=>(order z h).le) k
  have rad:R/4^k=1:=div_self Rp.ne'
  rw [rad] at floor
  have low(z:ℂ)(hz:z∈ball a 1):F z<g z:=by
    have gap:=floor z hz
    change (1-θ^k)*d≤g z-f z at gap
    change f z+(1-2*θ^k)*d<g z
    nlinarith only [gap,mul_pos tp dp]
  have sub:ball a 1⊆ball a R:=ball_subset_ball (one_le_pow₀ (by norm_num))
  have graph:logarithmicGraph F=fun z=>logarithmicGraph f z+(![0,0,b]:Fin 3→ℝ):=by
    funext z i
    fin_cases i <;> simp [logarithmicGraph,F,Pi.add_apply]
  have shift(h:ℂ→ℝ)(hm:h∈({F,g}:Set (ℂ→ℝ)))(z:ℂ)(hz:z∈ball a 1):
      ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4:=by
    rcases (show h=F ∨ h=g by simpa using hm) with eq|eq
    · rw [eq]
      obtain ⟨smooth,mean,_,size⟩:=fields f (by simp) z (sub hz)
      refine ⟨smooth.add contDiffAt_const,?_,?_⟩
      · rw [graph,physical_coordinate_mean_curvature_is_invariant_under_every_constant_spatial_translation,mean]
      · simpa only [F,sublinearSepGradSq,fderiv_add_const] using size
    · rw [eq]
      obtain ⟨smooth,mean,_,size⟩:=fields g (by simp) z (sub hz)
      exact ⟨smooth,mean,size⟩
  have est:=the_logarithmic_gradient_of_an_ordered_minimal_graph_separation_on_a_true_unit_log_disk_is_linearly_controlled_by_the_actual_height_difference_at_its_center shift low
  have identity:(fun z=>g z-F z)=(fun z=>(g z-f z)+(-b)):=by funext z;dsimp [F];ring
  rw [identity] at est
  simp only [sublinearSepGradSq,fderiv_add_const] at est ⊢
  have reduced:g a-F a=2*θ^k*d:=by dsimp only [F,b,d];ring
  rw [reduced] at est
  convert est using 1
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_true_log_disk_of_radius_four_to_the_k_the_full_gradient_of_the_strictly_positive_actual_gap_is_bounded_by_a_universal_geometric_factor_to_the_k_times_the_gap_itself
