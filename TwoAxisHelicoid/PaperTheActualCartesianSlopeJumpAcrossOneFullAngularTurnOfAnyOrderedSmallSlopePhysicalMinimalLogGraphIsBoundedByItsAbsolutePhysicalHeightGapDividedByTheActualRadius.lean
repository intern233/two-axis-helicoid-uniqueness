import TwoAxisHelicoid.PaperTheTrueOneTurnGapOfAnyOrderedShallowLogarithmicMinimalGraphOnAFixedFrameRectangleObeysAFourthRootRadialBoundFromItsPhysicalGapOnTheInnerCircle
import TwoAxisHelicoid.PaperTheTrueCartesianSlopeDifferenceOfTwoSmallSlopePhysicalGraphsOnAUnitLogDiskIsBoundedLinearlyByTheirPositivePhysicalSeparationDividedByTheActualHorizontalRadius
import TwoAxisHelicoid.CM1Thm03Prep

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem the_cartesian_slope_jump_across_one_full_turn_of_an_actually_ordered_shallow_minimal_logarithmic_graph_is_controlled_by_the_absolute_true_gap_divided_by_its_exponential_radius
    (h:ℂ→ℝ)(k:ℝ)(period:Complex.exp ((k:ℂ)*I)=1)(z:ℂ):
    let b:=k • I
    let X:=materialCartesianSlopeOfLogHeight h 1
    (∀w∈ball z 1,∀q∈({w,w+b}:Set ℂ),ContDiffAt ℝ ∞ h q ∧
      coordinateMeanCurvature (logarithmicGraph h) q=0 ∧ sublinearSepGradSq h q≤Real.exp (2*q.re)/4) →
    ((∀w∈ball z 1,h w<h (w+b)) ∨ (∀w∈ball z 1,h (w+b)<h w)) →
      ‖X (z+b)-X z‖≤2*sublinearSepSheetGradientConstant*|h (z+b)-h z|/Real.exp z.re:=by
  intro b X fields order
  let f:=fun w=>h (w+b)
  have realZero:b.re=0:=by simp [b]
  have atShift(w:ℂ)(ww:w∈ball z 1):ContDiffAt ℝ ∞ f w ∧ coordinateMeanCurvature (logarithmicGraph f) w=0 ∧ sublinearSepGradSq f w≤Real.exp (2*w.re)/4:=by
    obtain ⟨sm,minimal,slope⟩:=fields w ww (w+b) (by simp)
    refine ⟨sm.comp w (contDiffAt_id.add contDiffAt_const),?_,?_⟩
    · have trans:=cm1_logarithmicGraph_minimal_shift_flip (u:=h) (θ:=k) (flip:=false) (w:=w) (by simpa only [b,Complex.real_smul] using minimal)
      simpa [cm1SignVal,b,Complex.real_smul,f] using trans
    · simpa only [f,sublinearSepGradSq,fderiv_comp_add_right,add_re,realZero,add_zero] using slope
  have shifted:materialCartesianSlopeOfLogHeight f 1 z=X (z+b):=the_genuine_material_cartesian_slope_of_an_integral_turn_translate_is_the_slope_at_the_translated_point (h:=h) zero_lt_one period z ((fields z (mem_ball_self zero_lt_one) (z+b) (by simp)).1.differentiableAt (by simp))
  have onDisk(w:ℂ)(ww:w∈ball z 1):ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ sublinearSepGradSq h w≤Real.exp (2*w.re)/4:=fields w ww w (by simp)
  have hf:∀g∈({h,f}:Set (ℂ→ℝ)),∀w∈ball z 1,ContDiffAt ℝ ∞ g w ∧ coordinateMeanCurvature (logarithmicGraph g) w=0 ∧ sublinearSepGradSq g w≤Real.exp (2*w.re)/4:=by
    intro g gg;rcases Set.mem_insert_iff.mp gg with e|e
    · subst g;exact onDisk
    · rw [Set.mem_singleton_iff.mp e];exact atShift
  rcases order with up|down
  · have good:=the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius h f zero_lt_one z (by simpa only [div_one] using hf) (by simpa only [div_one,f] using up)
    rw [abs_of_pos (sub_pos.mpr (up z (mem_ball_self zero_lt_one))),←shifted]
    simpa only [X,f,div_one] using good
  · have reverse:∀g∈({f,h}:Set (ℂ→ℝ)),∀w∈ball z 1,ContDiffAt ℝ ∞ g w ∧ coordinateMeanCurvature (logarithmicGraph g) w=0 ∧ sublinearSepGradSq g w≤Real.exp (2*w.re)/4:=by
      rw [Set.pair_comm];exact hf
    have good:=the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius f h zero_lt_one z (by simpa only [div_one] using reverse) (by simpa only [div_one,f] using down)
    rw [abs_of_neg (sub_neg.mpr (down z (mem_ball_self zero_lt_one))),neg_sub,←shifted,norm_sub_rev]
    simpa only [X,f,div_one] using good

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_cartesian_slope_jump_across_one_full_turn_of_an_actually_ordered_shallow_minimal_logarithmic_graph_is_controlled_by_the_absolute_true_gap_divided_by_its_exponential_radius
