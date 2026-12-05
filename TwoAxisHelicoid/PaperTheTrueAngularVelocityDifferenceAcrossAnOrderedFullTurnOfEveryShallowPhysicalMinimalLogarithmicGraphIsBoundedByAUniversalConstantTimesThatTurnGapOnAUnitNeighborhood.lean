import TwoAxisHelicoid.PaperTheTrueFullGradientOfTheSeparationOfAnyTwoOrderedSmallSlopeLogarithmicMinimalGraphsIsPointwiseBoundedByAUniversalConstantTimesTheirPositiveHeightGap
import TwoAxisHelicoid.PaperForAnyTrueOrderedAngularFullTurnOfAnActualShallowMinimalGraphItsRelativePhysicalSeparationBecomesSpatiallyConstantOnRecenteredExhaustingLogarithmicDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_angular_derivative_jump_across_a_positive_ordered_full_turn_is_bounded_by_a_universal_constant_times_its_own_true_height_gap_using_only_the_local_physical_minimal_graph_equation
    (h:ℂ→ℝ)(x:ℂ):
    let p:=(2*Real.pi) • I
    let S:=fun q=>ContDiffAt ℝ ∞ h q ∧ coordinateMeanCurvature (logarithmicGraph h) q=0 ∧ sublinearSepGradSq h q≤Real.exp (2*q.re)/4
    (∀q∈ball x 1,S q ∧ S (q+p) ∧ h q<h (q+p)) →
    |fderiv ℝ h (x+p) I-fderiv ℝ h x I|≤(2*|sublinearSepSheetGradientConstant|)*(h (x+p)-h x):=by
  intro p S field
  let g(q:ℂ):=h (q+p)
  have pe:Complex.exp p=1:=by simpa only [p,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have shift:logarithmicGraph g=fun q=>logarithmicGraph h (q+p):=by
    funext q
    simp only [logarithmicGraph,g,Complex.exp_add,pe,mul_one]
  have right(q:ℂ)(hq:q∈ball x 1):ContDiffAt ℝ ∞ g q ∧ coordinateMeanCurvature (logarithmicGraph g) q=0 ∧ sublinearSepGradSq g q≤Real.exp (2*q.re)/4:=by
    obtain ⟨sm,curv,sl⟩:=(field q hq).2.1
    refine ⟨sm.comp q (contDiffAt_id.add contDiffAt_const),?_,?_⟩
    · rw [shift]
      simpa only [coordinateMeanCurvature,fderiv_comp_add_right,iteratedFDeriv_comp_add_right] using curv
    · have re:(q+p).re=q.re:=by simp [p]
      simpa only [g,sublinearSepGradSq,fderiv_comp_add_right,re] using sl
  have grad:=the_logarithmic_gradient_of_an_ordered_minimal_graph_separation_on_a_true_unit_log_disk_is_linearly_controlled_by_the_actual_height_difference_at_its_center (f:=h) (g:=g) (a:=x) (by
    intro f mem q hq
    rcases (show f=h ∨ f=g by simpa only [mem_insert_iff,mem_singleton_iff] using mem) with rfl|rfl
    · exact (field q hq).1
    · exact right q hq) (fun q hq=>(field q hq).2.2)
  have base:=field x (mem_ball_self zero_lt_one)
  have dsh:=base.1.1.differentiableAt (by norm_num)
  have dsg:=(right x (mem_ball_self zero_lt_one)).1.differentiableAt (by norm_num)
  rw [sublinearSepGradSq,fderiv_fun_sub dsg dsh] at grad
  simp only [sub_apply,g,fderiv_comp_add_right] at grad
  have gap:0<h (x+p)-h x:=sub_pos.mpr base.2.2
  have sq':(fderiv ℝ h (x+p) I-fderiv ℝ h x I)^2≤((2*|sublinearSepSheetGradientConstant|)*(h (x+p)-h x))^2:=by
    have swap:((2*|sublinearSepSheetGradientConstant|)*(h (x+p)-h x))^2=(2*sublinearSepSheetGradientConstant*(h (x+p)-h x))^2:=by simp only [mul_pow,sq_abs]
    rw [swap]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans grad
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using sq')
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_angular_derivative_jump_across_a_positive_ordered_full_turn_is_bounded_by_a_universal_constant_times_its_own_true_height_gap_using_only_the_local_physical_minimal_graph_equation
