import TwoAxisHelicoid.SublinearSepSheetGradientEstimate
import TwoAxisHelicoid.LogarithmicGraphRegularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem the_logarithmic_gradient_of_an_ordered_minimal_graph_separation_on_a_true_unit_log_disk_is_linearly_controlled_by_the_actual_height_difference_at_its_center {f g:ℂ→ℝ}{a:ℂ}
    (field:∀h∈({f,g}:Set (ℂ→ℝ)),∀z∈ball a 1,ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    (ord:∀z∈ball a 1,f z<g z):
    sublinearSepGradSq (fun z=>g z-f z) a≤(2*sublinearSepSheetGradientConstant*(g a-f a))^2:=by
  let r:=‖Complex.exp a‖/2
  let S:=logarithmicGraphBranch a
  have rp:0<r:=half_pos (norm_pos_iff.mpr (Complex.exp_ne_zero a))
  have dur(h:ℂ→ℝ)(hm:h∈({f,g}:Set (ℂ→ℝ)))(z:ℂ)(hz:z∈ball (0:ℂ) r):
      ContDiffAt ℝ ∞ (h ∘ S) z ∧ MinimalGraphEquation (h ∘ S) z ∧ sublinearSepGradSq (h ∘ S) z≤1/4:=by
    obtain ⟨sm,eq,_⟩:=logarithmic_minimal_graph_cartesian_branch (fun z hz=>(field h hm z hz).1) (fun z hz=>(field h hm z hz).2.1) z hz
    have inz:S z∈ball a 1:=(logarithmicGraphBranch_control hz).1
    have data:=field h hm (S z) inz
    refine ⟨sm,eq,?_⟩
    rw [show sublinearSepGradSq (h ∘ S) z=_ from sublinear_sep_branch_gradSq hz (data.1.differentiableAt (by simp))]
    apply (mul_le_mul_of_nonneg_left data.2.2 (Real.exp_pos _).le).trans_eq
    rw [←mul_div_assoc,←Real.exp_add,Complex.neg_re,show 2* -(S z).re+2*(S z).re=0 by ring,Real.exp_zero]
  have bound:=sublinear_sep_sheet_grad_estimate (f ∘ S) (g ∘ S) r rp (by
    intro z hz
    obtain ⟨a₁,b₁,c₁⟩:=dur f (by simp) z hz
    obtain ⟨a₂,b₂,c₂⟩:=dur g (by simp) z hz
    exact ⟨a₁,a₂,b₁,b₂,c₁,c₂,ord _ (logarithmicGraphBranch_control hz).1⟩)
  have z0:(0:ℂ)∈ball 0 r:=mem_ball_self rp
  have zero:S 0=a:=by simp [S,logarithmicGraphBranch]
  have sm(h:ℂ→ℝ)(hm:h∈({f,g}:Set (ℂ→ℝ))):DifferentiableAt ℝ h a:=(field _ hm a (mem_ball_self zero_lt_one)).1.differentiableAt (by simp)
  have inv:=sublinear_sep_branch_gradSq (f:=fun z=>g z-f z) z0 (by rw [show logarithmicGraphBranch a 0=a from zero];exact (sm g (by simp)).sub (sm f (by simp)))
  change sublinearSepGradSq (fun z=>g (S z)-f (S z)) 0≤(sublinearSepSheetGradientConstant*(g (S 0)-f (S 0))/r)^2 at bound
  change sublinearSepGradSq (fun z=>g (S z)-f (S z)) 0=Real.exp (2*(-(S 0)).re)*sublinearSepGradSq (fun z=>g z-f z) (S 0) at inv
  rw [inv,zero,Complex.neg_re,show 2 * -a.re= -(a.re+a.re) by ring,Real.exp_neg,Real.exp_add] at bound
  change _≤(sublinearSepSheetGradientConstant*(g a-f a)/(‖Complex.exp a‖/2))^2 at bound
  rw [Complex.norm_exp] at bound
  have ep:=Real.exp_pos a.re
  field_simp at bound
  nlinarith only [bound]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_logarithmic_gradient_of_an_ordered_minimal_graph_separation_on_a_true_unit_log_disk_is_linearly_controlled_by_the_actual_height_difference_at_its_center
