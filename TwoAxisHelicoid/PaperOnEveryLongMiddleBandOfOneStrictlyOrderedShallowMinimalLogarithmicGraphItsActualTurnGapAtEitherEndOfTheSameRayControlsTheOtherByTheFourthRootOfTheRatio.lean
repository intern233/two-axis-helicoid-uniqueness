import TwoAxisHelicoid.PaperAFullActualAngularTurnOfASmoothSmallSlopeMinimalLogarithmicHeightWithConsistentOrderSuppliesAGenuineCMSeparationPairWithGapTheAbsoluteMaterialHeightIncrement

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem the_true_one_turn_separation_of_a_single_ordered_shallow_logarithmic_graph_on_a_middle_ray_satisfies_the_fourth_root_harnack_bound_in_both_directions_independently_of_the_radial_length :
    ∃W>0,∀(h:ℂ→ℝ)(L A:ℝ)(b:ℂ),b.re=0→0≤b.im →
    (∀z∈originalPolarLogBox L (A+b.im),ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z ∧
      fderiv ℝ h z 1 ^ 2 + fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4) →
    ((∀z∈originalPolarLogBox L A,h z<h (z+b)) ∨ (∀z∈originalPolarLogBox L A,h (z+b)<h z)) →
    ∀x₀ x θ:ℝ,W<x₀→x₀≤x→x+W<L→W<θ→θ+W<A →
      |h (⟨x,θ⟩+b)-h ⟨x,θ⟩| ≤ minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)*|h (⟨x₀,θ⟩+b)-h ⟨x₀,θ⟩| ∧
      |h (⟨x₀,θ⟩+b)-h ⟨x₀,θ⟩| ≤ minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)*|h (⟨x,θ⟩+b)-h ⟨x,θ⟩|:=by
  obtain ⟨W,wp,compare⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  refine ⟨W,wp,?_⟩
  intro h L A b br bi fields order x₀ x θ inner increasing outer bot top
  obtain ⟨u,v,pair,gap⟩:=adjacent_turns_of_a_single_ordered_shallow_minimal_logarithmic_height_form_a_CM_separation_pair_with_gap_its_absolute_true_one_turn_height_increment h L A b br bi fields order
  let K:Set ℂ:={z|z.re∈Icc x₀ x ∧ z.im=θ}
  have cv:Convex ℝ K:=by
    intro z hz w hw a d ap dp ad
    obtain ⟨⟨zl,zu⟩,zi⟩:=hz
    obtain ⟨⟨wl,wu⟩,wi⟩:=hw
    change (a • z+d • w).re∈Icc x₀ x ∧ (a • z+d • w).im=θ
    simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul,zi,wi]
    exact ⟨⟨by nlinarith only [mul_le_mul_of_nonneg_left zl ap,mul_le_mul_of_nonneg_left wl dp,congrArg (·*x₀) ad],by nlinarith only [mul_le_mul_of_nonneg_left zu ap,mul_le_mul_of_nonneg_left wu dp,congrArg (·*x) ad]⟩,by nlinarith only [congrArg (·*θ) ad]⟩
  have collar(p:ℂ)(pk:p∈K):closedBall p W⊆originalPolarLogBox L A:=by
    intro z zc
    obtain ⟨⟨lo,hi⟩,im⟩:=pk
    have dist:‖z-p‖≤W:=by simpa only [dist_eq_norm] using mem_closedBall.mp zc
    have re:=abs_le.mp ((abs_re_le_norm (z-p)).trans dist)
    have ii:=abs_le.mp ((abs_im_le_norm (z-p)).trans dist)
    simp only [sub_re] at re
    simp only [sub_im,im] at ii
    exact ⟨⟨by linarith only [re.1,lo,inner],by linarith only [re.2,hi,outer]⟩,by linarith only [ii.1,bot],by linarith only [ii.2,top]⟩
  let z:ℂ:=⟨x,θ⟩
  let w:ℂ:=⟨x₀,θ⟩
  have zk:z∈K:=⟨⟨increasing,le_rfl⟩,rfl⟩
  have wk:w∈K:=⟨⟨le_rfl,increasing⟩,rfl⟩
  have length:‖w-z‖=x-x₀:=by
    rw [show w-z=((x₀-x:ℝ):ℂ) by apply Complex.ext <;> simp [w,z],Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr increasing),neg_sub]
  have comp:=compare pair cv collar zk wk
  rw [length,gap z (collar z zk (mem_closedBall_self wp.le)),gap w (collar w wk (mem_closedBall_self wp.le))] at comp
  have back:=compare pair cv collar wk zk
  rw [norm_sub_rev,length,gap z (collar z zk (mem_closedBall_self wp.le)),gap w (collar w wk (mem_closedBall_self wp.le))] at back
  exact ⟨comp,back⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_one_turn_separation_of_a_single_ordered_shallow_logarithmic_graph_on_a_middle_ray_satisfies_the_fourth_root_harnack_bound_in_both_directions_independently_of_the_radial_length
