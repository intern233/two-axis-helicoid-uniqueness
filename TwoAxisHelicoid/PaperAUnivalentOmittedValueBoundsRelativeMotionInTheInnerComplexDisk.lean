import TwoAxisHelicoid.PaperUnivalentScaleDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped Topology
/-- Uniform relative displacement near the center of an injective holomorphic
disk avoiding zero. The constants are independent of its actual center value. -/
theorem a_univalent_zero_free_disk_moves_only_by_its_center_norm_times_the_parameter_distance :
    ∃s C:ℝ,0<s ∧ s<1 ∧ 0<C ∧ ∀f:ℂ→ℂ,AnalyticOnNhd ℂ f (ball 0 1)→
    InjOn f (ball 0 1)→(∀z∈ball (0:ℂ) 1,f z≠0)→∀z∈closedBall (0:ℂ) s,
      ‖f z-f 0‖≤C*‖f 0‖*‖z‖:=by
  obtain ⟨s,C,sp,s1,cp,control⟩:=univalent_inner_disk_at_derivative_scale (r:=1) zero_lt_one
  refine ⟨s,C/(s/2),sp,s1,div_pos cp (half_pos sp),?_⟩
  intro f hol inj nz
  let g:=fun z=>f z-f 0
  have hg:AnalyticOnNhd ℂ g (ball 0 1):=fun z hz=>(hol z hz).sub analyticAt_const
  have gi:InjOn g (ball 0 1):=fun _ hx _ hy eq=>inj hx hy (sub_left_inj.mp eq)
  obtain ⟨sur,bound⟩:=control g hg gi (sub_self _)
  have small:closedBall (0:ℂ) s⊆ball 0 1:=closedBall_subset_ball s1
  have rad:(s/2)*‖deriv g 0‖<‖f 0‖:=by
    by_contra! le
    have inside:-f 0∈closedBall (0:ℂ) ((s/2)*‖deriv g 0‖):=mem_closedBall_zero_iff.mpr (by simpa only [norm_neg] using le)
    obtain ⟨z,hz,eq⟩:=sur inside
    apply nz z (small hz)
    change f z-f 0= -f 0 at eq
    linear_combination eq
  have central:‖deriv g 0‖≤‖f 0‖/(s/2):=(le_div_iff₀ (half_pos sp)).mpr (by simpa only [mul_comm] using rad.le)
  intro z hz
  have b(w:ℂ)(hw:w∈closedBall (0:ℂ) s):‖deriv g w‖≤(C/(s/2))*‖f 0‖:=by
    calc
      _≤C*‖deriv g 0‖:=bound w hw
      _≤C*(‖f 0‖/(s/2)):=mul_le_mul_of_nonneg_left central cp.le
      _=_:=by ring
  have est:=(convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (fun w hw=>(hg w (small hw)).differentiableAt) b (mem_closedBall_self sp.le) hz
  simpa only [g,sub_self,sub_zero] using est
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_univalent_zero_free_disk_moves_only_by_its_center_norm_times_the_parameter_distance
