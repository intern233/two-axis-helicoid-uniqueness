import TwoAxisHelicoid.PaperTrueAxialDiskHeightsConcentrateAtBothBoundaryPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology
/-- Uniform approximation of any continuous test vanishing at the
circle by the disk's radial defect, up to an arbitrary additive tolerance. -/
theorem continuous_boundary_zero_test_is_bounded_by_radial_defect
    (f:ℂ→ℝ)(cf:ContinuousOn f (closedBall 0 1))(zf:∀z∈sphere (0:ℂ) 1,f z=0)
    {ε:ℝ}(ep:0<ε):
    ∃K:ℝ,0≤K ∧∀z∈closedBall (0:ℂ) 1,|f z|≤ε+K*(1-‖z‖^2):=by
  let D:=closedBall (0:ℂ) 1
  have comp:IsCompact D:=isCompact_closedBall _ _
  obtain ⟨B,bound⟩:=(comp.image_of_continuousOn cf.abs).bddAbove
  let T:=D∩{z:ℂ|ε≤|f z|}
  have compact:IsCompact T:=comp.of_isClosed_subset (comp.isClosed.isClosed_le continuousOn_const cf.abs) inter_subset_left
  by_cases non:T.Nonempty
  · obtain ⟨q,hq,top⟩:=compact.exists_isMaxOn non continuous_norm.continuousOn
    have nle:‖q‖≤1:=by simpa only [D,mem_closedBall,dist_zero_right] using hq.1
    have nq:‖q‖<1:=nle.lt_of_ne (by
      intro eq
      have qs:q∈sphere (0:ℂ) 1:=by simpa only [mem_sphere,dist_zero_right] using eq
      have no:=hq.2
      change ε≤|f q| at no
      rw [zf q qs,abs_zero] at no
      exact ep.not_ge no)
    have gap:0<1-‖q‖^2:=by nlinarith [mul_pos (sub_pos.mpr nq) (show 0<1+‖q‖ by positivity)]
    have Bp:0≤B:=(abs_nonneg _).trans (bound (mem_image_of_mem _ hq.1))
    let K:=B/(1-‖q‖^2)
    have kp:0≤K:=div_nonneg Bp gap.le
    refine ⟨K,kp,?_⟩
    intro z hz
    have zr:‖z‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have defnon:0≤1-‖z‖^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) zr 2)
    by_cases bz:ε≤|f z|
    · have le:‖z‖≤‖q‖:=top (show z∈T from ⟨hz,bz⟩)
      have diff:1-‖q‖^2≤1-‖z‖^2:=sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) le 2) _
      have eq:K*(1-‖q‖^2)=B:=div_mul_cancel₀ _ gap.ne'
      linarith [bound (mem_image_of_mem (fun z=>|f z|) hz),mul_le_mul_of_nonneg_left diff kp]
    · linarith [mul_nonneg kp defnon]
  · refine ⟨0,le_rfl,?_⟩
    intro z hz
    rw [zero_mul,add_zero]
    exact le_of_not_gt (fun bad=>non ⟨z,hz,bad.le⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_boundary_zero_test_is_bounded_by_radial_defect
