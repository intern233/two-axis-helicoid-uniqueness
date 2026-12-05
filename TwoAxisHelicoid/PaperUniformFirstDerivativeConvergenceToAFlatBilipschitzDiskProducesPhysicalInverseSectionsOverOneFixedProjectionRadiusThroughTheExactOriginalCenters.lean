import TwoAxisHelicoid.PaperABilipschitzDiskWhoseImageHasConstantPhysicalHeightCoversAnEntireHorizontalDiskWithRadiusGivenByItsBoundaryChords
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace ContDiff

/-- A lower chord bound on a continuous plane chart provides an inverse
through its center on the entire guarded disk. -/
theorem an_original_planar_chart_with_a_lower_chord_bound_has_a_continuous_inverse_through_its_original_center
    (f:ℂ→ℂ){r c:ℝ}(rp:0<r)(cp:0<c)(cf:ContinuousOn f (closedBall 0 r))
    (lower:∀u∈closedBall (0:ℂ) r,∀v∈closedBall (0:ℂ) r,c*dist u v≤dist (f u) (f v)):
    ∃g:ℂ→ℂ,ContinuousOn g (ball (f 0) (c*r)) ∧ g (f 0)=0 ∧
      ∀z∈ball (f 0) (c*r),g z∈ball 0 r ∧ f (g z)=z := by
  classical
  let D:=closedBall (0:ℂ) r
  let V:=ball (f 0) (c*r)
  let F:=fun z:D=>f z
  let _:CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have ci:Continuous F:=continuousOn_iff_continuous_domRestrict.mp cf
  have inj:InjOn f D:=by
    intro z hz w hw eq
    have h:=lower z hz w hw
    rw [eq,dist_self] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h cp)
  have emb:=ci.isClosedEmbedding (fun z w eq=>Subtype.ext (inj z.property w.property eq))
  have rim(z:ℂ)(hz:z∈sphere (0:ℂ) r):c*r≤dist (f z) (f 0):=by
    simpa only [mem_sphere.mp hz] using lower z (sphere_subset_closedBall hz) 0 (mem_closedBall_self rp.le)
  have cover:=a_continuous_injected_disk_contains_every_point_closer_to_its_center_than_its_entire_rim f rp (mul_pos cp rp) cf
    (inj.mono ball_subset_closedBall) rim
  have sub(z:V):(z:ℂ)∈range F:=by
    obtain ⟨w,hw,hit⟩:=cover z.property
    exact ⟨⟨w,ball_subset_closedBall hw⟩,hit⟩
  let J:=emb.isEmbedding.toHomeomorph
  let j : V → range F:=fun z=>⟨z,sub z⟩
  let G:V→ℂ:=fun z=>(J.symm (j z):D).val
  have right(z:V):f (G z)=z:=congrArg Subtype.val (J.apply_symm_apply (j z))
  have ciG:Continuous G:=continuous_subtype_val.comp (J.symm.continuous.comp (continuous_subtype_val.subtype_mk sub))
  let g:=fun z:ℂ=>if hz:z∈V then G ⟨z,hz⟩ else 0
  have agree(z:V):g z=G z:=dite_eq_left z.property
  have z0:f 0∈V:=mem_ball_self (mul_pos cp rp)
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr (ciG.congr fun z=>(agree z).symm),?_,?_⟩
  · rw [agree ⟨f 0,z0⟩]
    exact inj (J.symm (j ⟨f 0,z0⟩)).property (mem_closedBall_self rp.le) (right ⟨f 0,z0⟩)
  · intro z hz
    rw [agree ⟨z,hz⟩]
    refine ⟨?_,right ⟨z,hz⟩⟩
    obtain ⟨w,hw,hit⟩:=cover hz
    have eq : G ⟨z,hz⟩=w := inj (J.symm (j ⟨z,hz⟩)).property (ball_subset_closedBall hw) ((right ⟨z,hz⟩).trans hit.symm)
    rwa [eq]

/-- The parameter radius and lower chord control set the projected
radius independently of the chart and of the location of its center. -/
theorem a_common_index_c_one_limit_with_a_lower_planar_chord_bound_supplies_uniform_projected_inverse_disks
    {ι:Type*}{l:Filter ι}(F:ι→ℂ→ℂ)(P:ℂ→ℂ){r c:ℝ}(rp:0<r)(cp:0<c)
    (diff:∀i z,z∈closedBall (0:ℂ) r→DifferentiableAt ℝ (F i) z)
    (limDiff:∀z∈closedBall (0:ℂ) r,DifferentiableAt ℝ P z)
    (jets:TendstoUniformlyOn (fun i=>fderiv ℝ (F i)) (fderiv ℝ P) l (closedBall 0 r))
    (lo:∀u∈closedBall (0:ℂ) r,∀v∈closedBall (0:ℂ) r,c*dist u v≤dist (P u) (P v)):
    ∀ᶠ i in l,∃g:ℂ→ℂ,ContinuousOn g (ball (F i 0) ((c/2)*r)) ∧ g (F i 0)=0 ∧
      ∀z∈ball (F i 0) ((c/2)*r),g z∈ball 0 r ∧ F i (g z)=z := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp jets (c/2) (half_pos cp)] with i close
  apply an_original_planar_chart_with_a_lower_chord_bound_has_a_continuous_inverse_through_its_original_center (F i) rp (half_pos cp)
    (fun z hz=>(diff i z hz).continuousAt.continuousWithinAt)
  intro u hu v hv
  let E:=fun z=>P z-F i z
  have de(z:ℂ)(hz:z∈closedBall (0:ℂ) r):DifferentiableAt ℝ E z:=(limDiff z hz).sub (diff i z hz)
  have size(z:ℂ)(hz:z∈closedBall (0:ℂ) r):‖fderiv ℝ E z‖≤c/2:=by
    rw [show fderiv ℝ E z=fderiv ℝ P z-fderiv ℝ (F i) z from ((limDiff z hz).hasFDerivAt.sub (diff i z hz).hasFDerivAt).fderiv]
    simpa only [dist_eq_norm] using (close z hz).le
  have er:‖E u-E v‖≤(c/2)*‖u-v‖:=(convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le de size hv hu
  have tri:=norm_add_le (E u-E v) (F i u-F i v)
  rw [show E u-E v+(F i u-F i v)=P u-P v by dsimp only [E];abel] at tri
  simp only [dist_eq_norm] at lo ⊢
  linarith only [tri,er,lo u hu v hv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_common_index_c_one_limit_with_a_lower_planar_chord_bound_supplies_uniform_projected_inverse_disks
