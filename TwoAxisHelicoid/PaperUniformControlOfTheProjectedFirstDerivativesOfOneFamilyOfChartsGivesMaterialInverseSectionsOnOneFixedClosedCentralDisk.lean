import TwoAxisHelicoid.PaperQuantitativeProjectedDiskCoverage
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology NNReal
/-- Uniform quantitative inverse branches near a moving center. Both the parameter witnesses and all onto differentials belong to one fixed compact subdisk, and the inverse branches pass through the original parameter zero. -/
theorem uniformly_converging_projected_first_jets_with_invertible_central_limit_have_inverse_branches_on_one_fixed_closed_disk
    {ι:Type*}{l:Filter ι} {F:ι→ℂ→ℂ} {E:ℂ≃L[ℝ]ℂ} {R:ℝ} (_rp:0<R)
    (base:Tendsto (fun i=>F i 0) l (𝓝 0))
    (diff:∀i z,z∈ball (0:ℂ) R→DifferentiableAt ℝ (F i) z)
    (jet:∀ε:ℝ,0<ε→∃d:ℝ,0<d ∧ d<R ∧ ∀ᶠ i in l,∀z∈closedBall (0:ℂ) d,‖fderiv ℝ (F i) z-(E:ℂ→L[ℝ]ℂ)‖≤ε):
    ∃ d r:ℝ,0<d ∧ d<R ∧ 0<r ∧ r<1 ∧ ∀ᶠ i in l,
      ∃g:ℂ→ℂ,ContinuousOn g (closedBall 0 r) ∧ F i 0∈ball 0 r ∧ g (F i 0)=0 ∧
        ∀y∈closedBall 0 r,g y∈closedBall (0:ℂ) d ∧ F i (g y)=y ∧ Surjective (fderiv ℝ (F i) (g y)) := by
  let B:=‖(E.symm:ℂ→L[ℝ]ℂ)‖₊
  have bp:0<B:=E.symm.norm_pos
  let c:ℝ≥0:=B⁻¹/2
  have cp:0<c:=by dsimp only [c];positivity
  have cb:c<B⁻¹:=half_lt_self (inv_pos.mpr bp)
  obtain ⟨d,dp,dR,approach⟩:=jet c (by exact_mod_cast cp)
  let ν:ℝ:=((B⁻¹:ℝ≥0):ℝ)-(c:ℝ)
  have vp:0<ν:=sub_pos.mpr (by exact_mod_cast cb)
  let r:=min (1/2) (ν*d/8)
  have rr:0<r:=lt_min (by norm_num) (by positivity)
  have r1:r<1:=(min_le_left _ _).trans_lt (by norm_num)
  refine ⟨d,r,dp,dR,rr,r1,?_⟩
  filter_upwards [approach,base (ball_mem_nhds 0 rr)] with i close fi
  have app:ApproximatesLinearOn (F i) (E:ℂ→L[ℝ]ℂ) (ball 0 d) c:=by
    intro z hz w hw
    exact (convex_ball (0:ℂ) d).norm_image_sub_le_of_norm_fderiv_le' (fun a ha=>diff i a (ball_subset_ball dR.le ha)) (fun a ha=>close a (ball_subset_closedBall ha)) hw hz
  have hc:Subsingleton ℂ ∨ c<‖(E.symm:ℂ→L[ℝ]ℂ)‖₊⁻¹:=Or.inr cb
  let e:=app.toOpenPartialHomeomorph (F i) (ball 0 d) hc isOpen_ball
  have cover : closedBall 0 r⊆e.target:=by
    have cov:=app.closedBall_subset_target hc isOpen_ball (b:=(0:ℂ)) (half_pos dp).le (closedBall_subset_ball (half_lt_self dp))
    intro y hy
    apply cov
    have tr:=dist_triangle y 0 (F i 0)
    rw [dist_zero_right,dist_zero_left] at tr
    have ctr:=mem_ball_zero_iff.mp fi
    have iy:=mem_closedBall_zero_iff.mp hy
    have rd:r≤ν*d/8:=min_le_right _ _
    change dist y (F i 0)≤ν*(d/2)
    nlinarith only [tr,ctr,iy,rd,mul_pos vp dp]
  refine ⟨e.symm,e.continuousOn_symm.mono cover,fi,e.left_inv (mem_ball_self dp),?_⟩
  intro y hy
  have inside:e.symm y∈ball 0 d:=e.map_target (cover hy)
  have ci:=close _ (ball_subset_closedBall inside)
  refine ⟨ball_subset_closedBall inside,e.right_inv (cover hy),LinearMap.injective_iff_surjective.mp ?_⟩
  intro v w eq
  change fderiv ℝ (F i) (e.symm y) v = fderiv ℝ (F i) (e.symm y) w at eq
  have zero : fderiv ℝ (F i) (e.symm y) (v-w)=0 := by rw [map_sub,eq,sub_self]
  have up:‖E (v-w)‖≤(c:ℝ)*‖v-w‖:=by
    have h:=((fderiv ℝ (F i) (e.symm y))-(E:ℂ→L[ℝ]ℂ)).le_opNorm (v-w)
    rw [sub_apply,zero,zero_sub,norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right ci (norm_nonneg _))
  have down:=((E.symm:ℂ→L[ℝ]ℂ).le_opNorm (E (v-w)))
  change ‖E.symm (E (v-w))‖≤(B:ℝ)*‖E (v-w)‖ at down
  rw [E.symm_apply_apply] at down
  by_contra ne
  have positive:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have bb:0<(B:ℝ):=by exact_mod_cast bp
  have small:(B:ℝ)*(c:ℝ)<1:=by
    have hh:(c:ℝ)<(B:ℝ)⁻¹:=by exact_mod_cast cb
    rw [inv_eq_one_div] at hh
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ bb).mp hh)
  nlinarith only [down,mul_le_mul_of_nonneg_left up bb.le,mul_lt_mul_of_pos_right small positive]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_converging_projected_first_jets_with_invertible_central_limit_have_inverse_branches_on_one_fixed_closed_disk
