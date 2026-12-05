import TwoAxisHelicoid.PaperInterchangedIdealEndsStraddleFixedIdealEnds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology

/-- Near one of two fixed angles of a nontrivial circle involution,
chordal distance to that angle is bounded by the point's displacement.
This uses only local smoothness of the explicit projective parameter,
not differentiability of the boundary involution. -/
theorem fixed_ideal_angle_distance_controlled_by_involution_displacement
    {r:ℝ}(rp:0<r)(F:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive F)
    (non:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (p q:RoundEndIdealCircle r)(pq:p≠q)(fp:F p=p)(fq:F q=q):
    ∃K≥0,∀ᶠ (v:RoundEndIdealCircle r) in 𝓝 p,dist (v:ℂ) p≤K*dist (v:ℂ) (F v:ℂ):=by
  let g:=roundBoundaryReal p q
  let Z:=roundBoundaryRealInverse p q
  have diff:(p:ℂ)≠(q:ℂ):=fun e=>pq (Subtype.ext e)
  have qn:(q:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq q.property.symm)
  obtain ⟨_,_,inverse⟩:=round_boundary_real_coordinate_inverse qn diff (p.property.trans q.property.symm)
  have pg:g p=0:=by simp [g,roundBoundaryReal,roundBoundaryLeft]
  have iz:Z 0=(p:ℂ):=pg ▸ (inverse p (p.property.trans q.property.symm) diff).1
  have denom:roundBoundaryRight p q p≠0:=mul_ne_zero (sub_ne_zero.mpr diff.symm) (sub_ne_zero.mpr diff)
  have cg:ContDiffAt ℝ 1 g (p:ℂ):=by
    have A:AnalyticAt ℂ (fun z:ℂ=>roundBoundaryLeft p q z/roundBoundaryRight p q z) (p:ℂ):=by
      apply AnalyticAt.div
      · exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
      · exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
      · exact denom
    exact Complex.imCLM.contDiff.contDiffAt.comp (p:ℂ) (A.contDiffAt.restrict_scalars ℝ)
  have cz:ContDiffAt ℝ 1 Z 0:=by
    let T:=fun z:ℂ=>((q:ℂ)*p-(I*z)*(q-p)*q)/(q-(I*z)*(q-p))
    have sm:AnalyticAt ℂ T 0:=by
      dsimp only [T]
      apply AnalyticAt.div <;> first | fun_prop | simpa only [mul_zero,zero_mul,sub_zero] using qn
    change ContDiffAt ℝ 1 (T ∘ (fun t:ℝ=>(t:ℂ))) 0
    exact (sm.contDiffAt.restrict_scalars ℝ).comp (f:=fun t:ℝ=>(t:ℂ)) (0:ℝ) Complex.ofRealCLM.contDiff.contDiffAt
  obtain ⟨L,U,uh,lip⟩:=cg.exists_lipschitzOnWith
  obtain ⟨J,V,vh,invLip⟩:=cz.exists_lipschitzOnWith
  let bad:={v:RoundEndIdealCircle r|F v=v}\{p}
  have closed:IsClosed bad:=((round_reflection_with_nontrivial_action_finite_fixed rp F inv non).sdiff (t:={p})).isClosed
  have clean:badᶜ∈𝓝 p:=closed.isOpen_compl.mem_nhds (by simp [bad])
  have ff:Tendsto (fun v:RoundEndIdealCircle r=>(F v:ℂ)) (𝓝 p) (𝓝 (p:ℂ)):=by
    change Tendsto ((Subtype.val:RoundEndIdealCircle r→ℂ) ∘ F) (𝓝 p) (𝓝 (p:ℂ))
    have f0:=(continuous_subtype_val.comp F.continuous).tendsto p
    rwa [Function.comp_apply,fp] at f0
  have gg:Tendsto (fun v:RoundEndIdealCircle r=>g v) (𝓝 p) (𝓝 (0:ℝ)):=by
    change Tendsto (g ∘ (Subtype.val:RoundEndIdealCircle r→ℂ)) (𝓝 p) (𝓝 (0:ℝ))
    rw [←pg]
    exact cg.continuousAt.tendsto.comp (continuous_subtype_val.tendsto p)
  refine ⟨(J:ℝ)*(L:ℝ),by positivity,?_⟩
  filter_upwards [clean,(isClosed_singleton (X:=RoundEndIdealCircle r) (x:=q)).isOpen_compl.mem_nhds (show p∈({q}:Set (RoundEndIdealCircle r))ᶜ from pq),
    (continuous_subtype_val.tendsto p) uh,ff uh,gg vh] with v nb vq vu fvu gv
  by_cases eq:v=p
  · subst v;simp only [fp,dist_self,mul_zero,le_refl]
  have dis:v≠F v:=fun e=>nb ⟨e.symm,eq⟩
  have sides:=(interchanged_ideal_endpoints_have_opposite_real_parameters rp F inv p q v (F v) pq fp fq dis rfl)
  change (0<g v ∧ g (F v)<0) ∨ (0<g (F v) ∧ g v<0) at sides
  have gg':dist (g v) 0≤dist (g v) (g (F v)):=by
    rw [Real.dist_eq,Real.dist_eq,sub_zero]
    rcases sides with h|h
    · rw [abs_of_pos h.1,abs_of_pos (sub_pos.mpr (h.2.trans h.1))];linarith [h.2]
    · rw [abs_of_neg h.2,abs_of_neg (sub_neg.mpr (h.2.trans h.1))];linarith [h.1]
  have first:=invLip.dist_le_mul _ gv _ (mem_of_mem_nhds vh)
  have iv:= (inverse v (v.property.trans q.property.symm) (fun e=>vq (Subtype.ext e))).1
  change Z (g v)=(v:ℂ) at iv
  rw [iv,iz] at first
  calc dist (v:ℂ) p ≤ (J:ℝ)*dist (g v) 0:=first
       _ ≤ (J:ℝ)*dist (g v) (g (F v)):=mul_le_mul_of_nonneg_left gg' J.coe_nonneg
       _ ≤ (J:ℝ)*((L:ℝ)*dist (v:ℂ) (F v:ℂ)):=mul_le_mul_of_nonneg_left (lip.dist_le_mul _ vu _ fvu) J.coe_nonneg
       _ = _:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.fixed_ideal_angle_distance_controlled_by_involution_displacement
