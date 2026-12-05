import TwoAxisHelicoid.PaperDistinctCommutingIdealCircleReflections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
/-- The product of two distinct commuting reflections of the same round
ideal circle moves every ideal point. -/
theorem product_of_distinct_commuting_ideal_reflections_has_no_fixed_point {r:ℝ}(rp:0<r)
    (F G:RoundEndIdealCircle r ≃ₜ RoundEndIdealCircle r)(fi:Involutive F)(gi:Involutive G)
    (fn:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (gn:(G:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (ne:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠G)
    (comm:∀x,F (G x)=G (F x)){p q:RoundEndIdealCircle r}(fp:F p=p)(gq:G q=q)
    (u:RoundEndIdealCircle r):F (G u)≠u:=by
  let e:=roundIdealOrientationCircle rp
  let H(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r):OrientationCircle≃ₜOrientationCircle:=e.symm.trans (B.trans e)
  have mv(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(x:OrientationCircle):H B x=e (B (e.symm x)):=rfl
  have deg(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive B)
      (bn:(B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id){v:RoundEndIdealCircle r}(fix:B v=v):
      HasOrientationCircleDegree (H B) (-1):=by
    apply orientationCircle_nontrivial_fixed_involution_degree (H B) _ (a:=e v)
    · rw [mv,e.symm_apply_apply,fix]
    · intro eq;apply bn;funext x
      have h:=congrFun eq (e x)
      change e (B (e.symm (e x)))=e x at h
      change B x=x
      exact e.injective (by simpa only [e.symm_apply_apply] using h)
    · intro x;rw [mv,mv,e.symm_apply_apply,inv,e.apply_symm_apply]
  let K:OrientationCircle≃ₜOrientationCircle:=(H G).trans (H F)
  have kv(x:OrientationCircle):K x=e (F (G (e.symm x))):=by
    change e (F (e.symm (e (G (e.symm x)))))=_
    rw [e.symm_apply_apply]
  have ki:Involutive K:=by intro x;rw [kv,kv,e.symm_apply_apply,←comm,gi,fi,e.apply_symm_apply]
  have kd:HasOrientationCircleDegree K 1:=by
    change HasOrientationCircleDegree ((H F) ∘ (H G)) 1
    simpa only [neg_mul_neg,one_mul] using (deg F fi fn fp).comp (deg G gi gn gq)
  intro fixed
  have k0:K (e u)=e u:=by rw [kv,e.symm_apply_apply,fixed]
  have idK:=orientationCircle_degree_one_involution_eq_id K ki k0 kd
  apply ne;funext x
  have h:=congrFun idK (e (G x))
  change K (e (G x))=e (G x) at h
  rw [kv,e.symm_apply_apply,gi] at h
  exact e.injective h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.product_of_distinct_commuting_ideal_reflections_has_no_fixed_point
