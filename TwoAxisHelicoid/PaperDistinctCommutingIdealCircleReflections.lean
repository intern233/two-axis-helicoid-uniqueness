import TwoAxisHelicoid.PaperIdealCircleInvolutionFiniteFixed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric
open scoped Topology
/-- Two distinct commuting nontrivial involutions of a circle cannot
have a common fixed point. If they had one, the product of their
negative degrees would give a degree-one involution fixing that point. -/
theorem commuting_nontrivial_ideal_reflections_have_disjoint_fixed_points {r:ℝ}(rp:0<r)
    (F G:RoundEndIdealCircle r ≃ₜ RoundEndIdealCircle r)
    (fi:Involutive F)(gi:Involutive G)
    (fn:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (gn:(G:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (ne:(F:RoundEndIdealCircle r→RoundEndIdealCircle r)≠G)
    (comm:∀x,F (G x)=G (F x)):
    Disjoint {p:RoundEndIdealCircle r|F p=p} {p:RoundEndIdealCircle r|G p=p}:=by
  apply Set.disjoint_left.mpr
  intro p fp gp
  let e:=roundIdealOrientationCircle rp
  let H(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r):OrientationCircle≃ₜOrientationCircle:=e.symm.trans (B.trans e)
  have mv(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(x:OrientationCircle):H B x=e (B (e.symm x)):=rfl
  have data(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive B)
      (bn:(B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)(fix:B p=p):
      Involutive (H B) ∧ HasOrientationCircleDegree (H B) (-1):=by
    have i:Involutive (H B):=by intro x;rw [mv,mv,e.symm_apply_apply,inv,e.apply_symm_apply]
    refine ⟨i,orientationCircle_nontrivial_fixed_involution_degree (H B) i (a:=e p) ?_ ?_⟩
    · rw [mv,e.symm_apply_apply,fix]
    · intro eq;apply bn;funext x
      have v:=congrFun eq (e x)
      change e (B (e.symm (e x)))=e x at v
      change B x=x
      exact e.injective (by simpa only [e.symm_apply_apply] using v)
  obtain ⟨_,fd⟩:=data F fi fn fp
  obtain ⟨_,gd⟩:=data G gi gn gp
  let K:OrientationCircle≃ₜOrientationCircle:=(H G).trans (H F)
  have kv(x:OrientationCircle):K x=e (F (G (e.symm x))):=by change e (F (e.symm (e (G (e.symm x)))))=_;rw [e.symm_apply_apply]
  have kinv:Involutive K:=by intro x;rw [kv,kv,e.symm_apply_apply,←comm,gi,fi,e.apply_symm_apply]
  have kfix:K (e p)=e p:=by rw [kv,e.symm_apply_apply,gp,fp]
  have kd:HasOrientationCircleDegree K 1:=by
    change HasOrientationCircleDegree ((H F) ∘ (H G)) 1
    simpa only [neg_mul_neg,one_mul] using fd.comp gd
  have kid:=orientationCircle_degree_one_involution_eq_id K kinv kfix kd
  apply ne;funext x
  have eq:=congrFun kid (e (G x))
  change K (e (G x))=e (G x) at eq
  rw [kv,e.symm_apply_apply,gi] at eq
  exact e.injective eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.commuting_nontrivial_ideal_reflections_have_disjoint_fixed_points

