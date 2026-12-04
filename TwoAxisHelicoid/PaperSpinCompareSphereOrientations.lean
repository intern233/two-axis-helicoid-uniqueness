import TwoAxisHelicoid.PaperSpinLocalizePositiveDiskAction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_relative_sphere_map_positive (F G:SpinSphereDiffeomorphism) (x y:SpinRiemannSphere)
    (sign:0<LinearMap.det (mfderiv Rp Rp F x).toLinearMap*LinearMap.det (mfderiv Rp Rp G y).toLinearMap) (p:SpinRiemannSphere):
    0<LinearMap.det (mfderiv Rp Rp (F.trans G.symm) p).toLinearMap:=by
  let D (K:SpinSphereDiffeomorphism) (u:SpinRiemannSphere):ℝ:=LinearMap.det (mfderiv Rp Rp K u).toLinearMap
  change 0<D F x*D G y at sign
  have pos:0<D F p*D G (G.symm (F p)):=by
    rcases spinMark_orientation_constant F with fp|fn <;> rcases spinMark_orientation_constant G with gp|gn
    · exact mul_pos (fp p) (gp _)
    · exact False.elim ((mul_neg_of_pos_of_neg (fp x) (gn y)).not_gt sign)
    · exact False.elim ((mul_neg_of_neg_of_pos (fn x) (gp y)).not_gt sign)
    · exact mul_pos_of_neg_of_neg (fn p) (gn _)
  have inv:D G (G.symm (F p))*D G.symm (F p)=1:=by
    have chain:=spinPlaneDet_comp (f:=G.symm) (g:=G) (F p) (G.contMDiff.mdifferentiable (by simp) _) (G.symm.contMDiff.mdifferentiable (by simp) _)
    rw [show ((G:SpinRiemannSphere→SpinRiemannSphere) ∘ G.symm)=id from funext G.apply_symm_apply,mfderiv_id] at chain
    change LinearMap.det (LinearMap.id (R:=ℝ) (M:=ℂ))=_ at chain
    rw [LinearMap.det_id] at chain
    exact chain.symm
  change 0<LinearMap.det (mfderiv Rp Rp ((G.symm:SpinRiemannSphere→SpinRiemannSphere) ∘ F) p).toLinearMap
  rw [spinPlaneDet_comp p (G.symm.contMDiff.mdifferentiable (by simp) _) (F.contMDiff.mdifferentiable (by simp) _)]
  change 0<D G.symm (F p)*D F p
  have ip:0<D G (G.symm (F p))*D G.symm (F p):=by rw [inv];exact zero_lt_one
  rcases mul_pos_iff.mp pos with a|a <;> rcases mul_pos_iff.mp ip with b|b
  · exact mul_pos b.2 a.1
  · exact False.elim (a.2.not_gt b.1)
  · exact False.elim (b.1.not_gt a.2)
  · exact mul_pos_of_neg_of_neg b.2 a.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_relative_sphere_map_positive
