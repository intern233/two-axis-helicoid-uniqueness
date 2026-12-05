import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology

/-- On a compact subannulus, the signed logarithmic period on its outer
circle minus the period on its inner circle counts all simple zeroes
with their positive complex orientation. -/
theorem signed_logarithmic_circle_integral_difference_counts_simple_annular_fibers
    {U:Set ℂ}(op:IsOpen U){a b:ℝ}(ap:0<a)(ab:a<b)
    (sub:∀z:ℂ,a≤‖z‖→‖z‖≤b→z∈U)
    (Z:Finset ℂ)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F U)
    (zeros:∀z:ℂ,a≤‖z‖→‖z‖≤b→(F z=0 ↔ z∈Z))
    (simple:∀z∈Z,a<‖z‖ ∧ ‖z‖<b ∧ deriv F z≠0):
    circleIntegral (logDeriv F) 0 b-circleIntegral (logDeriv F) 0 a=(Z.card:ℂ)*(2*Real.pi*I):=by
  classical
  induction Z using Finset.induction_on generalizing F with
  | empty =>
    have clean(z:ℂ)(lo:a≤‖z‖)(hi:‖z‖≤b):AnalyticAt ℂ (logDeriv F) z:=by
      exact (an z (sub z lo hi)).deriv.div (an z (sub z lo hi)) (fun eq=>Finset.notMem_empty _ ((zeros z lo hi).mp eq))
    have eq:=Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (f:=logDeriv F) (c:=0) ap ab.le
      Set.countable_empty (by
        intro z hz
        exact (clean z (le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hz.2))
          (by simpa only [mem_closedBall,dist_zero_right] using hz.1)).continuousAt.continuousWithinAt)
      (fun z hz=>(clean z ((lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hz.1.2)):a<‖z‖).le
        (by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hz.1.1).le)).differentiableAt)
    simp [eq]
  | insert p S ps ih =>
    obtain ⟨pa,pb,pd⟩:=simple p (Finset.mem_insert_self _ _)
    have fp:F p=0:=(zeros p pa.le pb.le).mpr (Finset.mem_insert_self _ _)
    let G:=dslope F p
    have ga:AnalyticOnNhd ℂ G U:=((Complex.differentiableOn_dslope (op.mem_nhds (sub p pa.le pb.le))).mpr an.differentiableOn).analyticOnNhd op
    have fact:F=(fun z:ℂ=>z-p)*G:=by
      funext z
      simpa only [Pi.mul_apply,fp,sub_zero,smul_eq_mul,G] using (sub_smul_dslope F p z).symm
    have gp:G p≠0:=by simpa [G] using pd
    have gz(z:ℂ)(lo:a≤‖z‖)(hi:‖z‖≤b):G z=0 ↔ z∈S:=by
      by_cases zp:z=p
      · subst z;exact iff_of_false gp ps
      · have eq:=zeros z lo hi
        rw [fact,Pi.mul_apply,mul_eq_zero,Finset.mem_insert] at eq
        simpa only [sub_eq_zero,zp,false_or] using eq
    have gs(z:ℂ)(sz:z∈S):a<‖z‖ ∧ ‖z‖<b ∧ deriv G z≠0:=by
      obtain ⟨lo,hi,df⟩:=simple z (Finset.mem_insert_of_mem sz)
      refine ⟨lo,hi,?_⟩
      have dG:=(ga z (sub z lo.le hi.le)).differentiableAt.hasDerivAt
      have dF:=((hasDerivAt_id z).sub_const p).mul dG
      intro zero
      apply df
      rw [fact]
      exact dF.deriv.trans (by rw [(gz z lo.le hi.le).mpr sz,zero];ring)
    have step:=ih G ga gz gs
    let k:=fun z:ℂ=>(z-p)⁻¹
    have split (ρ:ℝ)(ρp:0<ρ)(side:ρ=a ∨ ρ=b):
        circleIntegral (logDeriv F) 0 ρ=circleIntegral k 0 ρ+circleIntegral (logDeriv G) 0 ρ:=by
      have rim(z:ℂ)(hz:z∈sphere 0 ρ):a≤‖z‖ ∧ ‖z‖≤b ∧ z≠p ∧ G z≠0:=by
        have rad:=mem_sphere_zero_iff_norm.mp hz
        have as:a≤ρ:=by rcases side with rfl|rfl <;> order
        have sb:ρ≤b:=by rcases side with rfl|rfl <;> order
        have off(x:ℂ)(ax:a<‖x‖)(xb:‖x‖<b):‖x‖≠ρ:=by rcases side with rfl|rfl <;> order
        refine ⟨rad ▸ as,rad ▸ sb,fun eq=>off p pa pb (eq ▸ rad),?_⟩
        intro zg
        obtain ⟨za,zb,_⟩:=gs z ((gz z (rad ▸ as) (rad ▸ sb)).mp zg)
        exact off z za zb rad
      calc
        _ = circleIntegral (fun z=>k z+logDeriv G z) 0 ρ:=by
          apply circleIntegral.integral_congr ρp.le
          intro z hz
          obtain ⟨lo,hi,zp,ng⟩:=rim z hz
          rw [fact,logDeriv_mul (f:=fun z:ℂ=>z-p) (g:=G) z (sub_ne_zero.mpr zp) ng (differentiableAt_id.sub_const p)
            (ga z (sub z lo hi)).differentiableAt]
          congr 1
          simp [k,logDeriv_apply]
        _ = _:=circleIntegral.integral_add
          (ContinuousOn.circleIntegrable ρp.le (fun z hz=>((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (rim z hz).2.2.1)).continuousWithinAt))
          (ContinuousOn.circleIntegrable ρp.le (fun z hz=>by
            obtain ⟨lo,hi,_,ng⟩:=rim z hz
            exact ((ga z (sub z lo hi)).deriv.div (ga z (sub z lo hi)) ng).continuousAt.continuousWithinAt))
    have kb:circleIntegral k 0 b=2*Real.pi*I:=circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr pb)
    have ka:circleIntegral k 0 a=0:=by
      apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable ap.le Set.countable_empty
      · intro z hz
        have zp:z≠p:=fun eq=>pa.not_ge (eq ▸ mem_closedBall_zero_iff.mp hz)
        exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr zp)).continuousWithinAt
      · intro z hz
        have zp:z≠p:=fun eq=>pa.not_ge (eq ▸ (mem_ball_zero_iff.mp hz.1).le)
        exact (differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr zp)
    rw [split b (ap.trans ab) (Or.inr rfl),split a ap (Or.inl rfl),kb,ka,Finset.card_insert_of_notMem ps,Nat.cast_add,Nat.cast_one]
    linear_combination step
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.signed_logarithmic_circle_integral_difference_counts_simple_annular_fibers

