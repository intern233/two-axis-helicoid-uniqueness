import TwoAxisHelicoid.PaperTheHorizontalConjugateCoordinateErrorTensorOfAMinimalGraphIsQuadraticInItsSlopeAndItsDifferenceOnTwoActualSlopesIsLinearInTheirSeparationGradient
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology NNReal
/-- Align two actual graphs at the same corrected horizontal projection. The second physical base point is constructed inside the given disk by contraction, has sharp displacement bound, is unique there, and preserves the strict height order whenever the actual displacement budget is small compared with the actual separation. -/
theorem two_physical_graphs_have_a_unique_corrected_projection_match_in_the_closed_local_disk_and_retain_their_positive_height_separation
    (U V:ℂ→ℂ)(f g:ℂ→ℝ)(p:ℂ){d r H:ℝ}(dp:0≤d)(rp:2*d≤r)(hp:0≤H)
    (close:‖U p-V p‖≤d)(lip:∀x∈closedBall p r,∀y∈closedBall p r,‖V x-V y‖≤‖x-y‖/2)
    (hlip:∀x∈closedBall p r,|g x-g p|≤H*‖x-p‖)(sep:2*H*d<f p-g p):
    ∃q∈closedBall p r,q-V q=p-U p ∧ ‖q-p‖≤2*d ∧ 0<f p-g q ∧
      ∀q'∈closedBall p r,q'-V q'=p-U p→q'=q:=by
  let E:=closedBall p (2*d)
  have pE:p∈E:=mem_closedBall_self (by positivity)
  have sub:E⊆closedBall p r:=closedBall_subset_closedBall rp
  let T (x:ℂ):ℂ:=p-U p+V x
  have inv:MapsTo T E E:=by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    have d0:‖x-p‖≤2*d:=by simpa only [E,mem_closedBall,dist_eq_norm] using hx
    have h:=lip x (sub hx) p (sub pE)
    have id:T x-p=(V x-V p)+(V p-U p):=by unfold T;abel
    rw [id]
    apply le_trans (norm_add_le _ _)
    nlinarith [norm_sub_rev (V p) (U p)]
  let _ : CompleteSpace E:=isClosed_closedBall.isComplete.completeSpace_coe
  let F:E→E:=fun x=>⟨T x,inv x.property⟩
  have con:ContractingWith (1/2:ℝ≥0) F:=by
    refine ⟨by norm_num,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (T x) (T y)≤((1/2:ℝ≥0):ℝ)*dist (x:ℂ) (y:ℂ)
    rw [dist_eq_norm,dist_eq_norm]
    have id:T x-T y=V x-V y:=by unfold T;abel
    rw [id]
    have hh:=lip x (sub x.property) y (sub y.property)
    norm_num at *
    linarith
  obtain ⟨q,eq,_,_⟩:=con.exists_fixedPoint ⟨p,pE⟩ (edist_ne_top _ _)
  have real:T q=q:=congrArg Subtype.val eq
  have matched:(q:ℂ)-V q=p-U p:=sub_eq_iff_eq_add.mpr real.symm
  have disp:‖(q:ℂ)-p‖≤2*d:=by simpa only [E,mem_closedBall,dist_eq_norm] using q.property
  refine ⟨q,sub q.property,matched,disp,?_,?_⟩
  · have h:=hlip q (sub q.property)
    nlinarith [le_abs_self (g q-g p),mul_le_mul_of_nonneg_left disp hp]
  · intro k hk same
    have eq:k-(q:ℂ)=V k-V q:=by linear_combination (norm:=abel) same-matched
    have half:=lip k hk q (sub q.property)
    rw [←eq] at half
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_physical_graphs_have_a_unique_corrected_projection_match_in_the_closed_local_disk_and_retain_their_positive_height_separation
