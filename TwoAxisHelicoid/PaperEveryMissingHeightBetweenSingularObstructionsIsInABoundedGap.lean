import TwoAxisHelicoid.PaperBothRealAxisGapEndpointsAreTrueSingularHeights
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter

/-- A nonsingular height strictly between two closed singular heights
belongs to a genuinely finite complementary component, with both its
endpoints singular. -/
theorem real_height_between_closed_obstructions_has_finite_gap
    {K:Set ℝ}(closed:IsClosed K){x t y:ℝ}(left:x∈K)(right:y∈K)(xt:x<t)(ty:t<y)(missing:t∉K):
    ∃lo hi:ℝ,connectedComponentIn Kᶜ t=Ioo lo hi ∧ lo∈K ∧ hi∈K ∧ x≤lo ∧ hi≤y ∧ t∈Ioo lo hi:=by
  let D:=connectedComponentIn Kᶜ t
  have dt:t∈D:=mem_connectedComponentIn missing
  have pre:IsPreconnected D:=isPreconnected_connectedComponentIn
  have sub:D⊆Kᶜ:=connectedComponentIn_subset _ _
  have bound(a:ℝ)(ad:a∈D):x<a ∧ a<y:=by
    constructor
    · by_contra! bad
      exact sub (pre.Icc_subset ad dt ⟨bad,xt.le⟩) left
    · by_contra! bad
      exact sub (pre.Icc_subset dt ad ⟨ty.le,bad⟩) right
  have lows:x∈lowerBounds D:=fun a ad=>(bound a ad).1.le
  have highs:y∈upperBounds D:=fun a ad=>(bound a ad).2.le
  have nonempty:D.Nonempty:=⟨_,dt⟩
  have op:IsOpen D:=closed.isOpen_compl.connectedComponentIn
  have eq:D=Ioo (sInf D) (sSup D):=by
    ext a
    constructor
    · intro ad
      obtain ⟨r,rp,inc⟩:=Metric.isOpen_iff.mp op a ad
      have l:a-r/2∈D:=inc (by rw [mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (half_pos rp)];exact half_lt_self rp)
      have h:a+r/2∈D:=inc (by rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos rp)];exact half_lt_self rp)
      exact ⟨(csInf_le ⟨x,lows⟩ l).trans_lt (by linarith),(show a<a+r/2 by linarith).trans_le (le_csSup ⟨y,highs⟩ h)⟩
    · intro ad
      obtain ⟨b,bd,ba⟩:=exists_lt_of_csInf_lt nonempty ad.1
      obtain ⟨e,ed,ae⟩:=exists_lt_of_lt_csSup nonempty ad.2
      exact pre.Icc_subset bd ed ⟨ba.le,ae.le⟩
  obtain ⟨tmem,lo,hi⟩:=both_endpoints_of_actual_finite_real_gap_are_excluded (G:=Kᶜ) missing eq
  exact ⟨sInf D,sSup D,eq,not_not.mp lo,not_not.mp hi,le_csInf nonempty lows,csSup_le nonempty highs,tmem⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_height_between_closed_obstructions_has_finite_gap
