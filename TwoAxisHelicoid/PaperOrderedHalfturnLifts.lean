import TwoAxisHelicoid.PaperLowLeafNormalPathLifts
import TwoAxisHelicoid.PaperHalfspaceLeafThirdHalfturnDisjoint
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On a lifted path whose projection repeats after a fixed half-turn, the
signed height separation between successive half-turns cannot change sign. -/
theorem disjoint_rotated_leaf_orders_all_halfturn_heights
    {Λ:Set E3} {m:E3} (fixed:halfTurnY_E3 m=m) (disj:Disjoint Λ (halfTurnY_E3 '' Λ))
    (β:C(unitInterval,E3)) (h:C(unitInterval,ℝ)) (lifted:∀ s, β s+h s • m∈Λ)
    {r:ℝ} (rp:0<r)
    (turn:∀ s t:unitInterval,(t:ℝ)=(s:ℝ)+r → β t=halfTurnY_E3 (β s)) :
    (∀ s t:unitInterval,(t:ℝ)=(s:ℝ)+r → h s<h t) ∨
      (∀ s t:unitInterval,(t:ℝ)=(s:ℝ)+r → h t<h s) := by
  let J:=Set.Icc (0:ℝ) (1-r)
  let p:J→unitInterval:=fun u=>⟨u.1,u.2.1,by linarith [u.2.2]⟩
  let q:J→unitInterval:=fun u=>⟨u.1+r,by linarith [u.2.1],by linarith [u.2.2]⟩
  have cp:Continuous p:=continuous_subtype_val.subtype_mk _
  have cq:Continuous q:=(continuous_subtype_val.add continuous_const).subtype_mk _
  have never(u:J):h (p u)≠h (q u):=by
    intro same
    apply Set.disjoint_left.mp disj (lifted (q u))
    refine ⟨_,lifted (p u),?_⟩
    rw [map_add,map_smul,fixed,same,←turn (p u) (q u) rfl]
  have order: (∀ u:J,h (p u)<h (q u)) ∨ (∀ u:J,h (q u)<h (p u)):=by
    let : PreconnectedSpace J:=Subtype.preconnectedSpace isPreconnected_Icc
    by_cases rising:∀ u:J,h (p u)<h (q u)
    · exact Or.inl rising
    · push Not at rising
      obtain ⟨v,hv⟩:=rising
      right
      intro u
      by_contra! he
      obtain ⟨w,hw⟩:=intermediate_value_univ₂ (h.continuous.comp cp) (h.continuous.comp cq) he hv
      exact never w hw
  have convertOrder(s t:unitInterval)(eq:(t:ℝ)=(s:ℝ)+r):
      ∃ u:J,p u=s ∧ q u=t:=by
    refine ⟨⟨s,s.2.1,by linarith [t.2.2]⟩,rfl,Subtype.ext eq.symm⟩
  rcases order with up|down
  · left
    intro s t eq
    obtain ⟨u,rfl,rfl⟩:=convertOrder s t eq
    exact up u
  · right
    intro s t eq
    obtain ⟨u,rfl,rfl⟩:=convertOrder s t eq
    exact down u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_rotated_leaf_orders_all_halfturn_heights
