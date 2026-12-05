import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
/-- The portion of a material cylinder connected to a given low point meets
height zero if all smaller points in its finite projected fiber have return
paths whose two endpoints lie on opposite sides of their starting height. -/
theorem a_low_material_component_with_strict_two_sided_returns_meets_height_zero
    {X Y:Type*}[TopologicalSpace X](P:X→Y)(h:X→ℝ)(ch:Continuous h)
    (C:Set X)(p:X)(pc:p∈C)
    (finite:({q:X|P q=P p ∧ |h q|≤|h p| ∧ q∈C}).Finite)
    (steps:∀q:X,P q=P p→|h q|≤|h p|→q∈C→
      ∃u v:X,u∈connectedComponentIn C q ∧ v∈connectedComponentIn C q ∧
      P u=P p ∧ P v=P p ∧ h u<h q ∧ h q<h v):
    ∃q∈connectedComponentIn C p,h q=0:=by
  classical
  let D:=connectedComponentIn C p
  let F:={q:X|P q=P p ∧ |h q|≤|h p| ∧ q∈D}
  have fd:F.Finite:=finite.subset (fun q hq=>⟨hq.1,hq.2.1,connectedComponentIn_subset _ _ hq.2.2⟩)
  obtain ⟨q,mem,best⟩:=Set.exists_min_image F (fun q=>|h q|) fd ⟨p,rfl,le_rfl,mem_connectedComponentIn pc⟩
  have sg:=steps q mem.1 mem.2.1 (connectedComponentIn_subset _ _ mem.2.2)
  obtain ⟨u,v,uc,vc,pu,pv,lo,hi⟩:=sg
  have comp:connectedComponentIn C q=D:=(connectedComponentIn_eq mem.2.2).symm
  rw [comp] at uc vc
  have pre:IsPreconnected D:=isPreconnected_connectedComponentIn
  rcases lt_trichotomy (h q) 0 with neg|zero|pos
  · by_cases vt:0≤h v
    · exact pre.intermediate_value mem.2.2 vc ch.continuousOn ⟨neg.le,vt⟩
    · have smaller:|h v| < |h q|:=by rw [abs_of_neg (lt_of_not_ge vt),abs_of_neg neg];linarith only [hi]
      exact False.elim ((best v ⟨pv,smaller.le.trans mem.2.1,vc⟩).not_gt smaller)
  · exact ⟨q,mem.2.2,zero⟩
  · by_cases ut:h u≤0
    · exact pre.intermediate_value uc mem.2.2 ch.continuousOn ⟨ut,pos.le⟩
    · have smaller:|h u| < |h q|:=by rw [abs_of_pos (lt_of_not_ge ut),abs_of_pos pos];exact lo
      exact False.elim ((best u ⟨pu,smaller.le.trans mem.2.1,uc⟩).not_gt smaller)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_low_material_component_with_strict_two_sided_returns_meets_height_zero
