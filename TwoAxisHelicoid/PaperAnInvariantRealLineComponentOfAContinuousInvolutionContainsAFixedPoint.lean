import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology

/-- A continuous involution preserving a real-line component necessarily
has a fixed point on that very component. In particular its other
components are exchanged when the ambient fixed point is unique. -/
theorem an_invariant_component_homeomorphic_to_the_real_line_of_a_continuous_involution_contains_a_fixed_point
    {T:Type*}[TopologicalSpace T](g:T→T)(cg:Continuous g)(iv:Involutive g)
    (p:T)(e:ℝ≃ₜconnectedComponent p)(same:g p∈connectedComponent p):
    ∃q∈connectedComponent p,g q=q:=by
  let f:connectedComponent p→connectedComponent p:=fun q=>⟨g q,by
    have mem:=cg.mapsTo_connectedComponent p q.property
    rw [←connectedComponent_eq same] at mem
    exact mem⟩
  have cf:Continuous f:=(cg.comp continuous_subtype_val).subtype_mk _
  let u:=e.symm ∘ f ∘ e
  have cu:Continuous u:=e.symm.continuous.comp (cf.comp e.continuous)
  have uu(x:ℝ):u (u x)=x:=by
    change e.symm (f (e (e.symm (f (e x)))))=x
    rw [e.apply_symm_apply]
    calc
      _ = e.symm (e x) := congrArg e.symm (Subtype.ext (iv _))
      _ = x := e.symm_apply_apply x
  have fixed:∃x:ℝ,u x=x:=by
    rcases le_total 0 (u 0) with pos|neg
    · obtain ⟨x,_,eq⟩:=exists_mem_uIcc_isFixedPt (a:=(0:ℝ)) (b:=u 0) cu.continuousOn pos (by rw [uu];exact pos)
      exact ⟨x,eq⟩
    · obtain ⟨x,_,eq⟩:=exists_mem_uIcc_isFixedPt (a:=u 0) (b:=(0:ℝ)) cu.continuousOn (by rw [uu];exact neg) neg
      exact ⟨x,eq⟩
  obtain ⟨x,eq⟩:=fixed
  have inC:f (e x)=e x:=by
    have b:=congrArg e eq
    change e (e.symm (f (e x)))=e x at b
    rwa [e.apply_symm_apply] at b
  exact ⟨e x,(e x).property,congrArg Subtype.val inC⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_invariant_component_homeomorphic_to_the_real_line_of_a_continuous_involution_contains_a_fixed_point
