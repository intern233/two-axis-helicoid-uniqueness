import TwoAxisHelicoid.RegularBoundaryConnectedTails
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology
theorem preconnected_of_local_sides_and_preconnected_closure
    {M:Type*} [TopologicalSpace M] {U:Set M} (connected:IsPreconnected (closure U))
    (sides:∀x∈closure U,∃O:Set M,IsOpen O ∧ x∈O ∧ IsPreconnected (O∩U)):
    IsPreconnected U:=by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro A B oa ob cover sep
  let D:=closure (U∩A)
  let E:=closure (U∩B)
  have cov:closure U⊆D∪E:=closure_minimal (fun x hx=>(cover hx).elim (fun ha=>Or.inl (subset_closure ⟨hx,ha⟩)) (fun hb=>Or.inr (subset_closure ⟨hx,hb⟩))) (isClosed_closure.union isClosed_closure)
  have disj(x:M)(hx:x∈closure U)(a:x∈D)(b:x∈E):False:=by
    obtain ⟨O,op,inside,con⟩:=sides x hx
    obtain ⟨y,yo,yu,ya⟩:=mem_closure_iff.mp a O op inside
    obtain ⟨z,zo,zu,zb⟩:=mem_closure_iff.mp b O op inside
    obtain ⟨w,wu,wa,wb⟩:=con A B oa ob (fun t ht=>cover ht.2) ⟨y,⟨yo,yu⟩,ya⟩ ⟨z,⟨zo,zu⟩,zb⟩
    exact (eq_empty_iff_forall_notMem.mp sep w) ⟨wu.2,wa,wb⟩
  have apart:closure U∩(D∩E)=∅:=eq_empty_iff_forall_notMem.mpr (fun x h=>disj x h.1 h.2.1 h.2.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp connected D E isClosed_closure isClosed_closure cov apart with left|right
  · left
    intro x hx
    exact (cover hx).elim id (fun b=>(disj x (subset_closure hx) (left (subset_closure hx)) (subset_closure ⟨hx,b⟩)).elim)
  · right
    intro x hx
    exact (cover hx).elim (fun a=>(disj x (subset_closure hx) (subset_closure ⟨hx,a⟩) (right (subset_closure hx))).elim) id
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.preconnected_of_local_sides_and_preconnected_closure

