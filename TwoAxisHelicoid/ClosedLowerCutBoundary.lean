import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- Cutting a closed set by a continuous lower level creates boundary
only on the old boundary or on the cutting level itself. -/
theorem closed_lower_cut_frontier {M : Type*} [TopologicalSpace M]
    {K : Set M} (closedK : IsClosed K) {f : M → ℝ} (continuousF : Continuous f)
    (a : ℝ) {p : M} (edge : p∈frontier (K∩f ⁻¹' Ici a)) :
    p∈K ∧ a≤f p ∧ (p∈frontier K ∨ f p=a) := by
  have cutClosed : IsClosed (K∩f ⁻¹' Ici a) :=
    closedK.inter (isClosed_Ici.preimage continuousF)
  have inCut : p∈K∩f ⁻¹' Ici a := by
    simpa only [cutClosed.closure_eq] using edge.1
  refine ⟨inCut.1,inCut.2,?_⟩
  by_cases old : p∈frontier K
  · exact Or.inl old
  · right
    have interiorK : p∈interior K := by
      by_contra outside
      exact old ⟨subset_closure inCut.1,outside⟩
    apply le_antisymm _ inCut.2
    by_contra above
    have larger : a<f p := lt_of_not_ge above
    have near : K∩f ⁻¹' Ici a∈𝓝 p := inter_mem
      (mem_interior_iff_mem_nhds.mp interiorK)
      (Filter.mem_of_superset (continuousF.continuousAt (Ioi_mem_nhds larger))
        (fun q hq => (show a < f q from hq).le))
    exact edge.2 (mem_interior_iff_mem_nhds.mpr near)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.closed_lower_cut_frontier
