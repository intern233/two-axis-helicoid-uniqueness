module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen

public section

namespace TwoAxisHelicoid
open Set Filter Topology

/-- A locus of analytic zeros on a connected space cannot have a whole
open component once it is absent at infinity. Local isolation then makes
the zeros in its compact core a finite set. -/
theorem finite_of_isolated_or_interior {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    [NoncompactSpace M] (P : Set M)
    (dichotomy : ∀ x : M, P∈𝓝 x ∨ ∀ᶠ y in 𝓝 x, y∈P → y=x)
    (far : ∀ᶠ x in cocompact M, x∉P) : P.Finite := by
  classical
  have complement : IsOpen (interior P)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x outside
    rcases dichotomy x with inside|isolated
    · exact (outside (mem_interior_iff_mem_nhds.mpr inside)).elim
    · filter_upwards [isolated] with y iso
      intro hy
      exact outside (iso (interior_subset hy) ▸ hy)
  have empty : interior P=∅ := by
    apply (isClopen_iff.mp (show IsClopen (interior P) from ⟨isOpen_compl_iff.mp complement,isOpen_interior⟩)).resolve_right
    obtain ⟨x,hx⟩ := far.exists
    exact fun h => hx (interior_subset (h.symm ▸ mem_univ x))
  have neighborhoods (x : M) : ∃ U : Set M, (∀ y∈U, y∈P → y=x) ∧ IsOpen U ∧ x∈U := by
    rcases dichotomy x with inside|isolated
    · have h := mem_interior_iff_mem_nhds.mpr inside
      rw [empty] at h
      exact h.elim
    · exact mem_nhds_iff.mp isolated
  choose U sub op mem using neighborhoods
  obtain ⟨K,hK,avoids⟩ := mem_cocompact.mp far
  have covers : K⊆⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U op covers
  apply s.finite_toSet.subset
  intro y hy
  have inK : y∈K := by_contra fun out => avoids out hy
  obtain ⟨x,memS⟩ := mem_iUnion.mp (hs inK)
  obtain ⟨inS,inU⟩ := mem_iUnion.mp memS
  exact (sub x y inU hy).symm ▸ inS

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.finite_of_isolated_or_interior
