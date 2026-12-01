import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.Basic

/-! A local side exchange forces a global side exchange when a pointwise fixed
curve has exactly two connected complementary regions. No classification
of curves or surfaces is assumed by this elementary implication. -/

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Topology Function Filter
open scoped Topology

theorem local_invariant_curve_swaps_global_sides {M : Type*} [TopologicalSpace M]
    (f : M ≃ₜ M) (involutive : Involutive f)
    (C D E : Set M) (fixed : ∀ q∈C, f q=q)
    (openD : IsOpen D) (openE : IsOpen E)
    (connectedD : IsConnected D) (connectedE : IsConnected E)
    (disjoint : Disjoint D E) (complement : Cᶜ=D∪E)
    {p : M} (boundaryD : p∈closure D) (boundaryE : p∈closure E)
    (U A B : Set M) (neighborhood : U∈𝓝 p)
    (connectedA : IsPreconnected A) (partition : U\C=A∪B)
    (swap : f '' A=B) : f '' D=E ∧ f '' E=D := by
  have moveOff {q : M} (off : q∉C) : f q∉C := by
    intro member
    have equal : q=f q := (involutive q).symm.trans (fixed (f q) member)
    exact off (equal.symm ▸ member)
  have subD : D⊆Cᶜ := by rw [complement]; exact subset_union_left
  have subE : E⊆Cᶜ := by rw [complement]; exact subset_union_right
  have imageOff {S : Set M} (off : S⊆Cᶜ) : f '' S⊆D∪E := by
    rintro _ ⟨q,hq,rfl⟩
    exact complement ▸ moveOff (off hq)
  have swapped : f '' D⊆E := by
    rcases (connectedD.image f f.continuous.continuousOn).isPreconnected.subset_or_subset
      openD openE disjoint (imageOff subD) with preserved|exchanged
    · have keepD {q : M} (hq : q∈D) : f q∈D := preserved (mem_image_of_mem f hq)
      have keepE {q : M} (hq : q∈E) : f q∈E := by
        have member : f q∈D∪E := complement ▸ (show f q∈Cᶜ from moveOff (subE hq))
        rcases member with inD|inE
        · have returnD : q∈D := involutive q ▸ keepD inD
          exact (Set.disjoint_left.mp disjoint returnD hq).elim
        · exact inE
      have localOff : A⊆Cᶜ := by
        intro q hq
        have member : q∈U\C := partition ▸ (Or.inl hq : q∈A∪B)
        exact member.2
      have localCover : A⊆D∪E := complement ▸ localOff
      rcases connectedA.subset_or_subset openD openE disjoint localCover with inD|inE
      · have bD : B⊆D := by
          rw [← swap]
          rintro _ ⟨q,hq,rfl⟩
          exact keepD (inD hq)
        obtain ⟨q,inU,inE⟩ := mem_closure_iff_nhds.mp boundaryE U neighborhood
        have member : q∈A∪B := partition ▸ (show q∈U\C from ⟨inU,subE inE⟩)
        exact (Set.disjoint_left.mp disjoint (member.elim (fun h => inD h) (fun h => bD h)) inE).elim
      · have bE : B⊆E := by
          rw [← swap]
          rintro _ ⟨q,hq,rfl⟩
          exact keepE (inE hq)
        obtain ⟨q,inU,inD⟩ := mem_closure_iff_nhds.mp boundaryD U neighborhood
        have member : q∈A∪B := partition ▸ (show q∈U\C from ⟨inU,subD inD⟩)
        exact (Set.disjoint_left.mp disjoint inD (member.elim (fun h => inE h) (fun h => bE h))).elim
    · exact exchanged
  have swappedBack : f '' E⊆D := by
    rcases (connectedE.image f f.continuous.continuousOn).isPreconnected.subset_or_subset
      openD openE disjoint (imageOff subE) with exchanged|preserved
    · exact exchanged
    · obtain ⟨q,hq⟩ := connectedD.nonempty
      have fq : f q∈E := swapped (mem_image_of_mem f hq)
      have returnE : q∈E := involutive q ▸ preserved (mem_image_of_mem f fq)
      exact (Set.disjoint_left.mp disjoint hq returnE).elim
  constructor
  · apply Set.Subset.antisymm swapped
    intro q hq
    exact ⟨f q,swappedBack (mem_image_of_mem f hq),involutive q⟩
  · apply Set.Subset.antisymm swappedBack
    intro q hq
    exact ⟨f q,swapped (mem_image_of_mem f hq),involutive q⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.local_invariant_curve_swaps_global_sides
