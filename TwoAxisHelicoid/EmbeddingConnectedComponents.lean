import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Topology

theorem embedding_image_connectedComponentIn
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (j : A → B) (embedded : IsEmbedding j) (C : Set B)
    (covered : C⊆range j) (a : A) (inside : j a∈C) :
    j '' connectedComponentIn (j ⁻¹' C) a=connectedComponentIn C (j a) := by
  have forward : j '' connectedComponentIn (j ⁻¹' C) a⊆connectedComponentIn C (j a) := by
    rintro _ ⟨x,hx,rfl⟩
    have h := embedded.continuous.continuousOn.mapsTo_connectedComponentIn inside hx
    rwa [image_preimage_eq_of_subset covered] at h
  let K := connectedComponentIn C (j a)
  have all : K⊆range j := (connectedComponentIn_subset C _).trans covered
  have connected : IsPreconnected (j ⁻¹' K) := by
    apply embedded.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset all]
    exact isPreconnected_connectedComponentIn
  have preimageInside : j ⁻¹' K⊆connectedComponentIn (j ⁻¹' C) a :=
    connected.subset_connectedComponentIn (mem_connectedComponentIn inside)
      (preimage_mono (connectedComponentIn_subset C _))
  refine forward.antisymm ?_
  intro q hq
  obtain ⟨x,rfl⟩ := all hq
  exact ⟨x,preimageInside hq,rfl⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedding_image_connectedComponentIn
