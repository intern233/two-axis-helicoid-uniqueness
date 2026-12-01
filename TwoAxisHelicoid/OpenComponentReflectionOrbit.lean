import TwoAxisHelicoid.EmbeddingConnectedComponents
import Mathlib.Topology.Connected.LocallyConnected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem open_connected_component_relatively_closed {M : Type*} [TopologicalSpace M]
    [LocallyConnectedSpace M] (S : Set M) (openS : IsOpen S) (p : M) :
    closure (connectedComponentIn S p)∩S⊆connectedComponentIn S p := by
  intro q hq
  have oq : IsOpen (connectedComponentIn S q) := openS.connectedComponentIn
  obtain ⟨x,hxq,hxp⟩ := (mem_closure_iff.mp hq.1) _ oq (mem_connectedComponentIn hq.2)
  have eqp := connectedComponentIn_eq hxp
  have eqq := connectedComponentIn_eq hxq
  rw [eqp,← eqq]
  exact mem_connectedComponentIn hq.2

theorem invariant_homeomorph_image_component {M : Type*} [TopologicalSpace M]
    (f : M ≃ₜ M) (S : Set M) (preserves : f '' S=S) (p : M) (hp : p∈S) :
    f '' connectedComponentIn S p=connectedComponentIn S (f p) := by
  have preimage : f ⁻¹' S=S := by
    calc f ⁻¹' S=f ⁻¹' (f '' S) := congrArg (fun A => f ⁻¹' A) preserves.symm
         _=S := preimage_image_eq _ f.injective
  have member : f p∈S := preserves ▸ mem_image_of_mem f hp
  have result := embedding_image_connectedComponentIn f f.isEmbedding S
    (by rw [f.surjective.range_eq]; exact subset_univ _) p member
  rwa [preimage] at result

theorem involutions_two_component_orbit_invariant {M : Type*} [TopologicalSpace M]
    (f g : M ≃ₜ M) (fi : Involutive f) (gi : Involutive g)
    (S : Set M) (fs : f '' S=S) (gs : g '' S=S)
    (p : M) (hp : p∈S) (same : f p=g p) :
    let D := connectedComponentIn S p∪connectedComponentIn S (f p)
    f '' D=D ∧ g '' D=D := by
  intro D
  have fp : f p∈S := fs ▸ mem_image_of_mem f hp
  have gfp : g (f p)=p := by rw [same,gi]
  constructor
  · dsimp only [D]
    rw [image_union,invariant_homeomorph_image_component f S fs p hp,
      invariant_homeomorph_image_component f S fs (f p) fp,fi,union_comm]
  · dsimp only [D]
    rw [image_union,invariant_homeomorph_image_component g S gs p hp,
      invariant_homeomorph_image_component g S gs (f p) fp,gfp,← same,union_comm]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.open_connected_component_relatively_closed
#print axioms TwoAxisHelicoid.invariant_homeomorph_image_component
#print axioms TwoAxisHelicoid.involutions_two_component_orbit_invariant
