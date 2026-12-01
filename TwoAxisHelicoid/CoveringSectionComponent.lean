import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- A continuous section over an actual connected component has exactly
one actual connected component as its image upstairs. This follows from
covering uniqueness and does not postulate a component correspondence. -/
theorem covering_section_image_connected_component
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (cover : IsCoveringMap p) (C : Set B) (b : B)
    (a : connectedComponentIn C b)
    (F : C(connectedComponentIn C b,E)) (sectionF : ∀ q, p (F q)=q.1) :
    range F=connectedComponentIn (p ⁻¹' C) (F a) := by
  let U := connectedComponentIn C b
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have inPreimage (q : U) : F q∈p ⁻¹' C := by
    change p (F q)∈C
    rw [sectionF]
    exact connectedComponentIn_subset _ _ q.2
  have forward : range F⊆connectedComponentIn (p ⁻¹' C) (F a) :=
    (isPreconnected_range F.continuous).subset_connectedComponentIn (mem_range_self a)
      (by rintro _ ⟨q,rfl⟩; exact inPreimage q)
  let K := connectedComponentIn (p ⁻¹' C) (F a)
  have projectionK : p '' K⊆U := by
    have connected : IsPreconnected (p '' K) :=
      isPreconnected_connectedComponentIn.image p cover.continuous.continuousOn
    have present : a.1∈p '' K := ⟨F a,mem_connectedComponentIn (inPreimage a),sectionF a⟩
    have inside : p '' K⊆C := by
      rintro _ ⟨z,hz,rfl⟩
      exact connectedComponentIn_subset (p ⁻¹' C) (F a) hz
    have result := connected.subset_connectedComponentIn present inside
    have same := connectedComponentIn_eq a.2
    rw [← same] at result
    exact result
  let g : K → U := fun z => ⟨p z.1,projectionK (mem_image_of_mem p z.2)⟩
  have cg : Continuous g := (cover.continuous.comp continuous_subtype_val).subtype_mk _
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let a' : K := ⟨F a,mem_connectedComponentIn (inPreimage a)⟩
  have ga : g a'=a := Subtype.ext (sectionF a)
  have equal : F ∘ g=(Subtype.val : K → E) := cover.eq_of_comp_eq
    (F.continuous.comp cg) continuous_subtype_val (by
      funext z
      exact sectionF (g z)) a' (by change F (g a')=F a; rw [ga])
  refine forward.antisymm ?_
  intro z hz
  exact ⟨g ⟨z,hz⟩,congrFun equal ⟨z,hz⟩⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.covering_section_image_connected_component
