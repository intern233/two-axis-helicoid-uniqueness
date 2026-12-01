import TwoAxisHelicoid.PlaneOrientationCircleDegree
import Mathlib.Topology.Covering.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- A continuous real lift of an actual embedded circle is locally the
whole inverse image of that circle in its covering sheet. This is a
consequence of the two actual covering maps, not a local flatness input. -/
theorem covering_lifted_circle_locally_exhausts_preimage
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (cover : IsCoveringMap p)
    (u : OrientationCircle → X) (embedded : IsEmbedding u)
    (ξ : ℝ → E) (continuous : Continuous ξ)
    (projection : ∀ t, p (ξ t)=u (t : OrientationCircle)) (r : ℝ) :
    ∃ V : Set E, IsOpen V ∧ ξ r∈V ∧ ∀ z∈V, p z∈range u → z∈range ξ := by
  let C := range u
  let P := p ⁻¹' C
  let lift : ℝ → P := fun t => ⟨ξ t,⟨(t : OrientationCircle),(projection t).symm⟩⟩
  have continuousLift : Continuous lift := continuous.subtype_mk _
  let restricted := C.restrictPreimage p
  let e : OrientationCircle ≃ₜ C := embedded.toHomeomorph
  have equal : restricted ∘ lift=e ∘ ((↑) : ℝ → OrientationCircle) := by
    funext t
    apply Subtype.ext
    exact projection t
  have localComposite : IsLocalHomeomorph (restricted ∘ lift) := by
    rw [equal]
    exact e.isLocalHomeomorph.comp (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
  have localLift : IsLocalHomeomorph lift := localComposite.of_comp
    (cover.restrictPreimage C).isLocalHomeomorph continuousLift
  have openRange : IsOpen (range lift) := by
    simpa only [image_univ] using localLift.isOpenMap univ isOpen_univ
  obtain ⟨V,openV,eqV⟩ := isOpen_induced_iff.mp openRange
  refine ⟨V,openV,?_,?_⟩
  · have member : lift r∈(Subtype.val : P → E) ⁻¹' V :=
      eqV.symm ▸ mem_range_self r
    exact member
  · intro z hz inCircle
    let q : P := ⟨z,inCircle⟩
    have member : q∈range lift := eqV ▸ (show q∈(Subtype.val : P → E) ⁻¹' V from hz)
    obtain ⟨t,equal⟩ := member
    exact ⟨t,congrArg Subtype.val equal⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.covering_lifted_circle_locally_exhausts_preimage
