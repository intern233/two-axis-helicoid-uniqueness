import TwoAxisHelicoid.Vendor.Schoenflies.Curve
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Composition

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

/-- A chart of the actual manifold and an open plane parametrization
give a genuine local change of coordinates, with the point and map
identifications proved on its neighborhood. -/
theorem plane_parameter_local_coordinates {M : Type*} [TopologicalSpace M]
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (h : OpenPartialHomeomorph M ℂ) {p : Schoenflies.Plane}
    (source : χ p∈h.source) :
    ∃ e : OpenPartialHomeomorph ℂ Schoenflies.Plane,
      h (χ p)∈e.source ∧ e (h (χ p))=p ∧
      ∀ᶠ z in 𝓝 (h (χ p)), χ (e z)=h.symm z := by
  let o := parameter.toOpenPartialHomeomorph χ
  let e : OpenPartialHomeomorph ℂ Schoenflies.Plane :=
    OpenPartialHomeomorph.trans h.symm o.symm
  have oSource : p∈o.source := mem_univ p
  have oPoint : o p=χ p := rfl
  have oTarget : χ p∈o.target := oPoint ▸ o.map_source oSource
  have center : h (χ p)∈e.source := by
    change h (χ p)∈h.target ∧ h.symm (h (χ p))∈o.target
    exact ⟨h.map_source source,by simpa only [h.left_inv source] using oTarget⟩
  refine ⟨e,center,?_,?_⟩
  · change o.symm (h.symm (h (χ p)))=p
    rw [h.left_inv source]
    exact o.left_inv oSource
  · filter_upwards [e.open_source.mem_nhds center] with z hz
    change χ (o.symm (h.symm z))=h.symm z
    exact o.right_inv hz.2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.plane_parameter_local_coordinates
