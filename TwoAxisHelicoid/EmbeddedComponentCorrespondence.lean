import TwoAxisHelicoid.ConnectedPatchConfinement
import Mathlib.Topology.Maps.Basic

namespace TwoAxisHelicoid
open Set Topology

/-- An embedding identifies the entire component whenever that
component stays in its image. The range containment is explicit and
prevents a component from reconnecting outside the coordinate patch. -/
theorem embedded_component_image {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] {χ : E → M}
    (embedding : IsEmbedding χ) {U : Set M} {p : E} (inside : χ p∈U)
    (confined : connectedComponentIn U (χ p)⊆range χ) :
    χ '' connectedComponentIn (χ ⁻¹' U) p=connectedComponentIn U (χ p) := by
  let C := connectedComponentIn U (χ p)
  have imagePreimage : χ '' (χ ⁻¹' C)=C := image_preimage_eq_of_subset confined
  have connected : IsPreconnected (χ ⁻¹' C) :=
    embedding.isInducing.isPreconnected_image.mp (by
      rw [imagePreimage]
      exact isPreconnected_connectedComponentIn)
  have subset : χ ⁻¹' C⊆connectedComponentIn (χ ⁻¹' U) p :=
    connected.subset_connectedComponentIn (mem_connectedComponentIn inside)
      (preimage_mono (connectedComponentIn_subset U (χ p)))
  apply Subset.antisymm
  · exact (embedding.continuous.continuousOn.image_connectedComponentIn_subset inside).trans
      (connectedComponentIn_mono _ (image_preimage_subset χ U))
  · intro q hq
    obtain ⟨w,rfl⟩ := confined hq
    exact ⟨w,subset hq,rfl⟩

/-- A component avoiding the boundary of a compact patch lies in
the actual plane-parametrized interior; its component correspondence
therefore holds in the full original manifold. -/
theorem compact_patch_component_image {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] [T2Space M]
    {χ : E → M} (embedding : IsOpenEmbedding χ)
    {K : Set M} (compact : IsCompact K) (image : range χ=interior K)
    {U : Set M} (edge : Disjoint U (frontier K)) {p : E} (inside : χ p∈U) :
    χ '' connectedComponentIn (χ ⁻¹' U) p=connectedComponentIn U (χ p) := by
  apply embedded_component_image embedding.isEmbedding inside
  have point : χ p∈K := interior_subset (image ▸ mem_range_self p)
  have confined := connected_patch_confinement isPreconnected_connectedComponentIn compact.isClosed
    ⟨χ p,mem_connectedComponentIn inside,point⟩
    (fun q hq boundary => Set.disjoint_left.mp edge
      (connectedComponentIn_subset U (χ p) hq) boundary)
  exact fun q hq => image.symm ▸ confined hq

/-- Component separation proved in the patch cannot disappear in
the original surface when the comparison region avoids its boundary. -/
theorem compact_patch_component_separation {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] [T2Space M]
    {χ : E → M} (embedding : IsOpenEmbedding χ)
    {K : Set M} (compact : IsCompact K) (image : range χ=interior K)
    {U : Set M} (edge : Disjoint U (frontier K)) {a b : E}
    (aU : χ a∈U) (bU : χ b∈U)
    (separate : connectedComponentIn (χ ⁻¹' U) a≠connectedComponentIn (χ ⁻¹' U) b) :
    connectedComponentIn U (χ a)≠connectedComponentIn U (χ b) := by
  intro equal
  apply separate
  have images : χ '' connectedComponentIn (χ ⁻¹' U) a=
      χ '' connectedComponentIn (χ ⁻¹' U) b := by
    rw [compact_patch_component_image embedding compact image edge aU,
      compact_patch_component_image embedding compact image edge bU]
    exact equal
  have preimages := congrArg (fun S : Set M => χ ⁻¹' S) images
  simpa only [preimage_image_eq _ embedding.injective] using preimages

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_component_separation
