import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

namespace TwoAxisHelicoid
open Set Topology

/-- An open embedding transports the exact boundary of a compact patch.
Compactness prevents new boundary points from appearing at the edge of
the open image. -/
theorem open_embedding_frontier_compact_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (embedding : IsOpenEmbedding f) {K : Set X} (compact : IsCompact K) :
    frontier (f '' K)=f '' frontier K := by
  have preimage : f ⁻¹' frontier (f '' K)=frontier K := by
    rw [embedding.isOpenMap.preimage_frontier_eq_frontier_preimage embedding.continuous,
      Set.preimage_image_eq _ embedding.injective]
  have closedImage : IsClosed (f '' K) := (compact.image embedding.continuous).isClosed
  ext y
  constructor
  · intro hy
    have imageK : y∈f '' K := by
      simpa only [closedImage.closure_eq] using hy.1
    obtain ⟨x,_,rfl⟩ := imageK
    refine ⟨x,?_,rfl⟩
    exact preimage ▸ hy
  · rintro ⟨x,hx,rfl⟩
    change x∈f ⁻¹' frontier (f '' K)
    rwa [preimage]

end TwoAxisHelicoid
