import TwoAxisHelicoid.Vendor.Schoenflies.JordanClosed
import TwoAxisHelicoid.OpenEmbeddingCompactBoundary
import TwoAxisHelicoid.SlabCatenoidBoundaryMaximum

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- The proved Jordan theorem supplies an actual compact filling whose
boundary is contained in the given simple closed curve. -/
theorem jordan_filling_compact_boundary {C : Set Schoenflies.Plane}
    (curve : Schoenflies.IsJordanCurve C) :
    IsCompact (closure (Schoenflies.inside C)) ∧
      C⊆closure (Schoenflies.inside C) ∧
      frontier (closure (Schoenflies.inside C))⊆C := by
  have separation := Schoenflies.jordan_curve_theorem curve
  refine ⟨Metric.isCompact_of_isClosed_isBounded isClosed_closure
    separation.isBounded_inside.closure,?_,?_⟩
  · intro q hq
    have boundary : q∈frontier (Schoenflies.inside C) := by
      rwa [separation.frontier_inside]
    exact frontier_subset_closure boundary
  · intro q hq
    have boundary : q∈frontier (Schoenflies.inside C) := frontier_closure_subset hq
    rwa [separation.frontier_inside] at boundary

/-- A Jordan loop in a plane-parametrized piece of an actual minimal
surface bounds a compact patch satisfying the catenoid comparison. The
filled patch, its compactness, and its boundary are constructed, rather
than assumed as a maximum-principle input. -/
theorem minimal_slab_jordan_filling_bound {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {C : Set Schoenflies.Plane} (curve : Schoenflies.IsJordanCurve C)
    {c : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r) (radiusBound : r≤B)
    (thin : ∀ z∈closure (Schoenflies.inside C), |(Y (χ z)-c) 2|≤r/100)
    (edge : ∀ z∈C, catenoidLeafScale (Y (χ z)-c)≤B) :
    ∀ z∈closure (Schoenflies.inside C), catenoidLeafScale (Y (χ z)-c)≤B := by
  obtain ⟨compact,_,boundary⟩ := jordan_filling_compact_boundary curve
  let K := χ '' closure (Schoenflies.inside C)
  have compactK : IsCompact K := compact.image parameter.continuous
  have slabK : ∀ q∈K, |(Y q-c) 2|≤r/100 := by
    rintro _ ⟨z,hz,rfl⟩
    exact thin z hz
  have edgeK : ∀ q∈frontier K, catenoidLeafScale (Y q-c)≤B := by
    intro q hq
    change q∈frontier (χ '' closure (Schoenflies.inside C)) at hq
    rw [open_embedding_frontier_compact_image parameter compact] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    exact edge z (boundary hz)
  have bound := compact_slab_catenoid_boundary_bound continuousY regular minimal compactK
    positive radiusBound slabK edgeK
  intro z hz
  exact bound (χ z) ⟨z,hz,rfl⟩

end TwoAxisHelicoid
