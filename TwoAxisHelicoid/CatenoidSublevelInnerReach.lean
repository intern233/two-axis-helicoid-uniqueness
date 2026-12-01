import TwoAxisHelicoid.CompactCatenoidMaximum
import TwoAxisHelicoid.CatenoidRadialBounds
import TwoAxisHelicoid.ContinuousSlabCatenoidLevel
import TwoAxisHelicoid.OpenEmbeddingCompactBoundary
import TwoAxisHelicoid.RegularBallComponentBoundary
import TwoAxisHelicoid.Vendor.Schoenflies.Curve

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

/-- A relatively compact catenoid sublevel patch of an actual minimal
surface in a thin slab must enter the central ball. Otherwise the
whole closure lies in the analytic foliation domain and the proved
minimum principle contradicts its strict sublevel value. -/
theorem minimal_catenoid_sublevel_patch_reaches_inner {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {S : Set M} (nonempty : S.Nonempty) (compact : IsCompact (closure S))
    {c : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r)
    (thin : ∀ q∈closure S, |(Y q-c) 2|≤r/100)
    (sublevel : ∀ q∈S, catenoidLeafScale (Y q-c)<B)
    (edge : ∀ q∈frontier S, catenoidLeafScale (Y q-c)=B) :
    ∃ q∈S, ‖coordinateToEuclidean (Y q-c)‖<r := by
  by_contra missing
  have outside : S⊆{q | r≤‖coordinateToEuclidean (Y q-c)‖} := by
    intro q hq
    exact le_of_not_gt (fun close => missing ⟨q,hq,close⟩)
  have outsideClosure : closure S⊆{q | r≤‖coordinateToEuclidean (Y q-c)‖} :=
    closure_minimal outside (isClosed_le continuous_const
      (coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm)
  have cone : ∀ q∈closure S, Y q-c∈CatenoidThinCone := fun q hq =>
    thin_slab_outside_ball_in_catenoid_cone positive (thin q hq) (outsideClosure hq)
  have boundary : ∀ q∈frontier (closure S), catenoidLeafScale (Y q-c)∈Icc B B := by
    intro q hq
    rw [edge q (frontier_closure_subset hq)]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨p,hp⟩ := nonempty
  have bound := compact_minimal_patch_catenoid_boundary_interval continuousY regular minimal
    compact cone boundary p (subset_closure hp)
  exact (sublevel p hp).not_ge bound.1

/-- The actual component of a catenoid sublevel on a plane-parametrized
minimal patch reaches the central ball whenever its closure is compact.
Its boundary level and the compact image used in the comparison are
derived from the continuous truncated scalar. -/
theorem minimal_plane_catenoid_component_reaches_inner {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {c : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r) (gap : r<B)
    (thin : ∀ q, |(Y (χ q)-c) 2|≤r/100)
    {p : Schoenflies.Plane} (inside : catenoidLeafScale (Y (χ p)-c)<B)
    (compact : IsCompact (closure (connectedComponentIn
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} p))) :
    ∃ q∈connectedComponentIn
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} p,
      ‖coordinateToEuclidean (Y (χ q)-c)‖<r := by
  let L := fun q : Schoenflies.Plane => truncatedCatenoidLevel r (Y (χ q)-c)
  let C := connectedComponentIn {q : Schoenflies.Plane | L q<B} p
  have sets : {q : Schoenflies.Plane | L q<B}=
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} := by
    ext q
    exact truncated_catenoid_sublevel gap _
  have pC : p∈C := mem_connectedComponentIn ((truncated_catenoid_sublevel gap _).mpr inside)
  have compactC : IsCompact (closure C) := by simpa only [C,sets] using compact
  have continuousL : Continuous L := continuous_truncated_catenoid_on_slab
    ((continuousY.comp parameter.continuous).sub continuous_const) positive thin
  have openC : IsOpen C := (isOpen_lt continuousL continuous_const).connectedComponentIn
  let K := χ '' closure C
  have compactK : IsCompact K := compactC.image parameter.continuous
  by_contra missing
  have outside : C⊆{q | r≤‖coordinateToEuclidean (Y (χ q)-c)‖} := by
    intro q hq
    have member : q∈connectedComponentIn
        {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} p := by
      simpa only [C,sets] using hq
    exact le_of_not_gt (fun close => missing ⟨q,member,close⟩)
  have outsideClosure : closure C⊆{q | r≤‖coordinateToEuclidean (Y (χ q)-c)‖} :=
    closure_minimal outside (isClosed_le continuous_const
      (coordinateToEuclidean.continuous.comp
        ((continuousY.comp parameter.continuous).sub continuous_const)).norm)
  have cone : ∀ q∈K, Y q-c∈CatenoidThinCone := by
    rintro q ⟨w,hw,rfl⟩
    exact thin_slab_outside_ball_in_catenoid_cone positive (thin w) (outsideClosure hw)
  have boundary : ∀ q∈frontier K, catenoidLeafScale (Y q-c)∈Icc B B := by
    intro q hq
    rw [show K=χ '' closure C from rfl,
      open_embedding_frontier_compact_image parameter compactC] at hq
    obtain ⟨w,hw,rfl⟩ := hq
    have value : L w=B := component_frontier_lies_on_level continuousL
      (frontier_closure_subset hw)
    have exactLevel : catenoidLeafScale (Y (χ w)-c)=B := by
      change max r (catenoidLeafScale (Y (χ w)-c))=B at value
      by_cases greater : r≤catenoidLeafScale (Y (χ w)-c)
      · simpa only [max_eq_right greater] using value
      · rw [max_eq_left (le_of_not_ge greater)] at value
        exact (gap.ne value).elim
    rw [exactLevel]
    exact ⟨le_rfl,le_rfl⟩
  have bound := compact_minimal_patch_catenoid_boundary_interval continuousY regular minimal
    compactK cone boundary (χ p) (mem_image_of_mem χ (subset_closure pC))
  exact inside.not_ge bound.1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_plane_catenoid_component_reaches_inner
