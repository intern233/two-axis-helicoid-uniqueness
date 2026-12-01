import TwoAxisHelicoid.PaperHeightCriticalLocal
import TwoAxisHelicoid.HeightLevelMaximum

/-!
Unconditional height-domain topology for the final paper's surface class.
Every ambient frame is permitted. In particular no helicoid axis is
selected by an unproved end theorem.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

/-- In any orthogonal ambient frame, a paper surface has no local
maximum of its physical height. -/
theorem PaperSurface.frame_height_no_local_max (s : PaperSurface)
    (F : HelicoidSpatialFrame) (p : s.carrier) :
    ¬ IsLocalMax (fun q : s.carrier => F.homeo (s.position q) 2) p := by
  let t := s.transport F
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, manifold, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    t.topologicalType t.smooth t.immersion t.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := manifold
  apply @surface_harmonic_nonconstant_no_local_max s.carrier s.topology S manifold _
    (fun q => F.homeo (s.position q) 2) _ t.height_nonconstant p
  intro q
  exact (charts (chartAt ℂ q) (chart_mem_atlas ℂ q) _
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1 2

/-- Actual boundary height bounds imply the same bounds throughout any
compact region, after every Euclidean frame change. -/
theorem PaperSurface.frame_compact_boundary_height_range (s : PaperSurface)
    (F : HelicoidSpatialFrame) {K : Set s.carrier} (compact : IsCompact K)
    {a b : ℝ} (boundary : ∀ p ∈ K, p ∉ interior K →
      a ≤ F.homeo (s.position p) 2 ∧ F.homeo (s.position p) 2 ≤ b) :
    ∀ p ∈ K, a ≤ F.homeo (s.position p) 2 ∧ F.homeo (s.position p) 2 ≤ b := by
  let t := s.transport F
  let := punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  have continuousH : Continuous (fun p : s.carrier => F.homeo (s.position p) 2) :=
    (continuous_apply 2).comp t.closedEmbedding.continuous
  obtain ⟨S, manifold, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    t.topologicalType t.smooth t.immersion t.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := manifold
  apply @surface_harmonic_compact_boundary_range s.carrier s.topology S manifold _
    (fun q => F.homeo (s.position q) 2) _ t.height_nonconstant
    K compact continuousH.continuousOn a b boundary
  intro q
  exact (charts (chartAt ℂ q) (chart_mem_atlas ℂ q) _
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1 2

/-- No one planar height level can enclose a compact surface region
with nonempty interior. This uses neither two axes nor asymptotics. -/
theorem PaperSurface.no_compact_height_domain (s : PaperSurface)
    (F : HelicoidSpatialFrame) {K : Set s.carrier} (compact : IsCompact K)
    (inside : (interior K).Nonempty) (c : ℝ) :
    ∃ p ∈ K, p ∉ interior K ∧ F.homeo (s.position p) 2 ≠ c := by
  by_contra! same
  have range := s.frame_compact_boundary_height_range F compact
    (a := c) (b := c) (fun p hp outside => by rw [same p hp outside]; exact ⟨le_rfl, le_rfl⟩)
  obtain ⟨p, hp⟩ := inside
  have equal (q : s.carrier) (hq : q ∈ K) : F.homeo (s.position q) 2 = c :=
    le_antisymm (range q hq).2 (range q hq).1
  apply s.frame_height_no_local_max F p
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
  rw [equal q hq, equal p (interior_subset hp)]

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.frame_height_no_local_max
#print axioms TwoAxisHelicoid.Paper.PaperSurface.frame_compact_boundary_height_range
#print axioms TwoAxisHelicoid.Paper.PaperSurface.no_compact_height_domain
