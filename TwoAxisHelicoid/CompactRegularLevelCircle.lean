import TwoAxisHelicoid.RegularHeightComponentObstruction
import TwoAxisHelicoid.CompactRealCurveCircle

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Set Topology

/-- A compact connected component covered by actual real-line charts
is a circle. Other components of the ambient level may be singular. -/
theorem compact_regular_component_is_circle {S : Type*} [TopologicalSpace S]
    [T2Space S] (x : S)
    (charts : ∀ y ∈ connectedComponent x,
      ∃ e : OpenPartialHomeomorph S ℝ, y ∈ e.source)
    (compact : IsCompact (connectedComponent x)) :
    Nonempty ((connectedComponent x) ≃ₜ Metric.sphere (0 : ℂ) 1) := by
  classical
  have openC := (regular_component_locally_path_connected x charts).1
  let U : TopologicalSpace.Opens S := ⟨connectedComponent x, openC⟩
  have nonempty : Nonempty U := ⟨⟨x, mem_connectedComponent⟩⟩
  choose chart point using fun y : U => charts y.1 y.2
  let c := fun y : U => (chart y).subtypeRestr (s := U) nonempty
  have source (y : U) : y ∈ (c y).source := by
    change y ∈ ((chart y).subtypeRestr _).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact point y
  let : ChartedSpace ℝ U := ⟨range c, c, source, mem_range_self⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp compact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact compact_connected_real_manifold_is_circle (M := U)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_regular_component_is_circle
