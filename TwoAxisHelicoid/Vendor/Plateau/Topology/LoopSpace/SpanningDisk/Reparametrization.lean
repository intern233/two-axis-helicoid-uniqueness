/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

theorem diskTrace_comp_of_map_boundary {M : Type*} [TopologicalSpace M]
    (u : C(closedDisk, M)) (φ : C(closedDisk, closedDisk)) (δ : C(loopCircle, loopCircle))
    (hboundary : ∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) :
    diskTrace (u.comp φ) = (diskTrace u).comp δ := by
  ext θ
  exact congrArg u (hboundary θ)

end DifferentialGeometry.Topology

end
