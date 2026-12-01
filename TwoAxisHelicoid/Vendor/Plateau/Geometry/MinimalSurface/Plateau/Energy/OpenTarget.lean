/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence

set_option autoImplicit false

section

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianDiskEnergy_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (q : closedDisk → N) :
    riemannianDiskEnergy (g.restrictOpen N) q =
      riemannianDiskEnergy g (Subtype.val ∘ q) := by
  unfold riemannianDiskEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => diskMapEnergyDensity_restrictOpen g N _ z

end DifferentialGeometry.Geometry

end

end
