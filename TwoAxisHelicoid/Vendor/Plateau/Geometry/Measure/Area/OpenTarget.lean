/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.Manifold
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenTarget
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Basic
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

set_option autoImplicit false








open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



theorem riemannianAreaDensity_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : ℂ → U) (z : ℂ) :
    riemannianAreaDensity (g.restrictOpen U) u z =
      riemannianAreaDensity g (Subtype.val ∘ u) z := by
  unfold riemannianAreaDensity
  rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
  rfl



theorem riemannianArea_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : ℂ → U) (s : Set ℂ) :
    riemannianArea (g.restrictOpen U) u s = riemannianArea g (Subtype.val ∘ u) s := by
  unfold riemannianArea
  congr 1
  funext z
  exact riemannianAreaDensity_restrictOpen g U u z



theorem riemannianDiskArea_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (u : DifferentialGeometry.Topology.closedDisk → U) :
    riemannianDiskArea (g.restrictOpen U) u = riemannianDiskArea g (Subtype.val ∘ u) :=
  riemannianArea_restrictOpen g U (diskExtension u) _

end DifferentialGeometry.Geometry
