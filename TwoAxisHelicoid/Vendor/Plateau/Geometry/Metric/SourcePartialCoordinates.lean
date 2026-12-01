/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.SourceTangentSmooth
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false



noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in



theorem chartCoord_source_mfderiv {U : V → M} {z : V}
    (hU : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) U z) (p : M)
    (hp : U z ∈ (chartAt E p).source) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ (U z)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) U z) =
      fderiv ℝ ((extChartAt 𝓘(ℝ, E) p) ∘ U) z := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp,
    ← mfderiv_comp z (mdifferentiableAt_extChartAt hp) hU, mfderiv_eq_fderiv]
  ext v
  rfl

end DifferentialGeometry.Geometry
