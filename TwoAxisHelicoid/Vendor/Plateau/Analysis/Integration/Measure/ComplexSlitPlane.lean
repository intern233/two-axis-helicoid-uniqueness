/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Analysis.SpecialFunctions.PolarCoord

set_option autoImplicit false

open MeasureTheory Set Filter

namespace DifferentialGeometry.Topology

theorem ae_mem_complex_slitPlane : ∀ᵐ z : ℂ ∂volume, z ∈ Complex.slitPlane := by
  have hslit :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
      polarCoord_source_ae_eq_univ
  filter_upwards [hslit] with z hz
  have hm := hz.mpr (mem_univ z)
  change 0 < z.re ∨ z.im ≠ 0 at hm
  exact hm

end DifferentialGeometry.Topology
