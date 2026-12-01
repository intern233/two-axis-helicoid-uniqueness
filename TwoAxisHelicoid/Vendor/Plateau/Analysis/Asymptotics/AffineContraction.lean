/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section

namespace DifferentialGeometry.Analysis

theorem le_pow_mul_add_defect_of_affine_contraction
    {e : ℕ → ℝ} {θ δ : ℝ} (hθ : 0 ≤ θ)
    (hstep : ∀ j, e (j + 1) ≤ θ * e j + (1 - θ) * δ) (k : ℕ) :
    e k ≤ θ ^ k * e 0 + (1 - θ ^ k) * δ := by
  have h := le_geom (u := fun j => e j - δ) hθ k (fun j _ => by
    nlinarith [hstep j])
  nlinarith

end DifferentialGeometry.Analysis

end
