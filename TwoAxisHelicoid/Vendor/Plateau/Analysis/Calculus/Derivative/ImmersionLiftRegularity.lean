/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Inverse.SmoothLocalInverse

set_option autoImplicit false



noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]




theorem contDiffAt_lift_of_immersion {f : E → F} {s : Set E} {ψ : G → E} {x : G}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hx : ψ x ∈ s)
    (hi : Injective (fderiv ℝ f (ψ x))) (hψ : ContinuousAt ψ x)
    (hc : ContDiffAt ℝ ∞ (f ∘ ψ) x) : ContDiffAt ℝ ∞ ψ x := by
  obtain ⟨r, U, V, hU, hxU, hV, hxV, _, hr, hleft, _⟩ :=
    exists_smooth_local_leftInverse hs hf hx hi
  have hrx : ContDiffAt ℝ ∞ r (f (ψ x)) :=
    (hr _ hxU).contDiffAt (hU.mem_nhds hxU)
  apply (hrx.comp x hc).congr_of_eventuallyEq
  filter_upwards [hψ (hV.mem_nhds hxV)] with y hy
  exact (hleft (ψ y) hy).symm

end DifferentialGeometry.Analysis
