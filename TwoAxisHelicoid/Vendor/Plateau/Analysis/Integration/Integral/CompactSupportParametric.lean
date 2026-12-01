/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false







noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]



theorem contDiffOn_planeIntegral_of_compact_support {n : ℕ∞}
    {f : P → ℂ → ℝ} {S : Set P} {K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K)
    (hzero : ∀ p, ∀ w, p ∈ S → w ∉ K → f p w = 0)
    (hf : ContDiffOn ℝ n (fun q : P × ℂ => f q.1 q.2) (S ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ w : ℂ, f p w) S := by
  have h := contDiffOn_convolution_left_with_param_comp (μ := (volume : Measure ℂ))
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : P => (0 : ℂ)) contDiffOn_const
    hS hK hzero (f := fun _ : ℂ => (1 : ℝ)) continuous_const.locallyIntegrable hf
  simpa only [convolution_def, ContinuousLinearMap.mul_apply', mul_one] using h

end DifferentialGeometry.Analysis
