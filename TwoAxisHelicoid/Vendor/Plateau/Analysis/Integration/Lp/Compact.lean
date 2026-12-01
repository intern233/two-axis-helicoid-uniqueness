/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem ContinuousOn.memLp_restrict_compact {S : Set X} (hS : IsCompact S)
    {f : X → F} (hf : ContinuousOn f S) (p : ℝ≥0∞) : MemLp f p (μ.restrict S) := by
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hS hS.measurableSet) C
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact hC x hx

end MeasureTheory

end
