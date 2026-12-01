import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option autoImplicit false
namespace TwoAxisHelicoid
open MeasureTheory Set
open scoped ENNReal

/-- Compatibility with the measurable-set form used by the imported
Plateau sources. The current library accepts the more general null-
measurable condition, which follows from the original hypothesis. -/
theorem plateau_eLpNorm_indicator_restrict {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E} {s : Set α}
    (hs : MeasurableSet s) :
    eLpNorm (s.indicator f) p μ=eLpNorm f p (μ.restrict s) :=
  MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet

theorem plateau_memLp_indicator_restrict {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E} {s : Set α}
    (hs : MeasurableSet s) :
    MemLp (s.indicator f) p μ ↔ MemLp f p (μ.restrict s) :=
  MeasureTheory.memLp_indicator_iff_restrict hs.nullMeasurableSet

end TwoAxisHelicoid
