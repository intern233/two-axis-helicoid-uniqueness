import TwoAxisHelicoid.SmoothCompactApproximation
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [HasContDiffBump E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Shrinking convolution supports eventually stay inside any prescribed
open neighborhood of the original compact support. -/
theorem smoothCompactApprox_support_eventually
    {f : E → ℝ} (compact : HasCompactSupport f) {U : Set E}
    (openU : IsOpen U) (inside : tsupport f⊆U) :
    ∀ᶠ n in atTop,tsupport (smoothCompactApprox f n)⊆U := by
  obtain ⟨δ,positiveδ,insideδ⟩ := compact.isCompact.exists_cthickening_subset_open openU inside
  filter_upwards [(approximationBump_radius_tendsto (E := E)).eventually
    (gt_mem_nhds positiveδ)] with n radius
  apply Subset.trans _ insideδ
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset_swap
    (ContinuousLinearMap.lsmul ℝ ℝ) hx
  have normZ : ‖z‖≤δ := by
    rw [ContDiffBump.support_normed_eq] at hz
    have distance : dist z (0:E)<(approximationBump (E := E) n).rOut := hz
    simpa only [dist_zero_right] using distance.le.trans radius.le
  apply mem_cthickening_of_dist_le (y+z) y δ (tsupport f) (subset_tsupport f hy)
  simpa only [dist_eq_norm,add_sub_cancel_left] using normZ

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smoothCompactApprox_support_eventually
