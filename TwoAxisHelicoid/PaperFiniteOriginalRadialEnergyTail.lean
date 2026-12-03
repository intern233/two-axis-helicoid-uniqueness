import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import Mathlib.MeasureTheory.Measure.Continuity
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- Uniform mass on one escaping family of balls makes the nonnegative
energy measure finite on the *fixed original surface*. In particular
every positive-radius rescaled patch, uniformly separated from the
origin, spends vanishing energy. -/
theorem finite_radial_energy_vanishes_on_escaping_original_patches {T E ι:Type*}
    [MeasurableSpace T] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ:Measure T) (X:T→E) (xm:Measurable X) {l:Filter ι} [l.NeBot] {R:ι→ℝ}
    (escape:Tendsto R l atTop) {b:ℝ≥0∞} (bt:b<⊤)
    (bounded:∀ᶠ j in l,μ {q|‖X q‖≤R j}≤b):
    μ univ≤b ∧ ∀ (r:ℝ),0<r→∀ V:ι→Set T,(∀ᶠ j in l,∀ q∈V j,r*R j≤‖X q‖)→
      Tendsto (fun j=>μ (V j)) l (𝓝 0):=by
  let inside:=fun t:ℝ=>{q:T|‖X q‖≤t}
  have inc:Monotone inside:=fun t u ht q h=>le_trans h ht
  have all:⋃ t:ℝ,inside t=univ:=eq_univ_of_forall (fun q=>mem_iUnion.mpr ⟨‖X q‖,show ‖X q‖≤‖X q‖ from le_rfl⟩)
  have whole:μ univ≤b:=by
    rw [←all,inc.measure_iUnion]
    apply iSup_le
    intro t
    obtain ⟨j,ge,jb⟩:=((escape.eventually (eventually_ge_atTop t)).and bounded).exists
    exact (measure_mono (inc ge)).trans jb
  refine ⟨whole,?_⟩
  let outside:=fun t:ℝ=>{q:T|t≤‖X q‖}
  have dec:Antitone outside:=fun t u h q hq=>le_trans h hq
  have empty:⋂ t:ℝ,outside t=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    have contradiction:=mem_iInter.mp h (‖X q‖+1)
    change ‖X q‖+1≤‖X q‖ at contradiction
    linarith
  have lim:Tendsto (fun t=>μ (outside t)) atTop (𝓝 0):=by
    have meas (t:ℝ):NullMeasurableSet (outside t) μ:=(measurableSet_le measurable_const xm.norm).nullMeasurableSet
    have finite:μ (outside 0)≠⊤:=((measure_mono (subset_univ _)).trans_lt (whole.trans_lt bt)).ne
    change Tendsto (μ ∘ outside) atTop (𝓝 0)
    simpa only [empty,measure_empty] using tendsto_measure_iInter_atTop meas dec ⟨0,finite⟩
  intro r rp V lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim.comp (escape.const_mul_atTop rp)) (.of_forall fun _=>bot_le)
  exact lower.mono (fun j h=>measure_mono h)
end
end TwoAxisHelicoid.Paper
