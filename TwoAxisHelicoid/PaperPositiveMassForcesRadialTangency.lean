import TwoAxisHelicoid.PaperRawPositiveRadialTiltDensity
import TwoAxisHelicoid.PaperFiniteOriginalRadialEnergyTail
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function MeasureTheory
open scoped ENNReal Topology Manifold

/-- A measure of finite total weighted energy cannot keep a positive amount of
energy on shrinking-scale patches escaping to infinity. The physical area
lower bound has the same scale exponent as the pointwise tilt lower bound. -/
theorem no_positive_mass_with_escaping_tilt {T E ι : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {l : Filter ι} [l.NeBot]
    (μ : Measure T) (W : T → ℝ≥0∞) (X : T → E) (meas : Measurable X)
    (finite : μ.withDensity W univ < ⊤) (V : ι → Set T) (mv : ∀ j, MeasurableSet (V j))
    {a R : ι → ℝ} {d b : ℝ} (dp : 0 < d) (bp : 0 < b) {m : ℝ≥0∞} (mp : 0 < m)
    (rp : Tendsto R l atTop) (escape : ∀ᶠ j in l, ∀ p ∈ V j, d*R j ≤ ‖X p‖)
    (area : ∀ᶠ j in l, m ≤ (ENNReal.ofReal (a j))^2 * μ (V j))
    (tilt : ∀ᶠ j in l, ∀ p ∈ V j, ENNReal.ofReal b*(ENNReal.ofReal (a j))^2 ≤ W p) : False := by
  let ν := μ.withDensity W
  have tail := (finite_radial_energy_vanishes_on_escaping_original_patches ν X meas rp finite
    (Eventually.of_forall fun _ => measure_mono (subset_univ _))).2 d dp V escape
  have lim := tail.eventually_lt_const (show 0 < ENNReal.ofReal b * m from pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr bp).ne' mp.ne'))
  obtain ⟨j,hj,aj,tj⟩ := (lim.and (area.and tilt)).exists
  have weighted : ENNReal.ofReal b*((ENNReal.ofReal (a j))^2 * μ (V j)) ≤ ν (V j) := by
    rw [←mul_assoc]
    calc
      _ = ∫⁻ _ in V j, ENNReal.ofReal b*(ENNReal.ofReal (a j))^2 ∂μ := by simp
      _ ≤ ∫⁻ p in V j, W p ∂μ := setLIntegral_mono' (mv j) tj
      _ = _ := (withDensity_apply _ (mv j)).symm
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left aj (show 0 ≤ ENNReal.ofReal b from bot_le)).trans weighted)) hj

end TwoAxisHelicoid.Paper
