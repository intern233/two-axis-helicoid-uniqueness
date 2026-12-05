import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open MeasureTheory Set Function Filter Topology
open scoped Topology ENNReal NNReal
/-- A positive core forces escape of integrated logarithmic potentials even when their negative part can move arbitrarily far out in the finite-mass tail. The portion outside the chosen finite-mass right half-line only needs a sign. -/
theorem a_finite_nonzero_measure_window_with_uniformly_bounded_negative_logarithmic_deficit_and_eventual_pointwise_positive_drift_forces_the_full_potential_to_escape
    (μ:Measure ℝ){A:Set ℝ}(am:MeasurableSet A)(finite:μ A≠⊤)(positive:μ A≠0)
    (w:ℕ→ℝ)(wp:∀n,0<w n)(large:Tendsto w atTop atTop)(U:ℕ→ℝ→ℝ)
    (integrable:∀n,Integrable (U n) μ){c C:ℝ}(cp:0<c)(Cp:0≤C)
    (outside:∀n,∀s∉A,0≤U n s)
    (uniform:∀n,∀s∈A,-C≤U n s/w n)(drift:∀s∈A,∀ᶠ n in atTop,c≤U n s/w n):
    Tendsto (fun n=>∫s,U n s ∂μ) atTop atTop:=by
  let ν:=μ.restrict A
  have nu:ν univ=μ A:=by simp [ν]
  let _ : IsFiniteMeasure ν:=⟨nu ▸ finite.lt_top⟩
  let v(n:ℕ)(s:ℝ):ℝ:=min c (U n s/w n)
  have aeA:∀ᵐ s ∂ν,s∈A:=ae_restrict_mem am
  have meas(n:ℕ):AEStronglyMeasurable (v n) ν:=(aemeasurable_const.min (((integrable n).div_const (w n)).restrict.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have lim:∀ᵐ s ∂ν,Tendsto (fun n=>v n s) atTop (𝓝 c):=by
    filter_upwards [aeA] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [drift s hs] with n hn using (min_eq_left hn).symm
  have bounds(n:ℕ):∀ᵐ s ∂ν,‖v n s‖≤c+C:=by
    filter_upwards [aeA] with s hs
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,(min_le_left _ _).trans (le_add_of_nonneg_right Cp)⟩
    apply le_min
    · linarith
    · linarith only [uniform n s hs,cp]
  have converges:=tendsto_integral_of_dominated_convergence (fun _:ℝ=>c+C) meas (integrable_const _) bounds lim
  have positiveν:0<ν.real univ:=by rw [Measure.real,nu];exact ENNReal.toReal_pos positive finite
  have limval:0<∫_s:ℝ,c ∂ν:=by rw [integral_const,smul_eq_mul];exact mul_pos positiveν cp
  let d:ℝ:=(∫_s:ℝ,c ∂ν)/2
  have dpos:0<d:=half_pos limval
  have bound:∀ᶠ n in atTop,d<∫s,v n s ∂ν:=converges.eventually_const_lt (half_lt_self limval)
  have comp(n:ℕ):(∫s,v n s ∂ν)≤(∫s,U n s ∂μ)/w n:=by
    have iv:Integrable (v n) ν:=(integrable_const (c+C)).mono' (meas n) (bounds n)
    have right:Integrable (fun s=>U n s/w n) μ:=(integrable n).div_const _
    have cmp: (∫s,v n s ∂ν)≤∫s in A,U n s/w n ∂μ:=integral_mono_ae iv right.restrict (.of_forall fun _=>min_le_right _ _)
    have non:0≤∫s in Aᶜ,U n s/w n ∂μ:=integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem am.compl] with s hs
      exact div_nonneg (outside n s hs) (wp n).le)
    have split:=integral_add_compl am right
    rw [←integral_div]
    exact cmp.trans (by linarith only [split,non])
  apply tendsto_atTop_mono' atTop (f₂:=fun n=>∫s,U n s ∂μ) (f₁:=fun n=>d*w n) ?_ (large.const_mul_atTop dpos)
  filter_upwards [bound] with n hn
  exact (le_div_iff₀ (wp n)).mp (hn.le.trans (comp n))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_nonzero_measure_window_with_uniformly_bounded_negative_logarithmic_deficit_and_eventual_pointwise_positive_drift_forces_the_full_potential_to_escape
