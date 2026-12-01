import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A continuous complex square root of a holomorphic function is holomorphic.
The argument includes zeros, using isolated zeros and removable singularities.
This is the local analytic fact used in Definition 8.1(3) of the final paper. -/

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

theorem continuous_hasDerivAt_of_square_nonzero {f : ℂ → ℂ} {z d : ℂ}
    (hc : ContinuousAt f z) (hz : f z ≠ 0)
    (hd : HasDerivAt (fun w => f w ^ 2) d z) :
    HasDerivAt f (d / (2 * f z)) z := by
  have hsum : f z + f z ≠ 0 := by simpa only [← two_mul] using mul_ne_zero (by norm_num : (2:ℂ)≠0) hz
  have limit := hd.tendsto_slope.div
    ((hc.add_const (f z)).mono_left nhdsWithin_le_nhds) hsum
  have equal : (fun w => slope (fun u => f u^2) z w / (f w+f z)) =ᶠ[𝓝[≠] z] slope f z := by
    filter_upwards [((hc.add_const (f z)).eventually_ne hsum).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hwz
    have hne : w-z≠0 := sub_ne_zero.mpr hwz
    rw [slope_def_field,slope_def_field]
    field_simp
    ring
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [← two_mul] using limit.congr' equal

theorem analyticAt_of_continuous_square {f : ℂ → ℂ} {z : ℂ}
    (hc : ∀ᶠ w in 𝓝 z, ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun w => f w^2) z) : AnalyticAt ℂ f z := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with zero | nonzero
  · have eq : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [zero] with w hw
      exact (sq_eq_zero_iff).mp hw
    exact (analyticAt_const (𝕜 := ℂ) (x := z) (v := (0:ℂ))).congr eq.symm
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (Filter.Eventually.self_of_nhds hc)
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds,
      ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,nonzero] with w hw ha' hn
    exact (continuous_hasDerivAt_of_square_nonzero hw
      (fun h => hn (by simp [h])) ha'.differentiableAt.hasDerivAt).differentiableAt

theorem continuousOn_analyticOnNhd_square_iff {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U) :
    AnalyticOnNhd ℂ (fun w => f w^2) U ↔ AnalyticOnNhd ℂ f U := by
  constructor
  · intro ha z hz
    apply analyticAt_of_continuous_square _ (ha z hz)
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hc.continuousAt (hU.mem_nhds hw)
  · intro ha z hz
    exact (ha z hz).pow 2

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.analyticAt_of_continuous_square
#print axioms TwoAxisHelicoid.continuousOn_analyticOnNhd_square_iff
