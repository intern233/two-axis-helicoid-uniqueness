import TwoAxisHelicoid.PaperTheAffineAtomVanishesAndTheTrueNonzeroHerglotzLawHasAllRequiredBoundaryMomentsOnEverySummablePositiveHalfPlaneColumn
import TwoAxisHelicoid.PaperTheIntegratedOddCauchyKernelHasUnboundedPositivePartialSumsAlongEveryLinearSpeedUniformlySeparatedRightHalfPlaneColumnWithFiniteNonzeroRightTailMass
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- Elementary kernel bound independent of the vertical argument; far from the boundary point the sharper reciprocal-distance bound holds. -/
theorem right_odd_cauchy_uniform_and_off_pole_bounds {x t e:ℝ}(ep:0<e)(wall:e≤x):
    |rightPlaneOddCauchyKernel x t|≤1/e ∧ (0<t→|rightPlaneOddCauchyKernel x t|≤1/t):=by
  have xp:=ep.trans_le wall
  have den:0<x^2+t^2:=by positivity
  rw [rightPlaneOddCauchyKernel,abs_div,abs_of_pos den]
  constructor
  · rw [div_le_div_iff₀ den ep]
    nlinarith [sq_nonneg (x-|t|),sq_abs t,mul_le_mul_of_nonneg_right wall (abs_nonneg t),sq_nonneg x,sq_nonneg t]
  · intro tp
    rw [abs_of_pos tp,div_le_div_iff₀ den tp]
    nlinarith [sq_nonneg x]
/-- The real sampling moments proved from the positive Poisson budget suffice for convergence of the uncompensated odd kernel to zero, even with unbounded quadratic mass on the lower boundary ray. -/
theorem along_a_true_ascending_bounded_width_sampling_column_the_integrated_uncompensated_odd_cauchy_response_of_its_boundary_law_tends_to_zero
    (ν:Measure ℝ)[IsFiniteMeasure ν](x y:ℕ→ℝ){e:ℝ}(ep:0<e)(wall:∀k,e≤x k)(rise:Tendsto y atTop atTop)
    (first:Integrable (fun s:ℝ=>|s|) ν)(upper:IntegrableOn (fun s:ℝ=>1+s^2) (Ici 0) ν):
    Tendsto (fun k=>∫s,(1+s^2)*rightPlaneOddCauchyKernel (x k) (y k-s) ∂ν) atTop (𝓝 0):=by
  let q:ℝ→ℝ:=(Ici (0:ℝ)).indicator (fun s=>1+s^2)
  have qi:Integrable q ν:=upper.integrable_indicator measurableSet_Ici
  let b(s:ℝ):ℝ:=1+|s|+(1/e)*q s
  have bi:Integrable b ν:=((integrable_const (μ:=ν) 1).add first).add (qi.const_mul _)
  have gm(k:ℕ):AEStronglyMeasurable (fun s=>(1+s^2)*rightPlaneOddCauchyKernel (x k) (y k-s)) ν:=by unfold rightPlaneOddCauchyKernel;fun_prop
  have gbound:∀ᶠk in atTop,∀ᵐs ∂ν,‖(1+s^2)*rightPlaneOddCauchyKernel (x k) (y k-s)‖≤b s:=by
    filter_upwards [rise.eventually_ge_atTop 1] with k yk
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤1+s^2)]
    have range:=right_odd_cauchy_uniform_and_off_pole_bounds (t:=y k-s) ep (wall k)
    by_cases hs:0≤s
    · simp only [b,q,Set.indicator_of_mem (show s∈Ici 0 from hs)]
      nlinarith [mul_le_mul_of_nonneg_left range.1 (show 0≤1+s^2 by positivity),abs_nonneg s]
    · simp only [b,q,Set.indicator_of_notMem (show s∉Ici 0 from hs),mul_zero,add_zero,abs_of_neg (lt_of_not_ge hs)]
      have tp:0<y k-s:=by linarith
      calc
        _≤(1+s^2)*(1/(y k-s)):=mul_le_mul_of_nonneg_left (range.2 tp) (by positivity)
        _≤1+ -s:=by
          rw [mul_one_div,div_le_iff₀ tp]
          nlinarith [mul_le_mul_of_nonneg_right yk (show 0≤1+ -s by linarith)]
  have lim:∀ᵐs ∂ν,Tendsto (fun k=>(1+s^2)*rightPlaneOddCauchyKernel (x k) (y k-s)) atTop (𝓝 0):=by
    filter_upwards with s
    have far:Tendsto (fun k=>y k-s) atTop atTop:=by simpa only [sub_eq_add_neg] using rise.atTop_add (tendsto_const_nhds (x:= -s))
    have inv:Tendsto (fun k=>1/(y k-s)) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp far
    have odd:Tendsto (fun k=>rightPlaneOddCauchyKernel (x k) (y k-s)) atTop (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun k=>norm_nonneg _ ) _ inv
      filter_upwards [far.eventually_gt_atTop 0] with k qpos
      exact (right_odd_cauchy_uniform_and_off_pole_bounds ep (wall k)).2 qpos
    simpa only [mul_zero] using (tendsto_const_nhds (x:=1+s^2)).mul odd
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall gm) gbound bi lim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.along_a_true_ascending_bounded_width_sampling_column_the_integrated_uncompensated_odd_cauchy_response_of_its_boundary_law_tends_to_zero
