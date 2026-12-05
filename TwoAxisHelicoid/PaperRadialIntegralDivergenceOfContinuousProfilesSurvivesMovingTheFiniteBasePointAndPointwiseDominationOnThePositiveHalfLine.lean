import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Field
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory
open scoped Topology Interval
theorem radial_integral_divergence_is_independent_of_finite_start (f:ℝ→ℝ)(cf:Continuous f){a:ℝ}
    (div:Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f (a+s)) atTop atTop)(x:ℝ):
    Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f (x+s)) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro b
  have ev:=div (eventually_ge_atTop (b-(∫t in x..a,f t)))
  obtain ⟨m,large⟩:=eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (m+a-x)] with r hr
  have h:=large (x+r-a) (by linarith)
  change b-(∫t in x..a,f t)≤∫s in (0:ℝ)..(x+r-a),f (a+s) at h
  rw [intervalIntegral.integral_comp_add_left,add_zero,show a+(x+r-a)=x+r by ring] at h
  change b≤∫s in (0:ℝ)..r,f (x+s)
  rw [intervalIntegral.integral_comp_add_left,add_zero,←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable x a) (cf.intervalIntegrable a (x+r))]
  linarith

theorem radial_integral_divergence_of_eventual_domination (f g:ℝ→ℝ)(cf:Continuous f)(cg:Continuous g){a:ℝ}
    (lower:∀u≥a,f u≤g u)(div:Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f (a+s)) atTop atTop)(x:ℝ):
    Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,g (x+s)) atTop atTop:=by
  apply radial_integral_divergence_is_independent_of_finite_start g cg (a:=a) _ x
  apply tendsto_atTop_mono' _ _ div
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact intervalIntegral.integral_mono_on hr ((cf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 r)
    ((cg.comp (continuous_const.add continuous_id)).intervalIntegrable 0 r) (fun u hu=>lower (a+u) (le_add_of_nonneg_right hu.1))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_integral_divergence_is_independent_of_finite_start
#print axioms TwoAxisHelicoid.Paper.radial_integral_divergence_of_eventual_domination
