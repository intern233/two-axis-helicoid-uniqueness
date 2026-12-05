import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
/-- A real function with derivative tending to zero along a ray grows
sublinearly even when its values are unbounded. -/
theorem actual_ray_function_is_sublinear_of_vanishing_derivative
    {f g:ℝ→ℝ}(hf:∀ᶠ t in atTop, HasDerivAt f (g t) t)(hg:Tendsto g atTop (𝓝 0)):
    Tendsto (fun t=>f t/t) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨a,ha⟩:=eventually_atTop.mp (hf.and (Metric.tendsto_nhds.mp hg (ε/2) (by positivity)))
  let b:=max 1 a
  have bp:0<b:=zero_lt_one.trans_le (le_max_left _ _)
  have ge:a≤b:=le_max_right _ _
  have lim:Tendsto (fun t:ℝ=>f b/t) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=f b)).mul tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop b,Metric.tendsto_nhds.mp lim (ε/2) (by positivity)] with t bt small
  have pos:=bp.trans bt
  obtain ⟨u,hu,eq⟩:=exists_deriv_eq_slope f bt
    (fun x hx=>(ha x (ge.trans hx.1)).1.continuousAt.continuousWithinAt)
    (fun x hx=>(ha x (ge.trans hx.1.le)).1.differentiableAt.differentiableWithinAt)
  rw [(ha u (ge.trans hu.1.le)).1.deriv,eq_div_iff (sub_pos.mpr bt).ne'] at eq
  have gap:|g u|<ε/2:=by simpa only [Real.dist_eq,sub_zero] using (ha u (ge.trans hu.1.le)).2
  have atb:|f b|<(ε/2)*t:=by
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos,div_lt_iff₀ pos] at small;exact small
  have est:|f t-f b|<(ε/2)*(t-b):=by
    rw [←eq,abs_mul,abs_of_pos (sub_pos.mpr bt)]
    exact mul_lt_mul_of_pos_right gap (sub_pos.mpr bt)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  have tri:=abs_add_le (f t-f b) (f b)
  rw [sub_add_cancel] at tri
  nlinarith only [tri,est,atb,mul_pos ep bp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_ray_function_is_sublinear_of_vanishing_derivative

