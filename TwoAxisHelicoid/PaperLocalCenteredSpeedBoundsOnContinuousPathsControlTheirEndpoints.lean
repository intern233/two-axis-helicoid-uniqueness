import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A pointwise neighborhood bound relative to each center controls the total change
on the unit interval. The neighborhoods may shrink at different rates. -/
theorem unit_interval_centered_speed_bounds_control_endpoints
    {E:Type*}[MetricSpace E](Y:unitInterval→E){k:ℝ}
    (localBound:∀t:unitInterval,∀ᶠ u in 𝓝 t,dist (Y u) (Y t)≤k*dist u t):
    dist (Y 1) (Y 0)≤k:=by
  have cont:Continuous Y:=continuous_iff_continuousAt.mpr (fun t=>by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) (localBound t)
    have lim:Continuous (fun u:unitInterval=>k*dist u t):=continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using lim.tendsto t)
  let A:Set unitInterval:={t|dist (Y t) (Y 0)≤k*(t:ℝ)}
  have cl:IsClosed A:=isClosed_le (cont.dist continuous_const) (continuous_const.mul continuous_subtype_val)
  have start:(0:unitInterval)∈A:=by change dist (Y 0) (Y 0)≤k*0;simp
  have all:Icc (0:unitInterval) 1⊆A:=(cl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin start (by
    intro t ht
    filter_upwards [self_mem_nhdsWithin, (localBound t).filter_mono nhdsWithin_le_nhds] with u hu near
    have le:(t:ℝ)≤(u:ℝ):=(show t<u from hu).le
    have dd:dist u t=(u:ℝ)-(t:ℝ):=by change dist (u:ℝ) (t:ℝ)=_;rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    change dist (Y u) (Y 0)≤k*(u:ℝ)
    have atT:dist (Y t) (Y 0)≤k*(t:ℝ):=ht.1
    rw [dd] at near
    linarith [dist_triangle (Y u) (Y t) (Y 0)])
  simpa [A] using (all (right_mem_Icc.mpr (show (0:unitInterval)≤1 by exact zero_le_one)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_interval_centered_speed_bounds_control_endpoints
