import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TwoAxisHelicoid.PaperEssentialTwoAxisHeightsForceCompleteDisjointReflectedLevelLinesWithEscapingNearestPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
/-- Each tail of an actual continuous proper line crosses every sphere
larger than the radius of a specified marked point. -/
theorem both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere
    (γ:ℝ→E3)(proper:IsProperMap γ)(u:ℝ){r:ℝ}(far:‖γ u‖<r):
    (∃t:ℝ,u<t ∧ ‖γ t‖=r) ∧ (∃t:ℝ,t<u ∧ ‖γ t‖=r):=by
  have lim:Tendsto (fun t=>‖γ t‖) (cocompact ℝ) atTop:=tendsto_norm_cocompact_atTop.comp (isProperMap_iff_tendsto_cocompact.mp proper).2
  have top:=lim.mono_left (atTop_le_cocompact (α:=ℝ))
  have bot:=lim.mono_left (atBot_le_cocompact (α:=ℝ))
  obtain ⟨v,uv,vhigh⟩:=((eventually_gt_atTop u).and (top.eventually_gt_atTop r)).exists
  obtain ⟨w,wu,whigh⟩:=((eventually_lt_atBot u).and (bot.eventually_gt_atTop r)).exists
  obtain ⟨t,ut,tr⟩:=intermediate_value_Icc uv.le proper.continuous.norm.continuousOn ⟨far.le,vhigh.le⟩
  obtain ⟨s,su,sr⟩:=intermediate_value_Icc' wu.le proper.continuous.norm.continuousOn ⟨far.le,whigh.le⟩
  exact ⟨⟨t,lt_of_le_of_ne ut.1 (fun eq=>far.ne (eq.symm ▸ tr)),tr⟩,
    ⟨s,lt_of_le_of_ne su.2 (fun eq=>far.ne (eq ▸ sr)),sr⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere
