import TwoAxisHelicoid.PaperRoundCollarObservableClusterContinuum
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology
/-- Two distinct limiting levels in a single ideal fiber force exact
intermediate values at original material points arbitrarily near that
ideal point. The approximating points satisfy equality before taking limits. -/
theorem exact_intermediate_observable_at_original_points_near_one_ideal_angle
    {M E:Type*}[TopologicalSpace M][MetricSpace E](d:OpenPartialHomeomorph M ℂ)
    {r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(w:RoundEndIdealCircle r)
    (f:M→E){U:Set M}(cont:ContinuousOn f U)
    (deep:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (w:ℂ),d.symm z∈U)
    {p q:E}(inP:p∈roundIdealObservableCluster d w f)(inQ:q∈roundIdealObservableCluster d w f)
    (h:E→ℝ)(ch:Continuous h){t:ℝ}(lower:h p<t)(upper:t<h q):
    ∃ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (w:ℂ),h (f (d.symm z))=t:=by
  intro skip
  let V:=U∩{v:M|h (f v)≠t}
  obtain ⟨v,_,vs⟩:=round_end_sector_has_one_material_component d rp rr target w V (deep.and skip)
  let C:=connectedComponentIn V v
  have sub:C⊆V:=connectedComponentIn_subset _ _
  have a:=mapClusterPt_iff_frequently.mp inP (h ⁻¹' Iio t) (ch.continuousAt.preimage_mem_nhds (gt_mem_nhds lower))
  have b:=mapClusterPt_iff_frequently.mp inQ (h ⁻¹' Ioi t) (ch.continuousAt.preimage_mem_nhds (lt_mem_nhds upper))
  obtain ⟨z,zl,zc⟩:=(a.and_eventually vs).exists
  obtain ⟨y,yh,yc⟩:=(b.and_eventually vs).exists
  have cf:ContinuousOn (h ∘ f) C:=ch.comp_continuousOn (cont.mono (sub.trans inter_subset_left))
  obtain ⟨q,hq,eq⟩:=isPreconnected_connectedComponentIn.intermediate_value zc yc cf
    (show t∈Icc ((h ∘ f) (d.symm z)) ((h ∘ f) (d.symm y)) from ⟨(show h (f (d.symm z))<t from zl).le,(show t<h (f (d.symm y)) from yh).le⟩)
  exact (sub hq).2 eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_intermediate_observable_at_original_points_near_one_ideal_angle
