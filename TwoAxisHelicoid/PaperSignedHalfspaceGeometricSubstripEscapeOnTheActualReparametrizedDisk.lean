import TwoAxisHelicoid.PaperEveryTrueAxialGapIsTheGlobalRealDiskDiameter
import TwoAxisHelicoid.PaperPhysicalClosedSubslabEscapesOnEveryActualDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Relative closedness in the physical halfspace gives intrinsic
escape on every finite *interior* substrip of the normalized height. -/
theorem TrueAxisDiameterParameter.signed_halfspace_substrips_escape
    {D:Set E3}{m:E3}{t c τ:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)
    (closedIn:∀y∈closure D,0<τ*(inner ℝ y m-c)→y∈D):
    ∀b e:ℝ,0<b→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→
      τ*(inner ℝ (h.W (h.forward z)) m-c)∈Icc b e→R<‖h.W (h.forward z)‖:=by
  let e:RiemannUnitDisk≃ₜRiemannUnitDisk:=
    { toFun:=fun z=>⟨h.forward z,h.forward_maps z.property⟩
      invFun:=fun z=>⟨h.backward z,h.backward_maps z.property⟩
      left_inv:=fun z=>Subtype.ext (h.inverse_on z z.property).1
      right_inv:=fun z=>Subtype.ext (h.inverse_on z z.property).2
      continuous_toFun:=((h.forward_analytic.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.property)).subtype_mk _)
      continuous_invFun:=((h.backward_analytic.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.property)).subtype_mk _) }
  let hgt:=fun y:E3=>τ*(inner ℝ y m-c)
  have hc:Continuous hgt:=continuous_const.mul ((continuous_id.inner continuous_const).sub continuous_const)
  intro b upper bp T
  exact spatial_disk_closed_in_open_slab_escapes_each_closed_subslab (W:=h.W ∘ h.forward) (e.trans h.disk) (fun z=>h.chart_agrees (e z))
    hgt hc (lo:=0) (hi:=upper+1) (fun y cl inside=>closedIn y cl inside.1) b upper bp (by linarith) T
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.signed_halfspace_substrips_escape
