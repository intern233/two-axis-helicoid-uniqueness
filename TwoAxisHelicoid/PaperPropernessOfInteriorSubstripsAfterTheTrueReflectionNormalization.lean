import TwoAxisHelicoid.PaperEveryTrueAxialGapIsTheGlobalRealDiskDiameter
import TwoAxisHelicoid.PaperPhysicalClosedSubslabEscapesOnEveryActualDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Reparametrizing the true conformal disk to put the axis on its real
diameter preserves relative properness in every closed interior substrip. -/
theorem TrueAxisDiameterParameter.closed_substrips_escape_in_the_reflected_parameter
    {D:Set E3}{m:E3}{t lo hi:ℝ}(h:TrueAxisDiameterParameter D m t (Ioo lo hi))
    (closedIn:∀y∈closure D,inner ℝ y m∈Ioo lo hi→y∈D):
    ∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→
      inner ℝ (h.W (h.forward z)) m∈Icc b c→R<‖h.W (h.forward z)‖:=by
  let e:RiemannUnitDisk≃ₜRiemannUnitDisk:=
    { toFun:=fun z=>⟨h.forward z,h.forward_maps z.property⟩
      invFun:=fun z=>⟨h.backward z,h.backward_maps z.property⟩
      left_inv:=fun z=>Subtype.ext (h.inverse_on z z.property).1
      right_inv:=fun z=>Subtype.ext (h.inverse_on z z.property).2
      continuous_toFun:=((h.forward_analytic.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.property)).subtype_mk _)
      continuous_invFun:=((h.backward_analytic.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.property)).subtype_mk _) }
  exact spatial_disk_closed_in_open_slab_escapes_each_closed_subslab (W:=h.W ∘ h.forward) (e.trans h.disk) (fun z=>h.chart_agrees (e z))
    (fun y:E3=>inner ℝ y m) (continuous_id.inner continuous_const) closedIn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.closed_substrips_escape_in_the_reflected_parameter
