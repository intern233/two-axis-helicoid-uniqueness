import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
/-- Even at a critical sphere level, the frontier of every material
component of an open physical ball lies on that exact physical sphere. -/
theorem open_physical_ball_component_frontier_radius {Y:Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (X:Y→E3) (co:Continuous X) (p:Y) (b:ℝ) {q:Y}
    (front:q∈frontier (connectedComponentIn (X ⁻¹' ball 0 b) p)):‖X q‖=b:=by
  let U:=X ⁻¹' ball 0 b
  let C:=connectedComponentIn U p
  have op:IsOpen U:=isOpen_ball.preimage co
  have oc:IsOpen C:=op.connectedComponentIn
  have cl:q∈closure C:=frontier_subset_closure front
  have closed:IsClosed (X ⁻¹' closedBall 0 b):=isClosed_closedBall.preimage co
  have outer:‖X q‖≤b:=mem_closedBall_zero_iff.mp ((closure_minimal ((connectedComponentIn_subset U p).trans
    (preimage_mono ball_subset_closedBall)) closed) cl)
  refine le_antisymm outer (le_of_not_gt ?_)
  intro less
  have hq:q∈U:=mem_ball_zero_iff.mpr less
  let D:=connectedComponentIn U q
  have near:D∈𝓝 q:=op.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq)
  obtain ⟨v,vd,vc⟩:=mem_closure_iff_nhds.mp cl D near
  have same:C=D:=(connectedComponentIn_eq vc).trans (connectedComponentIn_eq vd).symm
  exact (show q∉C from (oc.frontier_eq ▸ front).2) (same.symm ▸ mem_connectedComponentIn hq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_physical_ball_component_frontier_radius
