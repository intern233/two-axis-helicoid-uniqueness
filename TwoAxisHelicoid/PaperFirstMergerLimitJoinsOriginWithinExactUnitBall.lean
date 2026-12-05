import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperConnectedSupportCompactLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The limiting attachment mark is joined to the collapsed original core
in the true support inside the exact closed critical ball. -/
theorem FirstMergerRawBlowdown.attachment_connected_to_origin_within_critical_ball
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    D.x∈connectedComponentIn (closedBall (0:E3) 1 ∩ D.L) 0:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • X w
  have ct:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have yct(i:ℕ):Continuous (Y i):=by
    change Continuous (fun w:s.carrier=>a i • X w)
    exact (continuous_const (y:=a i)).smul ct
  have corelim:Tendsto (fun i=>Y i core) atTop (𝓝 0):=by
    simpa only [zero_smul] using (D.marks.shrinks.smul_const (X core))
  have hx:D.x∈closedBall (0:E3) 1:=mem_closedBall_zero_iff.mpr D.xunit.le
  apply connected_component_of_confined_surface_bridges Y D.L D.lClosed D.outside (isCompact_closedBall _ _)
    ⟨mem_closedBall_self zero_le_one,D.inside D.origin⟩ ⟨hx,D.supported⟩
  intro U un V vn
  apply Eventually.frequently
  filter_upwards [corelim.eventually un,corelim.eventually (ball_mem_nhds 0 zero_lt_one),D.converges.eventually vn] with i cu small ov
  let C:=connectedComponentIn ((Y i) ⁻¹' ball 0 1) core
  have coremem:core∈closure C:=subset_closure (mem_connectedComponentIn small)
  have omem:D.marks.attach i∈closure C:=(D.marks.atBoundary i).1
  have bound:closure C⊆(Y i) ⁻¹' closedBall 0 1:=closure_minimal (fun w hw=>
    ball_subset_closedBall (connectedComponentIn_subset _ core hw)) (isClosed_closedBall.preimage (yct i))
  refine ⟨(Y i) '' closure C,isPreconnected_connectedComponentIn.closure.image _ (yct i).continuousOn,?_,
    ⟨Y i core,⟨core,coremem,rfl⟩,cu⟩,⟨Y i (D.marks.attach i),⟨_,omem,rfl⟩,ov⟩⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨bound hw,mem_range_self w⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.attachment_connected_to_origin_within_critical_ball

