import TwoAxisHelicoid.PaperNoncoreOriginalCurvatureInCenteredBalls
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology
/-- A genuinely high-curvature mark well inside a sufficiently large centered
ball is joined to the fixed genus core by a physical path staying in that
same ball. -/
theorem original_high_curvature_marks_join_core_inside_ball:
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier),
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,‖X p‖<ε*R→C/R<surfaceCurvatureScale s.position p→
      ∃γ:Path core p,∀t,‖X (γ t)‖<R:=by
  obtain ⟨ε,C,ep,cp,all⟩:=original_noncore_pieces_have_universal_center_curvature
  refine ⟨ε,C,ep,cp,?_⟩
  intro s core X
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨B,bp,est⟩:=all s core
  refine ⟨B,bp,?_⟩
  intro R big p near high
  let U:=X ⁻¹' ball 0 R
  let V:=connectedComponentIn U core
  have inV:p∈V:=by by_contra out;exact high.not_ge (est R big p near out)
  have op:IsOpen V:=(isOpen_ball.preimage (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).connectedComponentIn
  have conn:IsConnected V:=⟨⟨p,inV⟩,isPreconnected_connectedComponentIn⟩
  have root:core∈V:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp conn.nonempty)
  obtain ⟨γ,hγ⟩:=(op.isConnected_iff_isPathConnected.mp conn).joinedIn core root p inV
  refine ⟨γ,fun t=>?_⟩
  have inBall:X (γ t)∈ball 0 R:=connectedComponentIn_subset U core (hγ t)
  simpa only [mem_ball,dist_zero_right] using inBall
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_high_curvature_marks_join_core_inside_ball

