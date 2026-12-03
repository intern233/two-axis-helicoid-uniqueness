import TwoAxisHelicoid.PaperSpatialSliceCompactComponentException
import TwoAxisHelicoid.PaperRawTransverseBlowdownHeightFrontier
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A transverse height component of the genuine blowdown is spatially
unbounded or contains the blowdown origin. In particular every nonzero
transverse height component is unbounded, for arbitrary Euclidean frame. -/
theorem raw_transverse_blowdown_height_component_reaches_origin_or_infinity
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (positive:∀ j,0<a j)
    (shrinks:Tendsto a atTop (𝓝 0)) {L:Set E3} (closedL:IsClosed L)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (Q:ActualRegularLimitPatch s a l L x) (F:HelicoidSpatialFrame)
    (crossing:fderiv ℝ (blowdownFrameLinearHeight F ∘ coordinateToEuclidean ∘ Q.position) 0≠0) :
    let T:=L ∩ (blowdownFrameLinearHeight F) ⁻¹' {blowdownFrameLinearHeight F x}
    ∃ p:T,(p:E3)=x ∧ ((∃ q∈connectedComponent p,(q:E3)=0) ∨
      ∀ R:ℝ,∃ q∈connectedComponent p,R<‖(q:E3)‖) := by
  intro T
  have xl:x∈L:=Q.center ▸ Q.in_limit 0 (mem_ball_self (by norm_num))
  let p:T:=⟨x,xl,rfl⟩
  refine ⟨p,rfl,?_⟩
  by_cases inf:∀ R:ℝ,∃ q∈connectedComponent p,R<‖(q:E3)‖
  · exact Or.inr inf
  left
  push Not at inf
  obtain ⟨R,bnd⟩:=inf
  have tc:IsClosed T:=closedL.inter (isClosed_singleton.preimage (blowdownFrameLinearHeight F).continuous)
  have compact:IsCompact (connectedComponent p):=
    (tc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) R)).of_isClosed_subset
      isClosed_connectedComponent (fun q hq=>mem_closedBall_zero_iff.mpr (bnd q hq))
  apply compact_component_of_off_point_frontier_test_contains_exception tc p _ compact
  intro V cv xv avoid
  obtain ⟨y,front,yl,equal⟩:=raw_transverse_blowdown_height_meets_all_off_origin_compact_frontiers finer positive shrinks closedL outside Q F crossing cv xv avoid
  exact ⟨y,front,yl,equal⟩
end
end TwoAxisHelicoid.Paper
