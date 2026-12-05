import TwoAxisHelicoid.PaperOnEveryActualNonflatPrimaryLeafEachCompactRegionThatEntersAUniformlySmallerBallAboutAnyNonzeroOriginalSingularityHasABoundaryPointInTheOriginalBall
import TwoAxisHelicoid.PaperActualLeafChartedSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A nearby point of a primary nonflat leaf belongs to an intrinsically
non-relatively-compact component within the same prescribed spatial neighborhood.
The compact sets to be escaped are arbitrary compact sets of that same leaf. -/
theorem for_each_nearby_mark_on_any_nonflat_leaf_the_leaf_component_of_the_prescribed_extrinsic_ball_about_a_nonzero_singularity_escapes_every_intrinsic_compact_subset :
    ∃ε>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a),
      ∀{w n:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n 0 →
      ∀{r:ℝ},0<r → r≤‖w‖/2 → ∀{y:E3},∀yr:y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      letI:=D.atlas.intrinsicLeafTopology yr
      ∀p:IntrinsicBlowdownLeaf D.atlas y,dist p.position w<ε*r →
      ∀K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K →
      ∃q∈connectedComponentIn {z:IntrinsicBlowdownLeaf D.atlas y|dist z.position w<r} p,q∉K:=by
  classical
  obtain ⟨ε,ep,force⟩:=every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_nonzero_true_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball
  let η:=min ε 1/2
  have hp:0<η:=half_pos (lt_min ep zero_lt_one)
  refine ⟨η,hp,?_⟩
  intro s core a D w n ws nz flat r rp far y yr gap
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let _:LocallyConnectedSpace (IntrinsicBlowdownLeaf D.atlas y):=ChartedSpace.locallyConnectedSpace ℂ _
  intro p near K ck
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  let W:={z:IntrinsicBlowdownLeaf D.atlas y|dist z.position w<r}
  let V:=connectedComponentIn W p
  have op:IsOpen W:=isOpen_lt ((D.atlas.intrinsicLeaf_position_continuous yr).dist continuous_const) continuous_const
  have vo:IsOpen V:=op.connectedComponentIn
  have small:η*r≤r/2:=by
    dsimp only [η];linarith only [mul_le_mul_of_nonneg_right (min_le_right ε 1) rp.le]
  have narrow:η*r≤ε*(r/2):=by
    dsimp only [η];linarith only [mul_le_mul_of_nonneg_right (min_le_left ε 1) rp.le]
  have pin:p∈V:=mem_connectedComponentIn (show p∈W from near.trans_le (small.trans (half_le_self rp.le)))
  by_contra! contained
  have inc:V⊆K:=contained
  have compact:IsCompact (closure V):=ck.of_isClosed_subset isClosed_closure (closure_minimal inc ck.isClosed)
  obtain ⟨q,qf,qdist⟩:=force D ws nz flat (half_pos rp) ((half_le_self rp.le).trans far) yr gap (closure V) compact p (subset_closure pin) (near.trans_le narrow)
  have qi:q∈W:=qdist.trans_lt (half_lt_self rp)
  have qu:q∈connectedComponentIn W q:=mem_connectedComponentIn qi
  have qc:q∈closure V:=by simpa only [closure_closure] using qf.1
  obtain ⟨z,zw,zv⟩:=mem_closure_iff.mp qc (connectedComponentIn W q) op.connectedComponentIn qu
  have eq:V=connectedComponentIn W q:=(connectedComponentIn_eq zv).trans (connectedComponentIn_eq zw).symm
  have qv:q∈V:=eq.symm ▸ qu
  exact qf.2 (interior_maximal subset_closure vo qv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_each_nearby_mark_on_any_nonflat_leaf_the_leaf_component_of_the_prescribed_extrinsic_ball_about_a_nonzero_singularity_escapes_every_intrinsic_compact_subset
