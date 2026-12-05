import TwoAxisHelicoid.PaperAConnectedInwardApproachToAPositiveTurnOnAnActualPrimaryGapLeafUnderNeighborhoodProjectionInjectivityLiesInsideAGenuineCompactDiskWithThePrescribedSpatialRim
import TwoAxisHelicoid.PaperEveryCompactRegionOfAGenuinePositiveGapLeafWhoseIntrinsicFrontierAvoidsAClosedSpatialBallSatisfiesTheUnconditionalOneSidedCurvatureBoundAtItsInteriorMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A single actual one-turn rim and connected inward approach, with local support injectivity at the endpoint, are sufficient for the original one-sided bound on the true marked leaf curvature. Neither a filling nor a global projection inverse is an input. -/
theorem FirstMergerRawBlowdown.any_hot_positive_gap_leaf_mark_connected_inward_to_a_genuine_round_turn_under_local_support_projection_injectivity_obeys_the_actual_one_sided_curvature_bound
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a):
    ∃ε>0,∀{w n:E3}{r:ℝ},IsFlatBlowdownPlane D.atlas n 0→inner ℝ w n=0→0<r→3*r<‖w‖→
    ∀{x:E3},∀reg:x∈D.L\D.P,0 < inner ℝ x n→¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)→
    let L:=IntrinsicBlowdownLeaf D.atlas x
    letI:=D.atlas.intrinsicLeafTopology reg
    letI:=D.atlas.intrinsicLeafChartedSpace reg
    ∀(P:E3→L[ℝ]ℂ),(∀z,‖P z‖≤‖z‖)→∀(hot y:L)(J:Set L),
      IsPreconnected J→hot∈J→y∈closure J→(∀z∈J,‖P z.position‖<‖P y.position‖)→
      (∃U∈𝓝 y.position,InjOn P (U∩D.L))→∀curve:C(Circle,E3),
      curve 1=y.position→(∀u,curve u∈D.atlas.leaf x)→(∀u,P (curve u)=(u:ℂ)*P y.position)→
      ‖P w‖+3*r<‖P y.position‖→dist hot.position w<ε*r→
      surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) hot≤r⁻¹:=by
  obtain ⟨ε,ep,cap⟩:=the_mark_of_every_compact_region_of_a_positive_gap_leaf_whose_intrinsic_frontier_avoids_the_entire_spatial_window_obeys_the_original_one_sided_disk_curvature_estimate D
  refine ⟨ε,ep,?_⟩
  intro w n r flat wl rp far x reg pos gap L
  let _:=D.atlas.intrinsicLeafTopology reg
  let _:=D.atlas.intrinsicLeafChartedSpace reg
  intro P pn hot y J connected inside contact inward loc curve start belongs proj margin near
  have positive:∀z∈D.atlas.leaf x,0 < inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat reg pos.ne' with yes|no
    · exact yes
    · exact (pos.not_gt (no x (D.atlas.mem_leaf_self x))).elim
  obtain ⟨K,_,ck,mark,_,_,_,_,rim,_⟩:=D.a_connected_inward_set_at_a_positive_spatial_circle_under_local_support_injectivity_is_inside_a_compact_positive_leaf_disk_with_the_exact_spatial_rim flat reg gap P (innerSL ℝ n) hot y J connected inside contact inward loc curve start belongs proj (fun u=>by change 0 < inner ℝ n (curve u);rw [real_inner_comm];exact positive _ (belongs u))
  apply cap flat wl rp far reg pos gap K ck _ hot (interior_subset mark) near
  intro q qf
  have triangle:=norm_add_le (P (q.position-w)) (P w)
  rw [map_sub,sub_add_cancel,rim q qf] at triangle
  have distbound:‖P (q.position-w)‖≤dist q.position w:=by rw [dist_eq_norm];exact pn _
  rw [map_sub] at distbound
  linarith only [triangle,distbound,margin]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.any_hot_positive_gap_leaf_mark_connected_inward_to_a_genuine_round_turn_under_local_support_projection_injectivity_obeys_the_actual_one_sided_curvature_bound
