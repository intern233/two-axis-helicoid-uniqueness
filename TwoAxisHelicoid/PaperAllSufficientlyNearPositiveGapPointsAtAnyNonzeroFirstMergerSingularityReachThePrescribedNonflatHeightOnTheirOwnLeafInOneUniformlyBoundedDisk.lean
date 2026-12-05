import TwoAxisHelicoid.PaperEveryInteriorSeedOfAnUncappedPrimaryGapLeafEitherReachesTheChosenHeightInAFixedProjectedDiskOrLiesOnTheInnerSideOfAnActualSingleTurnClosedProjectedCircle
import TwoAxisHelicoid.PaperFarAboveTheProjectionCylinderTheEntireNonflatRegularFirstMergerSupportHasLocallyInjectiveProjectionAtAllPointsInABoundedHeightWindowWithoutBoundingAnyLeaf
import TwoAxisHelicoid.PaperAConnectedInwardApproachToAPositiveTurnOnAnActualPrimaryGapLeafUnderNeighborhoodProjectionInjectivityLiesInsideAGenuineCompactDiskWithThePrescribedSpatialRim
import TwoAxisHelicoid.PaperOnEveryActualNonflatPrimaryLeafEachCompactRegionThatEntersAUniformlySmallerBallAboutAnyNonzeroOriginalSingularityHasABoundaryPointInTheOriginalBall
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- All leaves entering a uniform small ball about the same true singular point
from inside a positive gap cross an interior level in one bounded disk. -/
theorem every_primary_leaf_entering_a_uniformly_small_ball_at_a_nonzero_original_singularity_from_a_positive_gap_hits_the_prescribed_nonflat_height_in_one_fixed_projected_disk :
    ∃ε>0,∀{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){w n:E3},
    w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∀P:E3→L[ℝ]ℂ,(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
    ∀c>0,(∀d∈Ioc (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n d) →
    ∀r>0,r≤‖w‖/2 → ∃B>0,∀x∈D.L\D.P,dist x w<ε*r → inner ℝ x n∈Ioo (0:ℝ) c →
      ∃v∈D.atlas.leaf x,inner ℝ v n=c ∧ ‖P v‖≤B := by
  classical
  obtain ⟨e,ep,pin⟩:=every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_nonzero_true_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball
  refine ⟨min e 1,lt_min ep zero_lt_one,?_⟩
  intro s o a D w n ws nz flat ν normal P pn split c cp gap r rp far
  obtain ⟨R,_,turn⟩:=every_interior_point_of_a_positive_first_merger_leaf_reaches_the_prescribed_nonflat_height_in_the_projected_disk_or_has_a_single_turn_jordan_rim_approached_from_inside_by_that_very_point D flat normal P pn split c cp gap
  obtain ⟨T,_,loc⟩:=far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support D flat normal P pn split cp
  let B:=max (max R T) (‖w‖+r)+1
  have br:R<B:=by dsimp only [B];linarith only [(le_max_left R T).trans (le_max_left (max R T) (‖w‖+r))]
  have bt:T<B:=by dsimp only [B];linarith only [(le_max_right R T).trans (le_max_left (max R T) (‖w‖+r))]
  have bw:‖w‖+r<B:=by dsimp only [B];linarith only [le_max_right (max R T) (‖w‖+r)]
  refine ⟨B,lt_trans (add_pos_of_nonneg_of_pos (norm_nonneg _) rp) bw,?_⟩
  intro x xr near xh
  have near' :dist x w<e*r:=near.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)
  have dx:dist x w<r:=by simpa only [one_mul] using near.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)
  have radius(v:E3)(d:dist v w≤r):‖P v‖<B:=by
    have tri:=dist_triangle v w 0
    simp only [dist_zero_right] at tri
    exact (pn v).trans_lt (by linarith only [tri,d,bw])
  rcases turn B br x xr (radius x dx.le) xh with cross|rim
  · exact cross
  let _:=D.atlas.intrinsicLeafTopology xr
  obtain ⟨y,rad,yh,J,jc,start,edge,inside,σ,sy,_,curve⟩:=rim
  let p:IntrinsicBlowdownLeaf D.atlas x:=⟨x,D.atlas.mem_leaf_self x⟩
  have one:=loc y.position (D.atlas.leaf_subset_regular xr y.mem_leaf) (rad ▸ bt) (by rw [abs_of_pos yh.1];exact yh.2.le) (gap _ ⟨yh.1,yh.2.le⟩)
  have pos:∀v∈D.atlas.leaf x,0< inner ℝ v n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xh.1.ne').resolve_right (fun bad=>xh.1.asymm (bad x (D.atlas.mem_leaf_self x)))
  let H:=innerSL ℝ n
  have act(v:E3):H v=inner ℝ v n:=real_inner_comm v n
  obtain ⟨K,b,compact,member,_,_,_,_,bound,_⟩:=D.a_connected_inward_set_at_a_positive_spatial_circle_under_local_support_injectivity_is_inside_a_compact_positive_leaf_disk_with_the_exact_spatial_rim flat xr (gap _ ⟨xh.1,xh.2.le⟩) P H p y J jc.isPreconnected start edge (fun z hz=>rad ▸ inside z hz) one σ sy (fun u=>(curve u).1) (fun u=>(curve u).2.1) (fun u=>by rw [act];exact pos _ (curve u).1)
  obtain ⟨z,hz,small⟩:=pin D ws nz flat rp far xr (gap _ ⟨xh.1,xh.2.le⟩) K compact p (interior_subset member) near'
  exact False.elim ((radius z.position small).ne ((bound z hz).trans rad))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_primary_leaf_entering_a_uniformly_small_ball_at_a_nonzero_original_singularity_from_a_positive_gap_hits_the_prescribed_nonflat_height_in_one_fixed_projected_disk
