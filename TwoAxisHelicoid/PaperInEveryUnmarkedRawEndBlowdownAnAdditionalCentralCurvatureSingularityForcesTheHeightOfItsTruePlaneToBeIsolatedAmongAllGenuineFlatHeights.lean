import TwoAxisHelicoid.PaperOnAnyUnmarkedOriginalSurfaceASecondHigherTrueFlatPlaneForcesTheCurvatureColumnOfEachLowerPositiveFlatPlaneIntoAUniformSpatialBallAboutTheCollapsedCore
import TwoAxisHelicoid.PaperEachSufficientlyCloseFullFlatHeightForcesANearbyActualSingularityAtMostALinearDistanceAway

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A second singularity in the plane through the topology-carrying core
isolates its flat height, even when the other flat heights have gaps. -/
theorem a_nonzero_curvature_singularity_on_the_true_central_plane_of_an_unmarked_original_blowdown_forces_its_flat_height_to_be_isolated_among_all_true_flat_heights
    (s:PaperSurface) (core:s.carrier) {a:ℕ→ℝ} (D:RawEndLimit s a) {m p:E3}
    (central:IsFlatBlowdownPlane D.atlas m 0) (ps:p∈D.P) (nz:p≠0) (ph:inner ℝ p m=0):
    ∃δ>0,∀h:ℝ,0 < |h| → |h| < δ → ¬IsFlatBlowdownPlane D.atlas m h := by
  obtain ⟨C,cp,bound⟩ := the_unique_singularity_of_each_positive_true_plane_lies_in_a_uniform_ball_whose_radius_is_a_constant_times_the_height_of_any_higher_true_plane s core
  obtain ⟨B,b1,move⟩ := every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  have bpos : 0<B := by linarith
  have pp : 0<‖p‖ := norm_pos_iff.mpr nz
  have oneSide {n:E3} (basal:IsFlatBlowdownPlane D.atlas n 0) (atZero:inner ℝ p n=0) :
      ∃δ>0,∀h:ℝ,0<h → h<δ → ¬IsFlatBlowdownPlane D.atlas n h := by
    let K:=B+C
    have kp : 0<K := add_pos bpos cp
    let r:=‖p‖/K
    have rp : 0<r:=div_pos pp kp
    have pair {u v:ℝ} (up:0<u) (uv:u<v) (vr:v<r) (fu:IsFlatBlowdownPlane D.atlas n u)
        (fv:IsFlatBlowdownPlane D.atlas n v) : False := by
      have vr' : v*K<‖p‖ := (lt_div_iff₀ kp).1 vr
      have vp := up.trans uv
      have bv : B*u < B*v := mul_lt_mul_of_pos_left uv bpos
      have cv : 0<C*v := mul_pos cp vp
      have reach : B*|u-inner ℝ p n| < ‖p‖ := by
        rw [atZero,sub_zero,abs_of_pos up];dsimp [K] at vr';nlinarith
      obtain ⟨q,qs,qh,distBound⟩ := move fu p ps nz reach
      rw [atZero,sub_zero,abs_of_pos up] at distBound
      have size := bound D basal up uv fu fv q qs qh
      have triangle : ‖p‖≤dist q p+‖q‖ := by
        simpa only [dist_comm p q,dist_zero_right] using dist_triangle p q (0:E3)
      dsimp [K] at vr';nlinarith
    by_cases hit:∃h:ℝ,0<h ∧ h<r ∧ IsFlatBlowdownPlane D.atlas n h
    · obtain ⟨v,vp,vr,fv⟩:=hit
      exact ⟨v,vp,fun u up uv fu => pair up uv vr fu fv⟩
    exact ⟨r,rp,fun u up ur fu => hit ⟨u,up,ur,fu⟩⟩
  obtain ⟨r,rp,right⟩:=oneSide central ph
  obtain ⟨l,lp,left⟩:=oneSide (by simpa only [neg_zero] using flat_plane_neg_normal D.atlas central) (by simp only [inner_neg_right,ph,neg_zero])
  refine ⟨min r l,lt_min rp lp,?_⟩
  intro h hp hr flat
  rcases lt_or_gt_of_ne (abs_pos.mp hp) with hn|hn
  · have pos:0 < -h := neg_pos.mpr hn
    apply left (-h) pos _ (flat_plane_neg_normal D.atlas flat)
    simpa only [abs_of_neg hn] using hr.trans_le (min_le_right _ _)
  · apply right h hn _ flat
    simpa only [abs_of_pos hn] using hr.trans_le (min_le_left _ _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_curvature_singularity_on_the_true_central_plane_of_an_unmarked_original_blowdown_forces_its_flat_height_to_be_isolated_among_all_true_flat_heights
