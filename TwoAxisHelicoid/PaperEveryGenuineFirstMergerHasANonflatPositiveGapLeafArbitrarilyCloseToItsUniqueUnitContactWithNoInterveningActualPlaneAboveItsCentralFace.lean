import TwoAxisHelicoid.PaperAtArbitrarilySmallRadiiTheTrueCoreOfEveryFirstMergerReachesOneOpenFlatHeightGapWithNoInterveningFlatPlaneAndNoOtherSpatialSingularityNearby
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The unique singular unit contact is an endpoint of the nonzero singular
height graph. Inside the adjoining open height gap there are actual regular
leaf points arbitrarily close to that same contact at every small height. -/
theorem every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧ ∃H>0,
        (∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧
        (∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H) ∧
        ∀r>0,∃d>0,d≤H ∧ ∀t∈Ioo (0:ℝ) d,∃y∈D.L\D.P,dist y w<r ∧ inner ℝ y n=t := by
  obtain ⟨_,_,_,_,n,sign,cn,x,_,_,pos,gap,_⟩:=in_every_small_neighborhood_of_the_spatially_isolated_origin_of_a_genuine_first_merger_the_true_core_reaches_a_one_sided_gap_abutting_its_central_plane D flat (by norm_num : (0:ℝ)<1)
  obtain ⟨w,wu,wl,level,_,_,_⟩:=on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge D cn
  have ws:w∈D.P:=((Set.ext_iff.mp level w).mpr (mem_insert_of_mem _ (mem_singleton w))).1
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  let H:=inner ℝ x n
  have clear(v:E3)(vs:v∈D.P)(vc:inner ℝ v n∈Ioo (0:ℝ) H):False:=by
    have vn:v≠0:=by rintro rfl;simpa only [inner_zero_left,lt_self_iff_false] using vc.1
    exact gap _ vc.1 vc.2 (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed cn v vs vn)
  refine ⟨n,sign,cn,w,ws,wl,wu,H,pos,fun c hc=>gap c hc.1 hc.2,clear,?_⟩
  intro r rp
  obtain ⟨d,dp,_,support⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s D.marks.positive D.marks.shrinks D.outside wn (D.singular w ws) n cn.1 rp
  refine ⟨min d H,lt_min dp pos,min_le_right _ _,?_⟩
  intro t ht
  obtain ⟨y,yl,near,yh⟩:=support t ⟨by linarith only [dp,ht.1],ht.2.le.trans (min_le_left _ _)⟩
  change inner ℝ (y-w) n=t at yh
  rw [inner_sub_left,wl,sub_zero] at yh
  exact ⟨y,⟨yl,fun ys=>clear _ ys (yh ▸ ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)⟩,mem_ball.mp near,yh⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact
