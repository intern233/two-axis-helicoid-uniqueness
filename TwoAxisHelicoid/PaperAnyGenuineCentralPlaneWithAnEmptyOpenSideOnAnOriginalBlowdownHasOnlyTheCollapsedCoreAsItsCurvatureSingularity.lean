import TwoAxisHelicoid.PaperIfAllActualSupportedHeightsAreFlatThenTheTrueFlatHeightsOfEveryUnmarkedBlowdownFillEachOpenHalfLineTheyMeet
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- If support lies on the nonnegative side, then the whole punctured central plane
is curvature-regular. This uses actual two-sided height crossings near every
nonzero genuine curvature singularity. -/
theorem when_the_negative_open_side_of_a_central_plane_is_empty_its_only_true_singular_point_is_the_collapsed_core
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    (one:∀x∈D.L,0≤ inner ℝ x n):
    ∀z∈D.P,inner ℝ z n=0 → z=0:=by
  intro z zs zh
  by_contra nz
  obtain ⟨d,dp,_,fill⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s D.atlas.positive D.shrinks D.outside nz (D.singular z zs) n flat.1 (R:=1) zero_lt_one
  obtain ⟨y,yl,_,val⟩:=fill (-d) ⟨le_rfl,by linarith only [dp]⟩
  change inner ℝ (y-z) n= -d at val
  rw [inner_sub_left,zh,sub_zero] at val
  exact (one y yl).not_gt (val.trans_lt (neg_lt_zero.mpr dp))
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.when_the_negative_open_side_of_a_central_plane_is_empty_its_only_true_singular_point_is_the_collapsed_core
