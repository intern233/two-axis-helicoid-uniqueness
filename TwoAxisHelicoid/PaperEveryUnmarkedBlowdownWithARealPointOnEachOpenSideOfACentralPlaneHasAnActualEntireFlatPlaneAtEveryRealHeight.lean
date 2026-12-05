import TwoAxisHelicoid.PaperIfAllActualSupportedHeightsAreFlatThenTheTrueFlatHeightsOfEveryUnmarkedBlowdownFillEachOpenHalfLineTheyMeet
import TwoAxisHelicoid.PaperEveryHeightOfTheTruePhysicalSupportOfAnArbitraryUnmarkedBlowdownIsAnActualEntireFlatPlane
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The occurrence of actual support on both sides is sufficient for a foliation
by all affine planes of the fixed orientation. -/
theorem a_single_actual_support_point_on_each_side_of_any_genuine_central_plane_fills_every_real_height_by_true_flat_planes
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    (pos:∃x∈D.L,0< inner ℝ x n)(neg:∃x∈D.L,inner ℝ x n<0):
    ∀t:ℝ,IsFlatBlowdownPlane D.atlas n t:=by
  obtain ⟨x,xl,xh⟩:=pos
  obtain ⟨y,yl,yh⟩:=neg
  have rev:IsFlatBlowdownPlane D.atlas (-n) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat
  intro t
  rcases lt_trichotomy 0 t with p|eq|m
  · exact D.a_single_positive_supported_height_on_a_blowdown_with_flat_supported_heights_fills_the_whole_positive_ray flat (D.on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane flat) xl xh t p
  · exact eq ▸ flat
  · have rr:=D.a_single_positive_supported_height_on_a_blowdown_with_flat_supported_heights_fills_the_whole_positive_ray rev (D.on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane rev) yl (show 0< inner ℝ y (-n) by simpa only [inner_neg_right,neg_pos] using yh) (-t) (neg_pos.mpr m)
    simpa only [neg_neg] using flat_plane_neg_normal D.atlas rr
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_single_actual_support_point_on_each_side_of_any_genuine_central_plane_fills_every_real_height_by_true_flat_planes
