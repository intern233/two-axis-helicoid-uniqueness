import TwoAxisHelicoid.PaperEveryOneSidedCentralPlaneOfAGenuineUnmarkedBlowdownHasArbitrarilyThinTrueClosedUnitCirclesOnTheOriginalSurface
import TwoAxisHelicoid.PaperNoGenuineCentralPlaneOfAnyOriginalUnmarkedBlowdownAllowsClosedTrueMaterialUnitCirclesOfArbitrarilySmallHeight
import TwoAxisHelicoid.PaperEveryUnmarkedBlowdownWithARealPointOnEachOpenSideOfACentralPlaneHasAnActualEntireFlatPlaneAtEveryRealHeight
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace
/-- At each orientation, at least one actual support point is strictly below the central plane. -/
theorem each_true_central_plane_of_every_unmarked_raw_end_limit_has_a_supported_point_on_its_negative_open_side
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(central:IsFlatBlowdownPlane D.atlas n 0):
    ∃x∈D.L,inner ℝ x n<0:=by
  by_contra empty
  have side(x:E3)(xl:x∈D.L):0 ≤ inner ℝ x n:=le_of_not_gt (fun h=>empty ⟨x,xl,h⟩)
  obtain ⟨δ,dp,excluded⟩:=D.every_true_central_plane_of_an_unmarked_blowdown_excludes_all_sufficiently_thin_closed_original_lifts_of_its_unit_projected_circle central
  have present:=D.if_a_central_plane_of_a_genuine_unmarked_blowdown_has_empty_negative_side_the_original_surface_has_arbitrarily_thin_closed_lifts_of_its_unit_projected_circle central side δ dp
  obtain ⟨i,p,q⟩:=(present.and (excluded.filter_mono D.finer)).exists
  exact q p

theorem every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(central:IsFlatBlowdownPlane D.atlas n 0):
    ∀t:ℝ,IsFlatBlowdownPlane D.atlas n t:=by
  have reverse:IsFlatBlowdownPlane D.atlas (-n) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas central
  obtain ⟨x,xl,neg⟩:=D.each_true_central_plane_of_every_unmarked_raw_end_limit_has_a_supported_point_on_its_negative_open_side reverse
  exact D.a_single_actual_support_point_on_each_side_of_any_genuine_central_plane_fills_every_real_height_by_true_flat_planes central ⟨x,xl,by simpa only [inner_neg_right,neg_lt_zero] using neg⟩ (D.each_true_central_plane_of_every_unmarked_raw_end_limit_has_a_supported_point_on_its_negative_open_side central)

/-- The support is the whole of space. Each plane meets the same true physical
curvature singular set exactly once, with a uniform inverse Lipschitz bound. -/
theorem every_unmarked_raw_end_limit_fills_space_and_its_one_entire_curvature_column_is_a_proper_bilipschitz_graph_over_all_real_heights
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(central:IsFlatBlowdownPlane D.atlas n 0):
    let h:=fun x:E3=>inner ℝ x n
    D.L=univ ∧ (∀t:ℝ,IsFlatBlowdownPlane D.atlas n t) ∧
    ∃C>0,(∀x∈D.P,∀y∈D.P,dist x y≤C*|h x-h y|) ∧
        IsClosedEmbedding (fun x:D.P=>h x) ∧ IsProperMap (fun x:D.P=>h x) ∧
        ∀t:ℝ,∃!x:E3,x∈D.P ∧ h x=t:=by
  intro h
  have planes:=D.every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane central
  obtain ⟨C,cp,dist,emb,proper,_,_,unique⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core central
  exact ⟨eq_univ_iff_forall.mpr (fun x=>(planes (h x)).2.1 rfl),planes,C,cp,dist,emb,proper,fun t=>unique t (planes t)⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_unmarked_raw_end_limit_fills_space_and_its_one_entire_curvature_column_is_a_proper_bilipschitz_graph_over_all_real_heights
