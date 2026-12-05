import TwoAxisHelicoid.PaperInEveryRawBlowdownOfEveryOriginalUnmarkedPuncturedTorusOneSideOfEachCentralPlaneHasNoncentralFlatHeightsWithUniqueSingularitiesArbitrarilyNearTheCentralHeight
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights
import TwoAxisHelicoid.PaperTheCompleteSetOfPhysicalCurvatureSingularHeightsInEveryGenuineNormalOrientationOfAnUnmarkedBlowdownIsClosed
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Any positive occupied height fills the entire positive ray. At each strictly positive
flat level the height interval is crossed by the original surfaces near its genuine singularity. -/
theorem a_single_positive_supported_height_on_a_blowdown_with_flat_supported_heights_fills_the_whole_positive_ray
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(central:IsFlatBlowdownPlane D.atlas n 0)
    (flat:∀x∈D.L,IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {x:E3}(xl:x∈D.L)(xp:0< inner ℝ x n):
    ∀t:ℝ,0<t → IsFlatBlowdownPlane D.atlas n t:=by
  obtain ⟨core,_⟩:=paper_has_positive_curvature s
  obtain ⟨image,uniq⟩:=in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin central
  let F:Set ℝ:={t:ℝ|IsFlatBlowdownPlane D.atlas n t}
  have cl:IsClosed F:=by
    change IsClosed {t:ℝ|IsFlatBlowdownPlane D.atlas n t}
    rw [image]
    exact the_whole_singular_height_image_is_closed_in_any_genuine_flat_normal_orientation s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside central D.origin
  let J:=Ioi (0:ℝ)
  let B:Set J:=Subtype.val ⁻¹' F
  have op:IsOpen B:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t ft
    obtain ⟨p,⟨ps,ph⟩,_⟩:=uniq t.val (ne_of_gt t.property) ft
    have pn:p≠0:=by intro e;rw [e,inner_zero_left] at ph;exact t.property.ne' ph.symm
    obtain ⟨δ,dp,_,interval⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s D.atlas.positive D.shrinks D.outside pn (D.singular p ps) n central.1 (R:=1) zero_lt_one
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (show t.val-δ<t.val by linarith) (show t.val<t.val+δ by linarith))] with u hu
    change t.val-δ<u.val ∧ u.val<t.val+δ at hu
    obtain ⟨y,yl,_,yh⟩:=interval (u.val-t.val) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    change inner ℝ (y-p) n=u.val-t.val at yh
    rw [inner_sub_left,ph] at yh
    have lev:inner ℝ y n=u.val:=by linarith only [yh]
    change IsFlatBlowdownPlane D.atlas n u.val
    rw [←lev]
    exact flat y yl
  have connected : IsPreconnected J:=isPreconnected_Ioi
  let _ : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp connected
  have all:B=univ:=(show IsClopen B from ⟨cl.preimage continuous_subtype_val,op⟩).eq_univ ⟨⟨_,xp⟩,flat x xl⟩
  intro t tp
  exact show (⟨t,tp⟩:J)∈B from all.symm ▸ mem_univ _
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_single_positive_supported_height_on_a_blowdown_with_flat_supported_heights_fills_the_whole_positive_ray
