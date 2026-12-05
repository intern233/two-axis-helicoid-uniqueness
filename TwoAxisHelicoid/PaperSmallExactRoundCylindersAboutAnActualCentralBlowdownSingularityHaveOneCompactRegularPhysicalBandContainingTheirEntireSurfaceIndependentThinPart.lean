import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem FirstMergerRawBlowdown.each_smaller_central_circle_around_its_genuine_unit_contact_has_a_fixed_compact_regular_physical_band
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(ws:w∈D.P)(level:inner ℝ w m=0)
    {r:ℝ}(rp:0<r)(small:r<‖w‖):
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    ∃C:Set E3,∃δ>0,IsCompact C ∧ (∀x∈C,x∉D.P) ∧
      (∀z:ℂ,‖z‖=r→inner ℝ (w+J z) m=0 ∧ w+J z∉D.P) ∧
      ∀x:E3,‖P x-P w‖=r→|inner ℝ x m|<δ→x∈C:=by
  intro P J
  let K:=(fun z:ℂ=>w+J z) '' sphere (0:ℂ) r
  have ck:IsCompact K:=(isCompact_sphere (0:ℂ) r).image (continuous_const.add J.continuous)
  have base(z:ℂ)(zr:‖z‖=r):inner ℝ (w+J z) m=0 ∧ w+J z∉D.P:=by
    have ort:inner ℝ (J z) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) z).property
    have lev:inner ℝ (w+J z) m=0:=by rw [inner_add_left,level,ort,zero_add]
    refine ⟨lev,?_⟩
    intro bad
    have distw:dist (w+J z) w=r:=by rw [dist_eq_norm,add_sub_cancel_left,(concentrationPlaneProjection_properties flat.1).2.2.2,zr]
    have ne:w≠w+J z:=(dist_pos.mp (distw.trans_gt rp)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat ws bad level lev ne
    have cap:segment ℝ w (w+J z)⊆closedBall w r:=(convex_closedBall _ _).segment_subset (mem_closedBall_self rp.le) (mem_closedBall.mpr distw.le)
    have bnd:=mem_closedBall.mp (cap seg)
    rw [dist_zero_left] at bnd
    exact small.not_ge bnd
  obtain ⟨δ,dp,good⟩:=ck.exists_cthickening_subset_open D.pClosed.isOpen_compl (show K⊆D.Pᶜ by rintro x ⟨z,zr,rfl⟩;exact (base z (mem_sphere_zero_iff_norm.mp zr)).2)
  refine ⟨cthickening δ K,δ,dp,ck.cthickening,fun _ hx=>good hx,base,?_⟩
  intro x rad thin
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  have bK:w+J (P x-P w)∈K:=mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr rad)
  apply mem_cthickening_of_dist_le _ _ δ _ bK
  have id:x-(w+J (P x-P w))=inner ℝ x m • m:=by rw [map_sub,proj,proj,level,zero_smul];abel
  rw [dist_eq_norm,id,norm_smul,Real.norm_eq_abs,flat.1,mul_one]
  exact thin.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.each_smaller_central_circle_around_its_genuine_unit_contact_has_a_fixed_compact_regular_physical_band
