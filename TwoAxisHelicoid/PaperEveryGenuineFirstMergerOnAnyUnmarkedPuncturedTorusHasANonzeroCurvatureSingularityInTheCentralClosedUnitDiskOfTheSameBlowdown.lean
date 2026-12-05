import TwoAxisHelicoid.PaperEveryFirstMergerSeedHasItsOwnActualPlanarHarmonicDiskAndTransverseSmallMaterialSectionsRelativeToEveryCentralPlane
import TwoAxisHelicoid.PaperTheSmallTransverseDiskThroughOneOriginalSeedExtendsAcrossAnyRegularCentralBlowdownAnnulusToAWholeLargerMaterialDisk
import TwoAxisHelicoid.PaperNoOriginalTransverseSectionOfAnyFixedRadiusStrictlyGreaterThanTheMergerThresholdCanContainTheSameDesignatedFirstMergerSeed
import TwoAxisHelicoid.PaperAUniformFiniteBoundOnTheCentralSingularFiberMakesAnyUpperBoundOnTheRadiusOfItsClosestNonzeroPointAnAttainedBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The specified first-merger sequence already has a nonzero genuine curvature singularity on every actual central plane at physical radius at most the merger threshold. -/
theorem every_genuine_first_merger_of_an_unmarked_surface_has_a_nonzero_curvature_singularity_in_the_closed_unit_disk_of_every_central_plane_of_that_same_blowdown
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    ∃x∈D.P,x≠0 ∧ inner ℝ x m=0 ∧ ‖x‖≤1 := by
  classical
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨r,rp,ro,f,data,low⟩:=every_actual_first_merger_has_a_uniform_transverse_central_material_disk_through_its_designated_seed_for_each_central_plane D normal flat
  apply a_central_plane_with_at_most_two_nonzero_singular_points_and_a_singularity_inside_every_larger_cutoff_has_one_in_the_closed_unit_disk
    (every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat)
  intro R wide
  by_contra no
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i (p:s.carrier)=>a i • X p
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  obtain ⟨d,dp,fill⟩:=a_transverse_material_section_on_a_small_disk_extends_if_the_punctured_central_plane_is_regular_only_up_to_the_target_radius
    s normal D.finer D.atlas D.regular D.hits D.outside flat rp (R:=R) (by
      intro z nz bd bad
      apply (no ⟨J z,bad,?_,?_,?_⟩)
      · intro eq
        exact nz (((concentrationPlaneProjection_properties flat.1).1 z).symm.trans ((congrArg P eq).trans (map_zero P)))
      · exact (normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
      · exact ((concentrationPlaneProjection_properties flat.1).2.2.2 z).le.trans bd)
  have forbid:=a_transverse_projection_section_through_the_designated_first_merger_seed_cannot_cover_any_fixed_disk_of_radius_strictly_greater_than_one D.marks normal flat.1 wide
  obtain ⟨i,ext,⟨cf,⟨z,hz,seed⟩,graph⟩,small,deny⟩:=(fill.and (data.and ((low d dp).and (D.finer forbid)))).exists
  -- The annular extension must preserve the material point on the original central disk.
  obtain ⟨F,cF,keep,gF⟩:=ext (f i) (cf.mono (fun _ h=>mem_closedBall_zero_iff.mpr h))
    (fun w hw=>graph w (mem_closedBall_zero_iff.mpr hw)) (by
      intro w ew
      have room:w∈closedBall 0 r:=mem_closedBall_zero_iff.mpr ew.le
      let v:=Z i (f i w)
      refine ⟨inner ℝ m v,small w room,?_⟩
      have p:P v=w:=(graph w room).1
      change v=J w+inner ℝ m v • m
      rw [←p,proj,real_inner_comm m v,sub_add_cancel])
  apply deny
  refine ⟨F,cF.mono (fun _ h=>(mem_ball_zero_iff.mp h).le),fun w hw=>gF w (mem_ball_zero_iff.mp hw).le,z,?_,?_⟩
  · exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans (ro.trans wide))
  · exact (keep z (mem_ball_zero_iff.mp hz).le).trans seed
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_first_merger_of_an_unmarked_surface_has_a_nonzero_curvature_singularity_in_the_closed_unit_disk_of_every_central_plane_of_that_same_blowdown
