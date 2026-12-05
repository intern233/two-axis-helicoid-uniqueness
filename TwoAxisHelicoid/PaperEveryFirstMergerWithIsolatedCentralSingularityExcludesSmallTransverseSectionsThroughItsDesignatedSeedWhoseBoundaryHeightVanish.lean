import TwoAxisHelicoid.PaperTheSmallTransverseDiskThroughOneOriginalSeedExtendsAcrossAnyRegularCentralBlowdownAnnulusToAWholeLargerMaterialDisk
import TwoAxisHelicoid.PaperAContinuousTransverseProjectionSectionContainingTheDesignatedFirstMergerSeedCannotCoverALargerThanUnitPhysicalProjectionDisk
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Small transverse disks through the designated seed with uniformly vanishing boundary
height are incompatible with an isolated central singularity of the same first merger. -/
theorem an_isolated_central_singularity_of_a_first_merger_excludes_every_small_transverse_material_disk_through_its_seed_with_vanishing_boundary_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0)(isolated:D.P⊆{(0:E3)}){r:ℝ}(rp:0<r)(ro:r<1)
    (f:ℕ→ℂ→s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (p:s.carrier)=>a i • X p
    let P:=concentrationPlaneProjection flat.1
    (∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (f i) (closedBall 0 r) ∧ D.marks.point i∈f i '' ball 0 r ∧
      ∀z∈closedBall (0:ℂ) r,P (Z i (f i z))=z ∧ inner ℝ m (N (X (f i z)))≠0)→
    (∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀z∈closedBall (0:ℂ) r,|inner ℝ m (Z i (f i z))|<ε)→False:=by
  intro X Z P data low
  let J:=concentrationPlaneInclusion flat.1
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  obtain ⟨d,dp,fill⟩:=a_transverse_material_section_on_a_small_disk_extends_from_its_low_boundary_through_the_whole_regular_central_annulus
    s normal D.finer D.atlas D.regular D.hits D.outside flat isolated (R:=2) rp
  have forbid:=a_transverse_projection_section_through_the_designated_first_merger_seed_cannot_cover_the_disk_of_radius_two D.marks normal flat.1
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
  · exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans (ro.trans (by norm_num)))
  · exact (keep z (mem_ball_zero_iff.mp hz).le).trans seed
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_isolated_central_singularity_of_a_first_merger_excludes_every_small_transverse_material_disk_through_its_seed_with_vanishing_boundary_height
