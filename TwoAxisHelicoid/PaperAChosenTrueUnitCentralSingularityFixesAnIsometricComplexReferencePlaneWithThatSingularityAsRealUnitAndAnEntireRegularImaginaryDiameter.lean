import TwoAxisHelicoid.PaperEveryFirstMergerHasAGenuineUnitSingularityOnEveryCentralPlaneWithBothDesignatedMaterialTracesAndTheEntireOpenPerpendicularStripRegularAwayFromTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Complex coordinates centered at the merger with the selected unit contact as
real direction. These specify every perpendicular radial arm without choosing a
different sheet or surface orientation. -/
theorem a_genuine_first_merger_unit_singularity_selects_an_isometric_complex_reference_coordinate_with_real_unit_at_the_singularity_and_regular_imaginary_axis
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(ws:w∈D.P)(wl:inner ℝ w m=0)(wu:‖w‖=1):
    let J:=concentrationPlaneInclusion flat.1
    let P:=concentrationPlaneProjection flat.1
    ∃e:ℂ,‖e‖=1 ∧ J e=w ∧
      (∀t:ℝ,J ((t:ℂ)*e)=t • w) ∧
      (∀t:ℝ,inner ℝ (J (((t:ℂ)*Complex.I)*e)) w=0) ∧
      (∀z:ℂ,z≠0→|inner ℝ (J z) w|<1→J z∉D.P) ∧
      (∀v:E3,J (P v)=v-inner ℝ v m • m) := by
  intro J P
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  let e:=P w
  have atw:J e=w:=by dsimp only [e];rw [proj,wl,zero_smul,sub_zero]
  have iso(z:ℂ):‖J z‖=‖z‖:=(concentrationPlaneProjection_properties flat.1).2.2.2 z
  have eu:‖e‖=1:=(iso e).symm.trans ((congrArg norm atw).trans wu)
  obtain ⟨_,bound,_⟩:=each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities D flat
  obtain ⟨_,strip⟩:=a_unit_central_singularity_of_minimum_radius_in_a_genuine_first_merger_forces_every_other_nonzero_central_singularity_onto_its_opposite_exterior_ray D flat bound ws wl wu
  refine ⟨e,eu,atw,?_,?_,?_,proj⟩
  · intro t
    change J (t • e)=_
    rw [map_smul,atw]
  · intro t
    rw [←atw]
    have det(u v:ℂ):inner ℝ (J u) (J v)=inner ℝ u v:=(normalReferencePlaneCoordinates flat.1).inner_map_map u v
    rw [det,Complex.inner]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · intro z nz small
    exact strip _ (norm_ne_zero_iff.mp ((iso z).trans_ne (norm_ne_zero_iff.mpr nz))) ((normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property) small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_first_merger_unit_singularity_selects_an_isometric_complex_reference_coordinate_with_real_unit_at_the_singularity_and_regular_imaginary_axis
