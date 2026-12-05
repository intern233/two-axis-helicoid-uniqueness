import TwoAxisHelicoid.PaperAllOriginalComparableCylindersHaveFixedRelativeProjectionDisksOfVanishingSlope
import TwoAxisHelicoid.PaperLargeComparableEquatorialCylindersContainOnlyTransversePointsOfTheMaterialProjection
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component
    {m:E3}(mu:‖m‖=1)(v:E3):
    ‖concentrationPlaneProjection mu v‖=‖fixedNormalProjection m v‖ ∧
    concentrationPlaneProjection mu (fixedNormalProjection m v)=concentrationPlaneProjection mu v:=by
  constructor
  · let E:=normalReferencePlaneCoordinates mu
    change ‖E.symm ((normalReferencePlane m).orthogonalProjectionOnto v)‖=_
    rw [E.symm.norm_map]
    change ‖(((normalReferencePlane m).orthogonalProjectionOnto v:normalReferencePlane m):E3)‖=_
    rw [normalReferencePlane_projection mu]
  · rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,
      (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
/-- All distant sheets with height at most their projected radius admit
uniform local inverse sections in the same complex projection coordinates. -/
theorem distant_low_physical_seeds_have_uniform_complex_projection_disks_with_arbitrarily_small_height_error
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    :
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let h:=fun p=>inner ℝ m (X p)
    let U:Set s.carrier:={q|inner ℝ m (N q)≠0}
    IsOpen U ∧ IsLocalHomeomorphOn P U ∧ (∃R>0,∀q:s.carrier,R≤‖P q‖→|h q|≤‖P q‖→q∈U) ∧
    ∀η>0,∃R>0,∀q:s.carrier,R≤‖P q‖→|h q|≤‖P q‖→
      ∃F:ℂ→s.carrier,F 0=q ∧ ContinuousOn F (ball 0 (‖P q‖/32)) ∧
        ∀v∈ball (0:ℂ) (‖P q‖/32),P (F v)=v+P q ∧ |h (F v)-h q|≤η*‖v‖:=by
  intro X P h U
  have pr:=concentrationPlaneProjection_properties mu
  let e:=concentrationPlaneInclusion mu
  have ni(q:s.carrier):‖fixedNormalProjection m (X q)‖=‖P q‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu _).1.symm
  obtain ⟨op,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  obtain ⟨B,bp,reg⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨op,loc,⟨B,bp,?_⟩,?_⟩
  · intro q large low
    exact reg ‖P q‖ large q (by rw [ni];linarith [norm_nonneg (P q)]) (by rw [ni];linarith [norm_nonneg (P q)]) low
  intro η ep
  obtain ⟨R,rp,all⟩:=all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope s N nc unit orth mu tilt η ep
  refine ⟨R,rp,?_⟩
  intro q far low
  have non:=norm_nonneg (P q)
  obtain ⟨F,id,fc,proj⟩:=all ‖P q‖ far q (by rw [ni];linarith) (by rw [ni];linarith) (by simpa only [h,real_inner_comm _ m] using low)
  have small(v:ℂ)(hv:v∈ball (0:ℂ) (‖P q‖/32)):e v∈ball (0:E3) (‖P q‖/32):=mem_ball_zero_iff.mpr ((pr.2.2.2 v).trans_lt (mem_ball_zero_iff.mp hv))
  refine ⟨F ∘ e,by simpa only [Function.comp_apply,map_zero] using id,fc.comp e.continuous.continuousOn (fun _=>small _),?_⟩
  intro v hv
  have tang:inner ℝ (e v) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu v).property)
  obtain ⟨eq,err⟩:=proj _ (small v hv) tang
  have pe:=congrArg (concentrationPlaneProjection mu) eq
  change concentrationPlaneProjection mu (fixedNormalProjection m (X (F (e v))-X q))=concentrationPlaneProjection mu (e v) at pe
  rw [(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu _).2,map_sub,pr.1] at pe
  refine ⟨sub_eq_iff_eq_add.mp pe,?_⟩
  change |inner ℝ m (X (F (e v)))-inner ℝ m (X q)|≤η*‖v‖
  rw [←inner_sub_right]
  simpa only [e,pr.2.2.2] using err
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distant_low_physical_seeds_have_uniform_complex_projection_disks_with_arbitrarily_small_height_error
