import TwoAxisHelicoid.PaperEveryPrescribedPolarRayBaseCanBeShiftedToAnyOtherRayWithinOneForwardOrReverseTrueTurnWithAnExactIdentityAtAllLaterParameters
import TwoAxisHelicoid.PaperAllOriginalThinMaterialLiftsOfOneTrueNormalProjectedCircleInheritTheExactSamePositiveCompleteReturnRankAndAcquireAShortActualTurnFromAnyOneRankedBufferedLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology unitInterval RealInnerProductSpace
theorem a_single_uniformly_traversed_ranked_material_circle_with_a_transverse_buffer_controls_a_full_original_low_tube_at_every_ray_of_that_same_circle
    {M:Type*}[TopologicalSpace M](X:M→E3)(N:M→E3){m:E3}(unit:‖m‖=1)(κ:C(unitInterval,M))(w:ℂ)(α e c r d:ℝ)(dp:0<d)(sign:e=1 ∨ e= -1):
    let P:=concentrationPlaneProjection unit
    let H:=fun v=>inner ℝ (X v) m
    (∀t:unitInterval,P (X (κ t))=w+r • orientationRay ((α+e*t.val:ℝ):OrientationCircle) ∧
      |H (κ t)-c|≤4*d ∧ ∀v:M,dist (X v) (X (κ t))≤5*d → 1/2≤|inner ℝ m (N v)|) →
    ∀θ:ℝ,∀x:M,P (X x)=w+r • orientationRay (θ:OrientationCircle) → |H x-c|≤d/4 →
      ∀v:M,dist (X v) (X x)≤d/2 → 1/2≤|inner ℝ m (N v)|:=by
  intro P H data θ x projected thin v near
  obtain ⟨k,kr,eq⟩:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter α θ e sign).1
  let t:unitInterval:=⟨k,⟨kr.1,kr.2.le⟩⟩
  have phase:orientationRay ((α+e*t.val:ℝ):OrientationCircle)=orientationRay (θ:OrientationCircle):=by
    simpa only [add_zero,mul_zero,t] using eq 0
  have same:P (X x)=P (X (κ t)):=by rw [projected,(data t).1,phase]
  let J:=concentrationPlaneInclusion unit
  have ident(y:E3):J (P y)=y-inner ℝ y m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto y)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have sp(y:M):J (P (X y))+H y • m=X y:=by rw [ident];change X y-H y • m+H y • m=_;abel
  have gap:dist (X x) (X (κ t))=|H x-H (κ t)|:=by
    calc
      _=dist (J (P (X x))+H x • m) (J (P (X (κ t)))+H (κ t) • m):=by rw [sp,sp]
      _=_:=by rw [same,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one]
  have h:=dist_triangle (X v) (X x) (X (κ t))
  rw [gap] at h
  apply (data t).2.2
  have tri:=abs_sub_le (H x) c (H (κ t))
  rw [abs_sub_comm c] at tri
  linarith only [near,h,tri,thin,(data t).2.1,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_uniformly_traversed_ranked_material_circle_with_a_transverse_buffer_controls_a_full_original_low_tube_at_every_ray_of_that_same_circle
