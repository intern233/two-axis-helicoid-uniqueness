import TwoAxisHelicoid.PaperTheCompleteOrderedTruePolarTurnGapArrayYieldsThePreciseCMOtherHalfOrderedSheetsOnTheActualRadianRectangleWithItsCorrectSignedVerticalCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
def signedTrueColumnCartesianFrame {m:E3}(unit:‖m‖=1)(e:ℝ)(x:E3):Fin 3→ℝ:=
  ![(concentrationPlaneProjection unit x).re,(concentrationPlaneProjection unit x).im,-e*inner ℝ x m]
theorem the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map
    {m:E3}(unit:‖m‖=1){e:ℝ}(sg:e=1 ∨ e= -1):
    let P:=concentrationPlaneProjection unit
    let J:=concentrationPlaneInclusion unit
    let W:=signedTrueColumnCartesianFrame unit e
    (∀x:E3,J (P x)+inner ℝ x m • m=x) ∧
    (∀x:E3,‖coordinateToEuclidean (W x)‖=‖x‖) ∧
    (∀x z:E3,∀r φ:ℝ,P x=P z+r • orientationRay ((φ/(2*Real.pi):ℝ):OrientationCircle) →
      W (x-z)=otherHalfBandMap (r,φ,-e*(inner ℝ x m-inner ℝ z m))) ∧
    ∀x z:E3,∀r θ:ℝ,0≤r → P x=P z+r • orientationRay (θ:OrientationCircle) →
      dist x z≤r+|inner ℝ x m-inner ℝ z m|:=by
  intro P J W
  have ident(x:E3):J (P x)=x-inner ℝ x m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto x)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have dec(x:E3):J (P x)+inner ℝ x m • m=x:=by rw [ident];abel
  refine ⟨dec,?_,?_,?_⟩
  · intro x
    have sec:=EuclideanSpace.real_norm_sq_eq (coordinateToEuclidean (W x))
    rw [Fin.sum_univ_three] at sec
    change ‖coordinateToEuclidean (W x)‖^2=(P x).re^2+(P x).im^2+(-e*inner ℝ x m)^2 at sec
    have pyth:=norm_sub_sq_real x (inner ℝ x m • m)
    rw [←ident,(concentrationPlaneProjection_properties unit).2.2.2,real_inner_smul_right,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs] at pyth
    have cpl:=Complex.sq_norm (P x)
    rw [Complex.normSq_apply] at cpl
    rcases sg with eq|eq <;> rw [eq] at sec <;> nlinarith only [sec,pyth,cpl,norm_nonneg (coordinateToEuclidean (W x)),norm_nonneg x]
  · intro x z r φ hp
    have pr:P (x-z)=r • (Circle.exp φ:ℂ):=by
      rw [P.map_sub,hp,add_sub_cancel_left]
      congr 1
      have ray(t:ℝ):orientationRay (t:OrientationCircle)=(Circle.exp (2*Real.pi*t):ℂ):=by simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
      rw [ray];congr 2;field_simp
    change ![(P (x-z)).re,(P (x-z)).im,-e*inner ℝ (x-z) m]=_
    rw [pr,inner_sub_left]
    simp [otherHalfBandMap,Circle.coe_exp,Complex.real_smul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  · intro x z r θ rp hp
    have proj:P (x-z)=r • orientationRay (θ:OrientationCircle):=by rw [P.map_sub,hp,add_sub_cancel_left]
    rw [dist_eq_norm,←dec (x-z)]
    apply (norm_add_le _ _).trans
    rw [(concentrationPlaneProjection_properties unit).2.2.2,proj,norm_smul,norm_smul,orientationRay_norm,unit,mul_one,mul_one,Real.norm_of_nonneg rp,Real.norm_eq_abs,inner_sub_left]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map
