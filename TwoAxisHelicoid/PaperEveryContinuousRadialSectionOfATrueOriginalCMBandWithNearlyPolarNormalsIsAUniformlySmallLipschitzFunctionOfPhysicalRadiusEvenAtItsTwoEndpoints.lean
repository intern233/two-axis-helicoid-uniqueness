import TwoAxisHelicoid.PaperNormalsCloseToEitherPoleGiveAnArbitrarilySmallTrueHeightChordSlopeAgainstTheActualPlaneProjectionAtEveryMaterialCenterAndAlongEveryLiftedRay
import TwoAxisHelicoid.PaperTheSignedTrueColumnBandFrameIsAnActualGlobalOrthogonalSpatialIsometryAndItsPhysicalBandFibersRecoverBothOriginalProjectionAndCartesianHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem any_continuous_radial_colding_minicozzi_band_section_made_of_genuine_original_material_with_nearly_polar_normals_has_height_lipschitz_constant_at_most_four_times_the_normal_error
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){e:ℝ}(sg:e=1 ∨ e= -1)(z:E3)(φ:ℝ){δ:ℝ}(dp:0<δ)(ds:δ≤1/4)
    {L U:ℝ}(u:ℝ→ℝ)(cont:ContinuousOn u (Icc L U)):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Y:=fun q:s.carrier=>signedTrueColumnCartesianFrame unit e (X q-z)
    (∀r∈Icc L U,∃q:s.carrier,Y q=otherHalfBandMap (r,φ,u r) ∧
      (‖N (coordinateToEuclidean (s.position q))-m‖≤δ ∨ ‖N (coordinateToEuclidean (s.position q))+m‖≤δ)) →
    ∀v∈Icc L U,∀w∈Icc L U,|u v-u w|≤(4*δ)*|v-w|:=by
  classical
  intro X Y pick v hv w hw
  let r:=fun t:unitInterval=>(1-t.val)*v+t.val*w
  have rc:Continuous r:=by dsimp [r];fun_prop
  have dom(t:unitInterval):r t∈Icc L U:=by
    have nn:0≤1-t.val:=sub_nonneg.mpr t.property.2
    constructor
    · change L≤(1-t.val)*v+t.val*w;nlinarith only [mul_le_mul_of_nonneg_left hv.1 nn,mul_le_mul_of_nonneg_left hw.1 t.property.1]
    · change (1-t.val)*v+t.val*w≤U;nlinarith only [mul_le_mul_of_nonneg_left hv.2 nn,mul_le_mul_of_nonneg_left hw.2 t.property.1]
  choose q eq normals using fun t:unitInterval=>pick (r t) (dom t)
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let ray:=orientationRay ((φ/(2*Real.pi):ℝ):OrientationCircle)
  have body(t:unitInterval):P (X (q t))=P z+r t • ray ∧ -e*(inner ℝ (X (q t)) m-inner ℝ z m)=u (r t) ∧ X (q t)=(z+J (r t • ray))+(-e*u (r t)) • m:=by
    have h:=a_point_of_the_true_colding_minicozzi_band_has_exact_original_polar_projection_height_and_distance_to_its_ambient_plane_foot unit sg z (X (q t)) (r t) φ (u (r t)) (eq t)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have cX:IsEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  have uc:Continuous (fun t=>u (r t)):=cont.comp_continuous rc dom
  have cq:Continuous q:=by
    apply cX.isInducing.continuous_iff.mpr
    change Continuous (fun t=>X (q t))
    exact ((continuous_const.add (J.continuous.comp (rc.smul continuous_const))).add ((continuous_const.mul uc).smul continuous_const)).congr (fun t=>(body t).2.2.symm)
  let track:C(unitInterval,s.carrier):=⟨q,cq⟩
  have rdiff(b f:unitInterval):r b-r f=(b.val-f.val)*(w-v):=by dsimp only [r];ring
  have sp(b f:unitInterval):dist (P (X (track b))) (P (X (track f)))≤|v-w| * dist b f:=by
    change dist (P (X (q b))) (P (X (q f)))≤_
    rw [(body b).1,(body f).1,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,orientationRay_norm,mul_one,Real.norm_eq_abs,rdiff,abs_mul,abs_sub_comm w v]
    change |b.val-f.val| * |v-w|≤|v-w| * |b.val-f.val|
    rw [mul_comm]
  have slope:=any_actual_continuous_track_with_nearly_polar_normals_and_lipschitz_true_projection_has_proportionally_small_true_height_oscillation s normal ap unit dp ds track |v-w| normals sp 0 1
  have h0:= (body 0).2.1
  have h1:= (body 1).2.1
  have r0:r 0=v:=by simp [r]
  have r1:r 1=w:=by simp [r]
  rw [r0] at h0
  rw [r1] at h1
  change |inner ℝ (X (q 0)) m-inner ℝ (X (q 1)) m|≤4*δ*|v-w| * dist (0:unitInterval) 1 at slope
  rw [show dist (0:unitInterval) 1=1 by change |(0:ℝ)-1|=1;norm_num,mul_one] at slope
  rw [←h0,←h1,←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_neg,show |e|=1 by rcases sg with se|se <;> simp [se],one_mul]
  exact slope
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_continuous_radial_colding_minicozzi_band_section_made_of_genuine_original_material_with_nearly_polar_normals_has_height_lipschitz_constant_at_most_four_times_the_normal_error
