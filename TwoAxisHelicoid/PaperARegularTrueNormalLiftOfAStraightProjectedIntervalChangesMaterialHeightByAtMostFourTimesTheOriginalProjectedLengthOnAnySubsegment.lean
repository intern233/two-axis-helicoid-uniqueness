import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialTrackWhoseTruePlaneProjectionHasUniformSpeedHasPhysicalSpeedAtMostFourTimesItsProjectedSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem every_original_transverse_material_height_track_above_a_straight_interval_in_a_true_normal_plane_changes_height_by_at_most_four_times_the_projected_length
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){x y:E3}(same:inner ℝ x n=inner ℝ y n)(h:C(unitInterval,ℝ)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let A:=fun t:unitInterval=>x+t.val • (y-x)
    (∀t,A t+h t • n∈range X) →
    (∀t p,X p=A t+h t • n → 1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position p)))|) →
    ∀t k:unitInterval,|h t-h k|≤4*dist x y*dist t k:=by
  intro X A hit dot
  choose G track using hit
  have ac:Continuous A:=continuous_const.add (continuous_subtype_val.smul continuous_const)
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have gc:Continuous G:=emb.isEmbedding.continuous_iff.mpr ((ac.add (h.continuous.smul continuous_const)).congr fun t=>(track t).symm)
  let P:=concentrationPlaneProjection unit
  have project(t:unitInterval):P (X (G t))=P x+t.val • P (y-x):=by
    rw [track];change P (x+t.val • (y-x)+h t • n)=_
    have kill:P (h t • n)=0:=by rw [map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero]
    rw [map_add,kill,add_zero,map_add,map_smul]
  have speed(t k:unitInterval):dist (P (X (G t))) (P (X (G k)))≤dist x y*dist t k:=by
    rw [project,project,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]
    change |t.val-k.val| * ‖P (y-x)‖≤dist x y*|t.val-k.val|
    rw [mul_comm (dist x y)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((concentrationPlaneProjection_properties unit).2.2.1 _).trans_eq ((dist_eq_norm y x).symm.trans (dist_comm _ _))
  have bounds:=a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed s normal ap unit ⟨G,gc⟩ speed (fun t=>dot t _ (track t))
  have hgt(t:unitInterval):inner ℝ (X (G t)) n=inner ℝ x n+h t:=by
    rw [track];change inner ℝ (x+t.val • (y-x)+h t • n) n=_
    have zn:inner ℝ (y-x) n=0:=by rw [inner_sub_left,same,sub_self]
    rw [inner_add_left,inner_add_left,real_inner_smul_left,zn,mul_zero,add_zero,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  intro t k
  have short:=abs_real_inner_le_norm (X (G t)-X (G k)) n
  rw [inner_sub_left,hgt,hgt,add_sub_add_left_eq_sub,unit,mul_one,←dist_eq_norm] at short
  exact short.trans (bounds t k)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_transverse_material_height_track_above_a_straight_interval_in_a_true_normal_plane_changes_height_by_at_most_four_times_the_projected_length
