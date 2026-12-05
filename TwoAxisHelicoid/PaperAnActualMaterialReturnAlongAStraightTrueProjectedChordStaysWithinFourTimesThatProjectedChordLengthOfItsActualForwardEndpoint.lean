import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialTrackWhoseTruePlaneProjectionHasUniformSpeedHasPhysicalSpeedAtMostFourTimesItsProjectedSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem every_point_on_a_continuous_transverse_material_return_along_a_straight_true_projected_segment_lies_within_four_times_its_projected_length_of_its_initial_material_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1){q e:s.carrier}(δ:Path q e)(z:ℂ):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    (∀t:unitInterval,P (X (δ t))=P (X q)+t.val • (z-P (X q))) →
    (∀t:unitInterval,1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (δ t))))|) →
    ∀t:unitInterval,dist (X (δ t)) (X q)≤4*dist z (P (X q)):=by
  intro X P proj angle
  have speed(u t:unitInterval):dist (P (X (δ u))) (P (X (δ t)))≤dist z (P (X q))*dist u t:=by
    rw [proj,proj,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←dist_eq_norm]
    change |u.val-t.val| *dist z (P (X q))≤dist z (P (X q))*|u.val-t.val|
    rw [mul_comm]
  have velocity:=a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed s normal ap unit δ.toContinuousMap speed angle
  intro t
  have dt:dist t 0≤1:=by change |t.val-0|≤1;rw [sub_zero,abs_of_nonneg t.property.1];exact t.property.2
  have cap:=velocity t 0
  change dist (X (δ t)) (X (δ 0))≤4*dist z (P (X q))*dist t 0 at cap
  rw [δ.source] at cap
  exact cap.trans (mul_le_of_le_one_right (by positivity) dt)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_point_on_a_continuous_transverse_material_return_along_a_straight_true_projected_segment_lies_within_four_times_its_projected_length_of_its_initial_material_point
