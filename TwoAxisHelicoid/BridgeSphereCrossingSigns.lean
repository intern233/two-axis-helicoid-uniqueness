import TwoAxisHelicoid.JordanBridgeSphereExclusion

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap

theorem horizontal_bridge_tube_axial_lower {M : Type*}
    {Y : M → Fin 3 → ℝ} {q : M} {B r : ℝ} (positiveB : 0≤B)
    (inside : q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) r) :
    -r<Y q 0 := by
  obtain ⟨t,ht,close⟩ := inside
  have coordinate := PiLp.dist_apply_le (coordinateToEuclidean (Y q))
    (lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
      (coordinateToEuclidean (horizontalBridgeCenter B)) t) (0 : Fin 3)
  have bound : |Y q 0-t*(5*B/2)|<r := by
    simpa [Real.dist_eq,lineMap_apply_module,coordinateToEuclidean_apply,
      horizontalBridgeCenter] using coordinate.trans_lt close
  have nonnegative : 0≤t*(5*B/2) := mul_nonneg ht.1 (by positivity)
  have lower := (abs_lt.mp bound).1
  linarith

/-- On the first sphere, the actual narrow forward tube lies
strictly inside the second sphere. The sign is derived from the
Cartesian distance equations and the tube coordinate bounds. -/
theorem bridge_tube_first_sphere_inside_second {M : Type*}
    {Y : M → Fin 3 → ℝ} {q : M} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B) (thin : |Y q 2|≤r/200)
    (first : ‖coordinateToEuclidean (Y q)‖=B)
    (tube : q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r)) :
    ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖<2*B := by
  have bp : 0<B := by linarith
  have axialLower := horizontal_bridge_tube_axial_lower bp.le tube
  have transverse := horizontal_bridge_tube_transverse_bound tube
  have side : |Y q 1|≤B/4 := by linarith
  have height : |Y q 2|≤B/100 := by linarith
  have sideSq : (Y q 1)^2≤B^2/16 := by
    have square := (sq_le_sq₀ (abs_nonneg (Y q 1)) (by positivity : 0≤B/4)).mpr side
    nlinarith [sq_abs (Y q 1)]
  have heightSq : (Y q 2)^2≤B^2/10000 := by
    have square := (sq_le_sq₀ (abs_nonneg (Y q 2)) (by positivity : 0≤B/100)).mpr height
    nlinarith [sq_abs (Y q 2)]
  have firstSq := bridge_cartesian_norm_sq (Y q)
  rw [first] at firstSq
  have axial : 13*B/20<Y q 0 := by
    by_contra notGreater
    have upper : Y q 0≤13*B/20 := le_of_not_gt notGreater
    have bound : |Y q 0|≤13*B/20 := abs_le.mpr ⟨by linarith,upper⟩
    have square := (sq_le_sq₀ (abs_nonneg (Y q 0))
      (by positivity : 0≤13*B/20)).mpr bound
    have axialSq : (Y q 0)^2≤169*B^2/400 := by nlinarith [sq_abs (Y q 0)]
    nlinarith [sq_pos_of_pos bp]
  have secondSq := bridge_cartesian_norm_sq (Y q-horizontalBridgeCenter B)
  change ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖^2=
    (Y q 0-5*B/2)^2+(Y q 1-0)^2+(Y q 2-0)^2 at secondSq
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0≤2*B)).mp
  have product : 0<B*(Y q 0-13*B/20) := mul_pos bp (sub_pos.mpr axial)
  nlinarith

/-- The thickened backward half-space is strictly outside the
second sphere. This estimate requires no thinness assumption. -/
theorem bridge_halfspace_outside_second {P : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B) (left : P 0<4*r) :
    2*B<‖coordinateToEuclidean (P-horizontalBridgeCenter B)‖ := by
  have bound := bridge_coordinate_abs_le_norm (P-horizontalBridgeCenter B) 0
  change |P 0-5*B/2|≤_ at bound
  have sign := neg_le_abs (P 0-5*B/2)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.bridge_tube_first_sphere_inside_second
#print axioms TwoAxisHelicoid.bridge_halfspace_outside_second
