import TwoAxisHelicoid.PhysicalBridgeInterior

namespace TwoAxisHelicoid
open Set Metric AffineMap

/-- The actual tube around a segment from the origin to a backward
center lies in the corresponding thickened backward half-space. -/
theorem backward_segment_tube_coordinate_bound {M : Type*}
    {Y : M → Fin 3 → ℝ} {z : Fin 3 → ℝ} {r : ℝ} (backward : z 0≤0)
    {q : M} (tube : q∈physicalSegmentTube Y 0 z r) : Y q 0<r := by
  obtain ⟨t,ht,close⟩ := tube
  have coordinate := PiLp.dist_apply_le (coordinateToEuclidean (Y q))
    (lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ)) (coordinateToEuclidean z) t) (0 : Fin 3)
  have bound : |Y q 0-t*z 0|<r := by
    simpa [Real.dist_eq,lineMap_apply_module,coordinateToEuclidean_apply] using
      coordinate.trans_lt close
  have sign : t*z 0≤0 := mul_nonpos_of_nonneg_of_nonpos ht.1 backward
  have upper := (abs_lt.mp bound).2
  linarith

/-- An actual ball whose center has the stated margin remains in
the backward half-space. This uses the physical Euclidean distance. -/
theorem backward_ball_coordinate_bound {P z : Fin 3 → ℝ} {R b : ℝ}
    (margin : z 0+R≤b) (inside : ‖coordinateToEuclidean (P-z)‖<R) : P 0<b := by
  have coordinate := PiLp.dist_apply_le (coordinateToEuclidean P) (coordinateToEuclidean z) (0 : Fin 3)
  have bound : |P 0-z 0|<R := by
    have distance : dist (coordinateToEuclidean P) (coordinateToEuclidean z)<R := by
      rw [dist_eq_norm,←map_sub]
      exact inside
    simpa only [coordinateToEuclidean_apply,Real.dist_eq] using coordinate.trans_lt distance
  have upper := (abs_lt.mp bound).2
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.backward_segment_tube_coordinate_bound
#print axioms TwoAxisHelicoid.backward_ball_coordinate_bound
