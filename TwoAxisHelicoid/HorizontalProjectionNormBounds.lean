import TwoAxisHelicoid.CatenoidCenterFromCriticalProjection

namespace TwoAxisHelicoid
open Matrix
open scoped RealInnerProductSpace

/-- The vertical signed height in physical Euclidean coordinates is
the actual third Cartesian coordinate. -/
theorem cartesian_vertical_physical_inner (Q : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean Q,coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)⟫=Q 2 := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]
  simp [dotProduct,Fin.sum_univ_succ]

/-- A physical point is bounded by its horizontal projection plus
its actual height. No bound on the surface slope is used. -/
theorem horizontal_projection_norm_bound (Q : Fin 3 → ℝ) :
    ‖coordinateToEuclidean Q‖≤
      ‖(normalReferencePlane (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ))).orthogonalProjectionOnto
        (coordinateToEuclidean Q)‖+|Q 2| := by
  let V := coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)
  let X := coordinateToEuclidean Q
  have split : fixedNormalProjection V X+⟪X,V⟫ • V=X := by
    rw [fixedNormalProjection_apply,projectedTangentVelocity]
    abel
  have bound := norm_add_le (fixedNormalProjection V X) (⟪X,V⟫ • V)
  rw [split,norm_smul,Real.norm_eq_abs,
    show ‖V‖=1 from cartesian_vertical_physical_unit,mul_one,
    show ⟪X,V⟫=Q 2 from cartesian_vertical_physical_inner Q] at bound
  rw [←normalReferencePlane_projection cartesian_vertical_physical_unit] at bound
  exact bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.horizontal_projection_norm_bound
