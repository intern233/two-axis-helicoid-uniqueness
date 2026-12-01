import TwoAxisHelicoid.CatenoidCenterAtVerticalTangent
import TwoAxisHelicoid.NongraphProjectionCriticalPoint

namespace TwoAxisHelicoid
open Complex Set
open scoped RealInnerProductSpace

/-- The fixed Cartesian vertical direction is a unit vector for the
actual Euclidean metric. -/
theorem cartesian_vertical_physical_unit :
    ‖coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)‖=1 := by
  have squared : ‖coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_succ]
  nlinarith [norm_nonneg (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ))]

/-- A critical actual horizontal projection places the comparison
catenoid without supplying a tangent normal or a critical catenoid
level as separate input. -/
theorem critical_horizontal_projection_has_catenoid_center
    {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (differentiable : DifferentiableAt ℝ X z)
    (regular : Function.Injective (fderiv ℝ X z))
    (critical : ¬Function.Injective
      ((normalReferencePlane (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp (fderiv ℝ X z))))
    {B : ℝ} (positive : 0<B) :
    ∃ c : Fin 3 → ℝ, c 2=X z 2 ∧ ‖coordinateToEuclidean (X z-c)‖=B ∧
      X z-c∈CatenoidThinCone ∧ catenoidLeafScale (X z-c)=B ∧
      fderiv ℝ (fun w => catenoidLeafScale (X w-c)) z=0 := by
  obtain ⟨v,_,t,nonzero,vertical⟩ := noninjective_projection_vertical_tangent
    cartesian_vertical_physical_unit (surfaceCartesianEquiv.symm.injective.comp regular) critical
  have actual : fderiv ℝ X z v=t • (![0,0,1] : Fin 3 → ℝ) := by
    have equal := congrArg surfaceCartesianEquiv vertical
    simpa only [ContinuousLinearMap.comp_apply,map_smul,surfaceCartesian_toEuclidean] using equal
  exact catenoid_center_at_vertical_tangent differentiable regular nonzero actual positive

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.critical_horizontal_projection_has_catenoid_center
