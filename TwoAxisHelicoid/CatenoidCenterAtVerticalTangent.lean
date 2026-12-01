import TwoAxisHelicoid.RegularChartPointNormal
import TwoAxisHelicoid.CatenoidEquatorialCriticalPoint
import TwoAxisHelicoid.CatenoidRadialBounds

namespace TwoAxisHelicoid
open Complex Matrix Set

/-- Place a genuine comparison catenoid at any prescribed positive
distance along the horizontal normal to a vertical tangent. Its
constructed foliation parameter is critical at the original surface
point and equals that distance. -/
theorem catenoid_center_at_vertical_tangent {X : ℂ → Fin 3 → ℝ} {z v : ℂ}
    (differentiable : DifferentiableAt ℝ X z)
    (regular : Function.Injective (fderiv ℝ X z)) {t B : ℝ}
    (nonzero : t≠0) (vertical : fderiv ℝ X z v=t • (![0,0,1] : Fin 3 → ℝ))
    (positive : 0<B) :
    ∃ c : Fin 3 → ℝ, c 2=X z 2 ∧ ‖coordinateToEuclidean (X z-c)‖=B ∧
      X z-c∈CatenoidThinCone ∧ catenoidLeafScale (X z-c)=B ∧
      fderiv ℝ (fun w => catenoidLeafScale (X w-c)) z=0 := by
  obtain ⟨N,unit,horizontal,normal⟩ :=
    vertical_tangent_has_horizontal_unit_normal regular nonzero vertical
  let c := X z-B • N
  let Y := fun w => X w-c
  have point : Y z=B • N := sub_sub_cancel (X z) (B • N)
  have height : Y z 2=0 := by
    rw [point]
    change B*N 2=0
    rw [horizontal,mul_zero]
  have unitNorm : ‖coordinateToEuclidean N‖=1 := by
    have squared : ‖coordinateToEuclidean N‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [dotProduct,←sq,coordinateToEuclidean_apply] using unit
    nlinarith [norm_nonneg (coordinateToEuclidean N)]
  have norm : ‖coordinateToEuclidean (Y z)‖=B := by
    rw [point,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos positive,unitNorm,mul_one]
  have radius : catenoidSpatialRadius (Y z)=B := by
    have equal := physical_norm_catenoid_radius (Y z)
    rw [norm,height,zero_pow (by norm_num),add_zero] at equal
    exact (sq_eq_sq₀ (norm_nonneg _) positive.le).mp equal.symm
  have cone : Y z∈CatenoidThinCone := by
    constructor
    · rw [radius]; exact positive
    · rw [height,abs_zero,radius]; positivity
  have level : catenoidLeafScale (Y z)=B := by
    have equation := (catenoidScale_data cone.1 cone.2).2.2.2
    change catenoidLeafScale (Y z)*Real.cosh (Y z 2/catenoidLeafScale (Y z))=
      catenoidSpatialRadius (Y z) at equation
    simpa only [height,zero_div,Real.cosh_zero,mul_one,radius] using equation
  have derivative : fderiv ℝ Y z=fderiv ℝ X z :=
    (differentiable.hasFDerivAt.sub_const c).fderiv
  have tangent (w : ℂ) :
      Y z 0*(fderiv ℝ Y z w) 0+Y z 1*(fderiv ℝ Y z w) 1=0 := by
    have perpendicular := normal w
    have reduced : (fderiv ℝ X z w) 0*N 0+(fderiv ℝ X z w) 1*N 1=0 := by
      simpa [dotProduct,Fin.sum_univ_succ,horizontal] using perpendicular
    rw [point,derivative]
    change (B*N 0)*(fderiv ℝ X z w) 0+(B*N 1)*(fderiv ℝ X z w) 1=0
    linear_combination B*reduced
  refine ⟨c,?_,norm,cone,level,?_⟩
  · change X z 2-B*N 2=X z 2
    rw [horizontal,mul_zero,sub_zero]
  · exact catenoid_equatorial_tangent_is_critical (differentiable.sub_const c) cone height tangent

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_center_at_vertical_tangent
