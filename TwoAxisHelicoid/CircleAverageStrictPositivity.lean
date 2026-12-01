import Mathlib.MeasureTheory.Integral.CircleAverage

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric Real MeasureTheory

/-- A continuous nonnegative function on a circle has positive average
if it is positive at one actual point of that circle. -/
theorem circle_average_pos_of_boundary_positive_somewhere
    {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (continuousF : ContinuousOn f (sphere c |r|))
    (nonnegative : ∀ z∈sphere c |r|,0≤f z)
    (positive : ∃ z∈sphere c |r|,0<f z) :
    0<circleAverage f c r := by
  have circleMem (θ : ℝ) : circleMap c r θ∈sphere c |r| := by
    rw [←range_circleMap]
    exact mem_range_self _
  have continuousParameter : Continuous (fun θ => f (circleMap c r θ)) :=
    continuousF.comp_continuous (continuous_circleMap c r) circleMem
  obtain ⟨z,hz,positiveZ⟩ := positive
  rw [←image_circleMap_Ioc c r] at hz
  obtain ⟨θ,theta,equal⟩ := hz
  have integralPositive := intervalIntegral.integral_pos Real.two_pi_pos
    continuousParameter.continuousOn
    (fun t _ => nonnegative _ (circleMem t))
    ⟨θ,Ioc_subset_Icc_self theta,by simpa only [equal] using positiveZ⟩
  unfold circleAverage
  exact mul_pos (inv_pos.mpr Real.two_pi_pos) integralPositive

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.circle_average_pos_of_boundary_positive_somewhere
