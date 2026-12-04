import TwoAxisHelicoid.PaperCurvatureCoreInPhysicalGaussChart
namespace TwoAxisHelicoid.Paper

/-- Scale-independent curvature and speed bounds in the original Euclidean units. -/
theorem curvature_core_bounds_from_normalized_speed {c a k w n:ℝ}
    (cp:0<c) (ap:0<a) (wn:0≤w) (nn:0≤n) (curv:c*a≤k)
    (low:(1:ℝ)/2≤a*w) (high:a*w≤19) (rad:(1:ℝ)/2≤a*n) :
    c^2/2≤2*k^2*w^2 ∧ c^2/4≤k^2*n^2 ∧ w≤38*n := by
  have first:c/2≤k*w:=by
    have h:=mul_le_mul_of_nonneg_right curv wn
    have h':=mul_le_mul_of_nonneg_left low cp.le
    linarith only [h,h'] 
  have second:c/2≤k*n:=by
    have h:=mul_le_mul_of_nonneg_right curv nn
    have h':=mul_le_mul_of_nonneg_left rad cp.le
    linarith only [h,h']
  have sq1:=pow_le_pow_left₀ (by positivity:0≤c/2) first 2
  have sq2:=pow_le_pow_left₀ (by positivity:0≤c/2) second 2
  refine ⟨by nlinarith only [sq1],by nlinarith only [sq2],?_⟩
  apply le_of_mul_le_mul_left (a:=a) _ ap
  linarith only [high,rad]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_core_bounds_from_normalized_speed
