import TwoAxisHelicoid.AllComplexLatticePeriods
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric InnerProductSpace

/-- The actual complex coordinate differential has zero integral on every finite
piecewise C¹ closed path in a harmonic disk, including its imaginary (flux)
period. The coefficient is computed by differentiating the given spatial map. -/
theorem harmonic_disk_all_directional_complex_periods_zero {Z:ℂ→E3}
    (harm:∀ z∈ball (0:ℂ) 1,HarmonicAt Z z)
    (T:E3→L[ℝ]ℝ) (w:ℂ) (γ:PiecewiseComplexPath (ball (0:ℂ) 1) w w) :
    γ.integral (scalarComplexCoefficient (T ∘ Z)) = 0 := by
  have analytic : AnalyticOnNhd ℂ (scalarComplexCoefficient (T ∘ Z)) (ball (0:ℂ) 1) :=
    fun z hz => scalarComplexCoefficient_analyticAt ((harm z hz).comp_CLM T)
  obtain ⟨F,hF⟩ := analytic.differentiableOn.isExactOn_ball
  rw [γ.integral_eq_primitive_sub analytic.continuousOn hF,sub_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_disk_all_directional_complex_periods_zero
