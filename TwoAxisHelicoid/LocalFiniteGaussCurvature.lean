import TwoAxisHelicoid.LocalMinimalCurvatureTransport
import TwoAxisHelicoid.ActualFiniteGaussCurvature

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Exact physical curvature in a local normalized finite Gauss
parametrization, computed from the actual derivatives on an open set. -/
theorem local_actual_finite_gauss_curvature {X : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ G U)
    (derivative : ∀ z∈U, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    {z : ℂ} (inside : z∈U) :
    chartCurvatureScale X z=4*‖deriv G z‖/(1+normSq (G z))^2 := by
  obtain ⟨smooth,_,regular⟩ := actual_finite_gauss_primitive_regular openU analytic derivative
  have geometric := local_minimal_normal_derivative_length openU
    (fun w hw => ⟨(smooth w hw).contDiffAt,(regular w hw).1⟩) inside (regular z inside).2 1
  rw [actual_finite_gauss_normal_derivative openU analytic derivative inside,
    (derivative z inside).fderiv,finite_gauss_differential_speed,norm_one,mul_one,mul_one] at geometric
  have positive : 0<1+normSq (G z) := by linarith [normSq_nonneg (G z)]
  apply (eq_div_iff (pow_ne_zero 2 positive.ne')).mpr
  have cleared := (div_eq_iff positive.ne').mp geometric
  nlinarith only [cleared]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_actual_finite_gauss_curvature
