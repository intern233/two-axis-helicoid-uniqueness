import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import TwoAxisHelicoid.ActualNullDifferentialRegularity

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- The normal derivative of an actual normalized Weierstrass immersion
is computed from the complex derivative of its Gauss function. -/
theorem actual_finite_gauss_normal_derivative {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ g U)
    (derivative : ∀ z ∈ U, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    {z : ℂ} (hz : z ∈ U) (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖ =
      2*‖deriv g z‖*‖v‖/(1+normSq (g z)) := by
  let S := coordinateToEuclidean ∘ finiteGaussNormal
  have normal : euclideanUnitChartNormal X =ᶠ[𝓝 z] S ∘ g := by
    filter_upwards [openU.mem_nhds hz] with w hw
    rw [euclidean_chart_normal_eq_unitCross, (derivative w hw).fderiv,
      finiteGaussTriple_oriented_unit_normal _ one_ne_zero]
    rfl
  have dg := ((analytic z hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have dn := ((finite_gauss_normal_differentiable (g z)).hasFDerivAt.comp z dg).congr_of_eventuallyEq normal
  rw [dn.fderiv]
  change ‖fderiv ℝ S (g z) (v*deriv g z)‖ = _
  rw [finite_gauss_normal_derivative_norm, norm_mul]
  ring

/-- The geometric curvature-one normalization is exactly a nonzero
first-jet condition on the actual holomorphic Gauss function. -/
theorem actual_finite_gauss_curvature_one_iff {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ g U)
    (derivative : ∀ z ∈ U, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    {z : ℂ} (hz : z ∈ U) :
    (∀ v : ℂ, ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖ =
      ‖coordinateToEuclidean (fderiv ℝ X z v)‖) ↔
      4*‖deriv g z‖ = (1+normSq (g z))^2 := by
  have positive : 0<1+normSq (g z) := by linarith [normSq_nonneg (g z)]
  have identity (v : ℂ) :
      ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖ = 2*‖deriv g z‖*‖v‖/(1+normSq (g z)) :=
    actual_finite_gauss_normal_derivative openU analytic derivative hz v
  constructor
  · intro normal
    have one := normal 1
    rw [identity, (derivative z hz).fderiv, finite_gauss_differential_speed, norm_one,
      mul_one, mul_one] at one
    have h := (div_eq_iff positive.ne').mp one
    nlinarith only [h]
  · intro equation v
    rw [identity, (derivative z hz).fderiv, finite_gauss_differential_speed]
    apply (div_eq_iff positive.ne').mpr
    nlinarith only [congrArg (fun t : ℝ => t*‖v‖) equation]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_normal_derivative
#print axioms TwoAxisHelicoid.actual_finite_gauss_curvature_one_iff
