import TwoAxisHelicoid.PolarAreaDensity
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.PolarDisk

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

/-- Cartesian area integrated over a genuine disk equals the integral
of the actual angular length density. The coefficient field satisfies
the radial Gauss identity; no area formula is assumed. -/
theorem metric_disk_area_eq_integral_polar_length
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v) {R : ℝ} (nonnegative : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R,metricCartesianAreaDensity b z)=
      ∫ r in (0:ℝ)..R,polarLength (signedPolarDensity b) r := by
  have integrableDensity : IntegrableOn (metricCartesianAreaDensity b)
      (Metric.ball (0:ℂ) R) :=
    ((metricCartesianAreaDensity_continuous continuousB).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) R)).mono_set Metric.ball_subset_closedBall
  rw [DifferentialGeometry.Analysis.integral_ball_zero_eq_integral_circle integrableDensity,
    intervalIntegral.integral_of_le nonnegative,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change r • (∫ θ in Ioo (-Real.pi) Real.pi,metricCartesianAreaDensity b (circleMap 0 r θ))=
    polarLength (signedPolarDensity b) r
  rw [polarLength_eq_symmetric_integral,intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi≤Real.pi),integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [signedPolarDensity_eq_radial_area symmetric gauss origin]
  have point : polarCartesian (polarParameterCLM (r,θ))=circleMap 0 r θ := by
    simp [polarCartesian,polarParameterCLM_apply,polarUnitDirection,circleMap,Complex.real_smul]
  rw [point]
  simp only [polarParameterCLM_apply,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,smul_eq_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.metric_disk_area_eq_integral_polar_length
