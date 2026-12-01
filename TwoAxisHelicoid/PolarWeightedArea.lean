import TwoAxisHelicoid.PolarDiskArea

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open scoped TwoAxisHelicoid.PlateauOperators

theorem polarCartesian_parameter_circle (r θ : ℝ) :
    polarCartesian (polarParameterCLM (r,θ))=circleMap 0 r θ := by
  simp [polarCartesian,polarParameterCLM_apply,polarUnitDirection,circleMap,Complex.real_smul]

theorem polarCartesian_parameter_norm {r : ℝ} (nonnegative : 0≤r) (θ : ℝ) :
    ‖polarCartesian (polarParameterCLM (r,θ))‖=r := by
  simp [polarCartesian,polarParameterCLM_apply,abs_of_nonneg nonnegative]

/-- Change of variables for a continuous integrand against the actual
metric area element on a disk. -/
theorem weighted_metric_disk_area_polar
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {F : ℂ → ℝ} (continuousF : Continuous F) {R : ℝ} (nonnegative : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R,F z*metricCartesianAreaDensity b z)=
      ∫ r in (0:ℝ)..R,∫ θ in (-Real.pi)..Real.pi,
        F (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ)) := by
  have integrableDensity : IntegrableOn (fun z => F z*metricCartesianAreaDensity b z)
      (Metric.ball (0:ℂ) R) :=
    ((continuousF.mul (metricCartesianAreaDensity_continuous continuousB)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) R)).mono_set Metric.ball_subset_closedBall
  rw [DifferentialGeometry.Analysis.integral_ball_zero_eq_integral_circle integrableDensity,
    intervalIntegral.integral_of_le nonnegative,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi),
    integral_Ioc_eq_integral_Ioo,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [signedPolarDensity_eq_radial_area symmetric gauss origin,polarCartesian_parameter_circle]
  simp only [polarParameterCLM_apply,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,smul_eq_mul]
  ring

/-- Radial integration against the genuine metric area element. -/
theorem radial_weighted_metric_disk_area
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {φ : ℝ → ℝ} (continuousφ : Continuous φ) {R : ℝ} (nonnegative : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R,φ ‖z‖*metricCartesianAreaDensity b z)=
      ∫ r in (0:ℝ)..R,φ r*polarLength (signedPolarDensity b) r := by
  have continuousWeight : Continuous (fun z : ℂ => φ ‖z‖) := continuousφ.comp continuous_norm
  rw [weighted_metric_disk_area_polar continuousB symmetric gauss origin
    continuousWeight nonnegative]
  apply intervalIntegral.integral_congr
  intro r hr
  have nonnegativeR : 0≤r := by
    rw [uIcc_of_le nonnegative] at hr
    exact hr.1
  simp_rw [polarCartesian_parameter_norm nonnegativeR]
  rw [intervalIntegral.integral_const_mul,← polarLength_eq_symmetric_integral]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_weighted_metric_disk_area
