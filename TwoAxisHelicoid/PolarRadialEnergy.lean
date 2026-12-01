import TwoAxisHelicoid.RadialMetricEnergy
import TwoAxisHelicoid.PolarWeightedArea

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

def polarPotentialIntegral (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi,
    V (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ))

/-- Full polar-coordinate formula for the genuine Jacobi energy of the
constructed radial cutoff. Both the gradient and volume factors were
derived from the metric; no radial energy formula is a hypothesis. -/
theorem planar_metric_radial_energy_polar
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    {R ε : ℝ} (positiveR : 0<R) (positiveε : 0<ε) :
    planarMetricJacobiEnergy b V (regularizedRadialCutoff R ε)=
      ∫ r in (0:ℝ)..R,
        (radialCutoffGradientCoefficient R ε (r:ℂ)*r)^2*polarLength (signedPolarDensity b) r-
          (regularizedRadialCutoff R ε (r:ℂ))^2*polarPotentialIntegral b V r := by
  have continuousCoefficient := radialCutoffGradientCoefficient_continuous R positiveε
  have continuousCutoff := (regularizedRadialCutoff_c1 R positiveε).continuous
  have continuousWeight : Continuous (fun z : ℂ =>
      (radialCutoffGradientCoefficient R ε z)^2*‖z‖^2-V z*(regularizedRadialCutoff R ε z)^2) :=
    ((continuousCoefficient.pow 2).mul (continuous_norm.pow 2)).sub
      (continuousV.mul (continuousCutoff.pow 2))
  rw [planar_metric_radial_energy_disk symmetric positive gauss V positiveR positiveε,
    weighted_metric_disk_area_polar smoothB.continuous symmetric gauss origin
      continuousWeight positiveR.le]
  apply intervalIntegral.integral_congr
  intro r hr
  have nonnegativeR : 0≤r := by
    rw [uIcc_of_le positiveR.le] at hr
    exact hr.1
  have sameNorm (θ : ℝ) : ‖polarCartesian (polarParameterCLM (r,θ))‖=‖(r:ℂ)‖ := by
    rw [polarCartesian_parameter_norm nonnegativeR,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg nonnegativeR]
  have coefficient (θ : ℝ) := radialCutoffGradientCoefficient_eq_of_norm (sameNorm θ) R ε
  have cutoff (θ : ℝ) := regularizedRadialCutoff_eq_of_norm (sameNorm θ) R ε
  have parameterContinuous : Continuous (fun θ : ℝ => polarParameterCLM (r,θ)) :=
    polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id)
  have densityContinuous : Continuous (fun θ : ℝ => signedPolarDensity b (polarParameterCLM (r,θ))) :=
    (signedPolarDensity_smooth smoothB positive).continuous.comp parameterContinuous
  have potentialContinuous : Continuous (fun θ : ℝ =>
      V (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ))) :=
    ((continuousV.comp polarCartesian_smooth.continuous).comp parameterContinuous).mul densityContinuous
  dsimp only
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi,
        (radialCutoffGradientCoefficient R ε (r:ℂ)*r)^2*signedPolarDensity b (polarParameterCLM (r,θ))-
          (regularizedRadialCutoff R ε (r:ℂ))^2*
            (V (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ))) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [coefficient,cutoff,polarCartesian_parameter_norm nonnegativeR]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub
        ((densityContinuous.const_mul _).intervalIntegrable _ _)
        ((potentialContinuous.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        ←polarLength_eq_symmetric_integral]
      rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_metric_radial_energy_polar
