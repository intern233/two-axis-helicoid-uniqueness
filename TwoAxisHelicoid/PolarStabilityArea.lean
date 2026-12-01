import TwoAxisHelicoid.PolarRadialEnergy
import TwoAxisHelicoid.RadialCutoffIntegralLimit
import TwoAxisHelicoid.RadialSquaredCutoffArea
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem polarCartesian_parameter_periodic (r : ℝ) :
    Function.Periodic (fun θ => polarCartesian (polarParameterCLM (r,θ))) (2*Real.pi) := by
  intro θ
  simp only [polarCartesian,polarParameterCLM_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,mul_one,
    zero_add,polarUnitDirection_periodic θ]

theorem polarPotentialIntegral_eq_twice_second_length
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V : ℂ → ℝ}
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {r : ℝ} (positive : 0<r) :
    polarPotentialIntegral b V r=
      2*polarLength (radialPartial (radialPartial (signedPolarDensity b))) r := by
  have periodic : Function.Periodic (fun θ =>
      V (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ)))
      (2*Real.pi) := by
    intro θ
    dsimp only
    have point := polarCartesian_parameter_periodic r θ
    have density := signedPolarDensity_angular_periodic b r θ
    dsimp only at point density
    rw [point,density]
  have shift := periodic.intervalIntegral_add_eq 0 (-Real.pi)
  have integralSame : polarPotentialIntegral b V r=
      ∫ θ in (0:ℝ)..2*Real.pi,
        V (polarCartesian (polarParameterCLM (r,θ)))*signedPolarDensity b (polarParameterCLM (r,θ)) := by
    simpa only [polarPotentialIntegral,zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] using shift.symm
  rw [integralSame]
  calc
    _ = ∫ θ in (0:ℝ)..2*Real.pi,
        2*radialPartial (radialPartial (signedPolarDensity b)) (polarParameterCLM (r,θ)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact jacobi _ (by simpa using positive)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl

/-- Genuine compact C1 test functions and dominated convergence derive
the squared radial stability inequality. The Jacobi identity is an
explicit auxiliary hypothesis, discharged for actual Hadamard metrics
in the geometric application. -/
theorem planar_stability_squared_radial_integral
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤planarMetricJacobiEnergy b V f)
    {R : ℝ} (positiveR : 0<R) :
    0≤∫ r in (0:ℝ)..R,
      (4/R^2)*(1-r/R)^2*polarLength (signedPolarDensity b) r-
        2*(1-r/R)^4*polarLength (radialPartial (radialPartial (signedPolarDensity b))) r := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have positiveε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have vanishes : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have smoothJ := signedPolarDensity_smooth smoothB positive
  have smoothL := polarLength_smooth smoothJ
  have smoothL₂ := polarLength_smooth (radialPartial_smooth (radialPartial_smooth smoothJ))
  have limit := regularizedRadialEnergy_tendsto positiveε vanishes positiveR
    smoothL.continuous smoothL₂.continuous
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  apply Filter.Eventually.of_forall
  intro n
  have cutoffStable := planar_metric_stability_extends_to_c1 smoothB.continuous symmetric positive
    continuousV stable (regularizedRadialCutoff_c1 R (positiveε n))
    (regularizedRadialCutoff_compact positiveR)
  rw [planar_metric_radial_energy_polar smoothB symmetric positive gauss origin
    continuousV positiveR (positiveε n)] at cutoffStable
  have integralSame : (∫ r in (0:ℝ)..R,
      (radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2*polarLength (signedPolarDensity b) r-
        (regularizedRadialCutoff R (ε n) (r:ℂ))^2*polarPotentialIntegral b V r)=
      regularizedRadialEnergy R (ε n) (polarLength (signedPolarDensity b))
        (polarLength (radialPartial (radialPartial (signedPolarDensity b)))) := by
    unfold regularizedRadialEnergy
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le positiveR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [polarPotentialIntegral_eq_twice_second_length jacobi hr.1]
    ring
  rw [integralSame] at cutoffStable
  exact cutoffStable

theorem signedPolarLength_nonnegative
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {r : ℝ} (nonnegative : 0≤r) :
    0≤polarLength (signedPolarDensity b) r := by
  apply intervalIntegral.integral_nonneg_of_forall (by positivity : (0:ℝ)≤2*Real.pi)
  intro θ
  change 0≤(polarParameterCLM (r,θ)).re*Real.sqrt _
  have realPart : (polarParameterCLM (r,θ)).re=r := by simp
  rw [realPart]
  exact mul_nonneg nonnegative (Real.sqrt_nonneg _)

/-- Actual coordinate stability plus the geometric Jacobi equation
imply quadratic area growth, with no abstract radial cutoff premise. -/
theorem planar_stability_polar_area_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤planarMetricJacobiEnergy b V f)
    {R : ℝ} (positiveR : 0<R) :
    (∫ r in (0:ℝ)..R,polarLength (signedPolarDensity b) r)≤(16*Real.pi/5)*R^2 := by
  have data := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  exact radial_squared_cutoff_area_bound positiveR data.1 data.2.1 data.2.2.1
    data.2.2.2.1 data.2.2.2.2 (fun _ hr => signedPolarLength_nonnegative b hr)
    (planar_stability_squared_radial_integral smoothB symmetric positive gauss origin
      continuousV jacobi stable (by positivity : 0<2*R))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_stability_polar_area_bound
