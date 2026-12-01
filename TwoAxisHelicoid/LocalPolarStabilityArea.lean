import TwoAxisHelicoid.PolarStabilityArea
import TwoAxisHelicoid.CoordinateLocalStability
import TwoAxisHelicoid.PolarDiskArea

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem polarPotentialIntegral_eq_twice_second_length_at_radius
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V : ℂ → ℝ}
    (r : ℝ)
    (jacobi : ∀ z : ℂ,z.re=r → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z) :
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
      exact jacobi _ (by simp)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl

/-- Genuine compact C1 test functions and dominated convergence derive
the squared radial stability inequality. The Jacobi identity is an
explicit auxiliary hypothesis, discharged for actual Hadamard metrics
in the geometric application. -/
theorem planar_local_stability_squared_radial_integral
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    {R S : ℝ} (positiveR : 0<R) (margin : R<S)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤R → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆Metric.ball (0:ℂ) S → 0≤planarMetricJacobiEnergy b V f) :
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
  have cutoffStable : 0≤planarMetricJacobiEnergy b V (regularizedRadialCutoff R (ε n)) :=
    coordinate_local_stability_extends_to_c1 ![1,I]
      (planarMetricEnergyCoefficients_continuous smoothB.continuous symmetric positive)
      (continuousV.mul (metricCartesianAreaDensity_continuous smoothB.continuous))
      Metric.isOpen_ball stable (regularizedRadialCutoff_c1 R (positiveε n))
      (regularizedRadialCutoff_compact positiveR)
      ((regularizedRadialCutoff_support positiveR).trans (Metric.closedBall_subset_ball margin))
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
    rw [polarPotentialIntegral_eq_twice_second_length_at_radius r
      (fun z hz => jacobi z (by simpa only [hz] using hr.1) (by simpa only [hz] using hr.2))]
    ring
  rw [integralSame] at cutoffStable
  exact cutoffStable

/-- Local Jacobi stability on a slightly larger disk gives a genuine
quadratic area bound on the inner disk. No stability outside that disk
is assumed. -/
theorem planar_local_stability_disk_area_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    {R S : ℝ} (positiveR : 0<R) (margin : 2*R<S)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤2*R → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆Metric.ball (0:ℂ) S → 0≤planarMetricJacobiEnergy b V f) :
    (∫ z in Metric.ball (0:ℂ) R,metricCartesianAreaDensity b z)≤(16*Real.pi/5)*R^2 := by
  rw [metric_disk_area_eq_integral_polar_length smoothB.continuous symmetric gauss origin positiveR.le]
  have data := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  exact radial_squared_cutoff_area_bound positiveR data.1 data.2.1 data.2.2.1
    data.2.2.2.1 data.2.2.2.2 (fun _ hr => signedPolarLength_nonnegative b hr)
    (planar_local_stability_squared_radial_integral smoothB symmetric positive gauss origin
      continuousV (by positivity : 0<2*R) margin jacobi stable)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_local_stability_disk_area_bound
