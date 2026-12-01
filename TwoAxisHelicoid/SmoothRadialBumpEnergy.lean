import TwoAxisHelicoid.SmoothRadialBump
import TwoAxisHelicoid.PlanarMetricEnergy

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem smoothRadialBump_metric_gradient
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v,b z z v=inner ℝ z v) (R : ℝ) (z v : ℂ) :
    b z (smoothRadialBumpCoefficient R z • z) v=
      fderiv ℝ (smoothRadialBump R) z v := by
  rw [(smoothRadialBump_hasFDerivAt R z).fderiv]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,gauss,innerSL_apply_apply]

theorem smoothRadialBump_metric_norm_squared
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v,b z z v=inner ℝ z v) (R : ℝ) (z : ℂ) :
    b z (smoothRadialBumpCoefficient R z • z) (smoothRadialBumpCoefficient R z • z)=
      (smoothRadialBumpCoefficient R z)^2*‖z‖^2 := by
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,gauss,real_inner_self_eq_norm_sq]
  ring

theorem smoothRadialBump_support_three {R : ℝ} (positive : 0<R) :
    tsupport (smoothRadialBump R)⊆ball (0:ℂ) (3*R) :=
  (smoothRadialBump_support positive).trans (closedBall_subset_ball (by linarith))

theorem smoothRadialBump_gradient_norm_bound
    {D R : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (positiveR : 0<R) {z : ℂ} (inside : ‖z‖≤3*R) :
    (smoothRadialBumpCoefficient R z)^2*‖z‖^2≤36*D^2/R^2 := by
  have coefficient : |smoothRadialBumpCoefficient R z|≤(2/R^2)*D := by
    rw [smoothRadialBumpCoefficient,abs_mul,abs_of_nonneg (by positivity : 0≤2/R^2)]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  have first := mul_le_mul coefficient inside (norm_nonneg z)
    (by positivity : 0≤(2/R^2)*D)
  have scalar : ((2/R^2)*D)*(3*R)=6*D/R := by field_simp; ring
  rw [scalar] at first
  have squared := (sq_le_sq₀ (by positivity : 0≤|smoothRadialBumpCoefficient R z| *‖z‖)
    (by positivity : 0≤6*D/R)).mpr first
  simpa only [mul_pow,sq_abs,div_pow,show (6:ℝ)^2=36 by norm_num] using squared

theorem smoothRadialBump_actual_energy
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {R : ℝ} (positiveR : 0<R) :
    planarMetricJacobiEnergy b (fun _ => 0) (smoothRadialBump R)=
      ∫ z in ball (0:ℂ) (3*R),
        ((smoothRadialBumpCoefficient R z)^2*‖z‖^2)*metricCartesianAreaDensity b z := by
  unfold planarMetricJacobiEnergy
  rw [coordinate_energy_restrict_support _ _ _ _ measurableSet_ball
    (smoothRadialBump_support_three positiveR)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  dsimp only
  rw [planar_metric_energy_gradient_identity symmetric positive
    (smoothRadialBump_metric_gradient gauss R z),smoothRadialBump_metric_norm_squared gauss]
  ring

/-- Quadratic actual area growth gives a uniform energy bound for the
constructed radial bumps at every scale. -/
theorem smoothRadialBump_uniform_energy_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C D R : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (growth : ∀ r : ℝ,0<r → (∫ z in ball (0:ℂ) r,metricCartesianAreaDensity b z)≤C*r^2)
    (positiveR : 0<R) :
    planarMetricJacobiEnergy b (fun _ => 0) (smoothRadialBump R)≤324*C*D^2 := by
  have densityContinuous := metricCartesianAreaDensity_continuous continuousB
  have integrableDensity : IntegrableOn (metricCartesianAreaDensity b) (ball (0:ℂ) (3*R)) :=
    (densityContinuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) (3*R))).mono_set
      ball_subset_closedBall
  have continuousEnergy : Continuous (fun z : ℂ =>
      (smoothRadialBumpCoefficient R z)^2*‖z‖^2*metricCartesianAreaDensity b z) :=
    (((smoothRadialBumpCoefficient_continuous R).pow 2).mul (continuous_norm.pow 2)).mul densityContinuous
  have integrableEnergy : IntegrableOn (fun z : ℂ =>
      (smoothRadialBumpCoefficient R z)^2*‖z‖^2*metricCartesianAreaDensity b z)
      (ball (0:ℂ) (3*R)) :=
    (continuousEnergy.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) (3*R))).mono_set
      ball_subset_closedBall
  rw [smoothRadialBump_actual_energy symmetric positive gauss positiveR]
  calc
    _ ≤ ∫ z in ball (0:ℂ) (3*R),(36*D^2/R^2)*metricCartesianAreaDensity b z := by
      apply setIntegral_mono_on integrableEnergy (integrableDensity.const_mul _) measurableSet_ball
      intro z hz
      exact mul_le_mul_of_nonneg_right
        (smoothRadialBump_gradient_norm_bound nonnegativeD bound positiveR (mem_ball_zero_iff.mp hz).le)
        (Real.sqrt_nonneg _)
    _ = (36*D^2/R^2)*(∫ z in ball (0:ℂ) (3*R),metricCartesianAreaDensity b z) :=
      integral_const_mul _ _
    _ ≤ (36*D^2/R^2)*(C*(3*R)^2) :=
      mul_le_mul_of_nonneg_left (growth (3*R) (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smoothRadialBump_uniform_energy_bound
