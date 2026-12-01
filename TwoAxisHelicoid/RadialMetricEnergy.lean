import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.RadialCutoffMetricControl

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory Metric
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem radialCutoffGradientCoefficient_continuous (R : ℝ) {ε : ℝ}
    (positiveε : 0<ε) : Continuous (radialCutoffGradientCoefficient R ε) := by
  have continuousRadius := (regularizedRadius_smooth positiveε).continuous
  exact ((continuous_const.mul ((continuous_const.sub (continuousRadius.div_const R)).max
    continuous_const)).div_const R).div continuousRadius
      (fun z => (regularizedRadius_positive positiveε z).ne')

/-- The regularized cutoff has support strictly inside the radius-R
ball, even after taking topological closure of the nonzero set. -/
theorem regularizedRadialCutoff_support_inside_ball {R ε : ℝ}
    (positiveR : 0<R) (positiveε : 0<ε) :
    tsupport (regularizedRadialCutoff R ε)⊆ball (0:ℂ) R := by
  have supportSublevel : tsupport (regularizedRadialCutoff R ε)⊆
      {z : ℂ | regularizedRadius ε z≤R} := by
    apply closure_minimal _ (isClosed_le (regularizedRadius_smooth positiveε).continuous continuous_const)
    intro z hz
    by_contra outside
    have rhoGreater : R<regularizedRadius ε z := lt_of_not_ge outside
    have ratio : 1≤regularizedRadius ε z/R := (le_div_iff₀ positiveR).mpr (by simpa using rhoGreater.le)
    have zero : regularizedRadialCutoff R ε z=0 := by
      simp only [regularizedRadialCutoff,squaredPositivePart,max_eq_right (by linarith :
        1-regularizedRadius ε z/R≤0),zero_pow (by decide : 2≠0)]
    exact hz zero
  intro z hz
  have bound := supportSublevel hz
  have positiveRadius := regularizedRadius_positive positiveε z
  have squared : (regularizedRadius ε z)^2=‖z‖^2+ε^2 := Real.sq_sqrt (by positivity)
  rw [mem_ball,dist_zero_right]
  change regularizedRadius ε z≤R at bound
  nlinarith [sq_pos_of_pos positiveε,norm_nonneg z]

theorem radialCutoffGradientCoefficient_eq_of_norm {z w : ℂ} (same : ‖z‖=‖w‖)
    (R ε : ℝ) : radialCutoffGradientCoefficient R ε z=radialCutoffGradientCoefficient R ε w := by
  simp only [radialCutoffGradientCoefficient,regularizedRadius,same]

theorem regularizedRadialCutoff_eq_of_norm {z w : ℂ} (same : ‖z‖=‖w‖)
    (R ε : ℝ) : regularizedRadialCutoff R ε z=regularizedRadialCutoff R ε w := by
  simp only [regularizedRadialCutoff,regularizedRadius,same]

/-- The actual coordinate Jacobi form of the regularized radial cutoff
is expressed by its actual gradient norm and metric area density. -/
theorem planar_metric_radial_energy_disk
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (V : ℂ → ℝ) {R ε : ℝ} (positiveR : 0<R) (positiveε : 0<ε) :
    planarMetricJacobiEnergy b V (regularizedRadialCutoff R ε)=
      ∫ z in ball (0:ℂ) R,
        ((radialCutoffGradientCoefficient R ε z)^2*‖z‖^2-
          V z*(regularizedRadialCutoff R ε z)^2)*metricCartesianAreaDensity b z := by
  unfold planarMetricJacobiEnergy
  rw [coordinate_energy_restrict_support _ _ _ _ measurableSet_ball
    (regularizedRadialCutoff_support_inside_ball positiveR positiveε)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  dsimp only
  rw [planar_metric_energy_gradient_identity symmetric positive
    (regularizedRadialCutoff_metric_gradient gauss R positiveε z),
    regularizedRadialCutoff_metric_norm_squared gauss]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_metric_radial_energy_disk
