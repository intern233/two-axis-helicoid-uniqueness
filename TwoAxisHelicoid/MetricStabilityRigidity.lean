import TwoAxisHelicoid.MetricSmallEnergyCutoffs

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Function Metric
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem metric_potential_integrable
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    {V f : ℂ → ℝ} (continuousV : Continuous V)
    (continuousF : Continuous f) (compact : HasCompactSupport f) :
    Integrable (fun z => V z*metricCartesianAreaDensity b z*f z^2) := by
  have square : HasCompactSupport (fun z => f z^2) :=
    compact.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have product : HasCompactSupport (fun z => V z*metricCartesianAreaDensity b z*f z^2) :=
    square.mul_left
  have continuousProduct : Continuous (fun z => V z*metricCartesianAreaDensity b z*f z^2) :=
    (continuousV.mul (metricCartesianAreaDensity_continuous continuousB)).mul (continuousF.pow 2)
  exact continuousProduct.integrable_of_hasCompactSupport product

theorem planarMetricJacobiEnergy_split
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    {V f : ℂ → ℝ} (continuousV : Continuous V)
    (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    planarMetricJacobiEnergy b V f=planarMetricJacobiEnergy b (fun _ => 0) f-
      ∫ z,V z*metricCartesianAreaDensity b z*f z^2 := by
  have gradient := coordinate_dirichlet_integrable ![1,Complex.I]
    (planarMetricEnergyCoefficients_continuous continuousB symmetric positive) smooth compact
  have potential := metric_potential_integrable continuousB continuousV smooth.continuous compact
  unfold planarMetricJacobiEnergy coordinateQuadraticEnergy
  simp only [zero_mul,sub_zero]
  rw [←integral_sub gradient potential]
  congr 1
  funext z
  ring

/-- A nonnegative continuous Jacobi potential on a metric plane with
quadratic area growth vanishes at the normal-coordinate center if every
smooth compact test has nonnegative actual Jacobi energy. -/
theorem stable_metric_potential_zero_at_origin
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C : ℝ}
    (growth : ∀ r : ℝ,0<r → (∫ z in ball (0:ℂ) r,metricCartesianAreaDensity b z)≤C*r^2)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegative : ∀ z,0≤V z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤planarMetricJacobiEnergy b V f) : V 0=0 := by
  by_contra nonzero
  have positiveV : 0<V 0 := lt_of_le_of_ne (nonnegative 0) (Ne.symm nonzero)
  let test := smoothRadialBump (1/4)
  have smoothTest : ContDiff ℝ ∞ test := smoothRadialBump_smooth _
  have compactTest : HasCompactSupport test := smoothRadialBump_compact (by norm_num : (0:ℝ)<1/4)
  let mass := ∫ z : ℂ,V z*metricCartesianAreaDensity b z*test z^2
  have continuousMass : Continuous (fun z => V z*metricCartesianAreaDensity b z*test z^2) :=
    (continuousV.mul (metricCartesianAreaDensity_continuous continuousB)).mul (smoothTest.continuous.pow 2)
  have integrableMass := metric_potential_integrable continuousB continuousV smoothTest.continuous compactTest
  have massPositive : 0<mass := by
    apply integral_pos_of_integrable_nonneg_nonzero continuousMass integrableMass
      (fun z => mul_nonneg (mul_nonneg (nonnegative z) (Real.sqrt_nonneg _)) (sq_nonneg _))
      (x := 0)
    have one : test 0=1 := smoothRadialBump_one (by norm_num) (by simp)
    rw [one,one_pow,mul_one]
    have densityPositive : 0<metricCartesianAreaDensity b 0 :=
      Real.sqrt_pos.mpr (planarMetricDeterminant_positive symmetric positive 0)
    exact (mul_pos positiveV densityPositive).ne'
  obtain ⟨f,smooth,compact,_bounds,one,smallEnergy⟩ :=
    exists_metric_smooth_cutoff_small_energy continuousB symmetric positive gauss growth massPositive
  have comparison (z : ℂ) :
      V z*metricCartesianAreaDensity b z*test z^2≤V z*metricCartesianAreaDensity b z*f z^2 := by
    have weight : 0≤V z*metricCartesianAreaDensity b z :=
      mul_nonneg (nonnegative z) (Real.sqrt_nonneg _)
    by_cases zero : test z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg weight (sq_nonneg _)
    · have inside := smoothRadialBump_support (by norm_num : (0:ℝ)<1/4) (subset_closure zero)
      have near : ‖z‖≤1 := by
        rw [mem_closedBall,dist_zero_right] at inside
        linarith
      rw [one z near,one_pow,mul_one]
      have bounds := smoothRadialBump_bounds (1/4) z
      have square : test z^2≤1 := by
        change (smoothRadialBump (1/4) z)^2≤1
        nlinarith [bounds.1,bounds.2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left square weight
  have lower := integral_mono integrableMass
    (metric_potential_integrable continuousB continuousV smooth.continuous compact) comparison
  have energy := stable f smooth compact
  rw [planarMetricJacobiEnergy_split continuousB symmetric positive continuousV
    (smooth.of_le (by simp)) compact] at energy
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_metric_potential_zero_at_origin
