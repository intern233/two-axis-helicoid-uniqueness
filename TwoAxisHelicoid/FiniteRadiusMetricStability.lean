import TwoAxisHelicoid.MetricStabilityRigidity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Metric Function
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

/-- The finite averaged cutoff is supported in an explicitly bounded
disk; it can therefore be used with local stability. -/
theorem metricAveragedCutoff_support (n : ℕ) :
    tsupport (metricAveragedCutoff n)⊆closedBall (0:ℂ) (2*(4:ℝ)^n) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra outside
  have zero (i : Fin n) : smoothRadialBump ((4:ℝ)^i.1) z=0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp ?_ |>.self_of_nhds
    intro member
    apply outside
    apply closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) i.2.le)
        (by norm_num : (0:ℝ)≤2))
    exact smoothRadialBump_support (by positivity : 0<(4:ℝ)^i.1) member
  apply hz
  simp only [metricAveragedCutoff,zero,mul_zero,Finset.sum_const_zero]

/-- One radial test only needs the area bound at its own outer radius. -/
theorem smoothRadialBump_energy_of_area_at_scale
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C D R : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (growth : (∫ z in ball (0:ℂ) (3*R),metricCartesianAreaDensity b z)≤C*(3*R)^2)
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
      mul_le_mul_of_nonneg_left growth (by positivity)
    _ = _ := by field_simp; ring

/-- Finitely many actual disk-area estimates give a quantitative local
Dirichlet-energy bound, without an all-radii growth assumption. -/
theorem metricAveragedCutoff_finite_energy_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    {n : ℕ} (positiveN : 0<n)
    (growth : ∀ i : Fin n,
      (∫ z in ball (0:ℂ) (3*(4:ℝ)^i.1),metricCartesianAreaDensity b z)≤C*(3*(4:ℝ)^i.1)^2) :
    planarMetricJacobiEnergy b (fun _ => 0) (metricAveragedCutoff n)≤324*C*D^2/(n:ℝ) := by
  have np : (n:ℝ)≠0 := by exact_mod_cast positiveN.ne'
  rw [metricAveragedCutoff_energy continuousB symmetric positive]
  have each (i : Fin n) := smoothRadialBump_energy_of_area_at_scale continuousB symmetric
    positive gauss nonnegativeD bound (growth i) (by positivity : 0<(4:ℝ)^i.1)
  calc
    _ ≤ ∑ _i : Fin n,(1/(n:ℝ))^2*(324*C*D^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- Local stability bounds the actual potential mass near the center
by `O(1/n)`, using only finitely many area bounds and tests inside an
explicit radius. This is the finite-radius form of the capacity argument. -/
theorem local_stable_metric_potential_mass_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    {n : ℕ} (positiveN : 0<n)
    (growth : ∀ i : Fin n,
      (∫ z in ball (0:ℂ) (3*(4:ℝ)^i.1),metricCartesianAreaDensity b z)≤C*(3*(4:ℝ)^i.1)^2)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegative : ∀ z,0≤V z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆closedBall (0:ℂ) (2*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy b V f) :
    (∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
      324*C*D^2/(n:ℝ) := by
  let f := metricAveragedCutoff n
  have smooth := (metricAveragedCutoff_regular n).1
  have compact := (metricAveragedCutoff_regular n).2
  have testCompact := smoothRadialBump_compact (by norm_num : (0:ℝ)<1/4)
  have comparison (z : ℂ) :
      V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2≤
        V z*metricCartesianAreaDensity b z*f z^2 := by
    have weight : 0≤V z*metricCartesianAreaDensity b z :=
      mul_nonneg (nonnegative z) (Real.sqrt_nonneg _)
    by_cases zero : smoothRadialBump (1/4) z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg weight (sq_nonneg _)
    · have inside := smoothRadialBump_support (by norm_num : (0:ℝ)<1/4) (subset_closure zero)
      have near : ‖z‖≤1 := by
        rw [mem_closedBall,dist_zero_right] at inside
        linarith
      rw [show f z=1 from metricAveragedCutoff_one positiveN near,one_pow,mul_one]
      have bounds := smoothRadialBump_bounds (1/4) z
      have square : (smoothRadialBump (1/4) z)^2≤1 := by nlinarith [bounds.1,bounds.2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left square weight
  have lower := integral_mono
    (metric_potential_integrable continuousB continuousV (smoothRadialBump_smooth _).continuous testCompact)
    (metric_potential_integrable continuousB continuousV smooth.continuous compact) comparison
  have energy := stable f smooth compact (metricAveragedCutoff_support n)
  rw [planarMetricJacobiEnergy_split continuousB symmetric positive continuousV
    (smooth.of_le (by simp)) compact] at energy
  have upper := metricAveragedCutoff_finite_energy_bound continuousB symmetric positive gauss
    nonnegativeD bound positiveN growth
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_stable_metric_potential_mass_bound
