import TwoAxisHelicoid.LocalPolarStabilityArea

/-!
Quadratic area growth for weighted-stable metrics in Gauss coordinates.

The stability inequality is assumed for the weighted potential `c * V`,
while the actual radial Jacobi identity `V * J = 2 * ∂ᵣ² J` keeps the
unweighted potential `V` (for the exponential pullback of a minimal
surface, `V = |A|² = -2K`). For `c ≥ 1/2` (Colding--Minicozzi
`δ`-stability with `δ = 1 - c ≤ 1/2`) the area of metric disks grows at
most like `4πR²`. Nothing is assumed about the surface beyond these
hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

theorem polarPotentialIntegral_const_mul (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ)
    (c r : ℝ) :
    polarPotentialIntegral b (fun z => c*V z) r=c*polarPotentialIntegral b V r := by
  unfold polarPotentialIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  ring

/-- Weighted form of `radial_squared_cutoff_weighted_area_bound`: if the
radial stability integral holds with the second-derivative term scaled
by `c ≥ 1/2`, the weighted length integral is at most `π R² / 4`. -/
theorem radial_squared_cutoff_weighted_stability_bound
    {L L₁ L₂ : ℝ → ℝ} {R c : ℝ} (positive : 0<R) (half : 1/2≤c)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂)
    (atOrigin : L 0=0) (initialLength : L₁ 0=2*Real.pi)
    (stable : 0≤∫ r in (0:ℝ)..R, (4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*(c*L₂ r)) :
    (∫ r in (0:ℝ)..R,(1-r/R)^2*L r)≤(Real.pi/4)*R^2 := by
  have continuousL : Continuous L := continuous_iff_continuousAt.mpr
    (fun r => (first r).continuousAt)
  have identity := radial_squared_cutoff_identity positive first second continuousSecond
  rw [atOrigin,initialLength,mul_zero,zero_div,add_zero] at identity
  have base : Continuous (fun r : ℝ => (4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r) := by fun_prop
  have weightedL : Continuous (fun r : ℝ => (4/R^2)*((1-r/R)^2*L r)) := by fun_prop
  have pointwise : (fun r : ℝ => (4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*(c*L₂ r))=
      fun r => (1-c)*((4/R^2)*((1-r/R)^2*L r))+
        c*((4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r) := by
    funext r
    ring
  have split : (∫ r in (0:ℝ)..R,(4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*(c*L₂ r))=
      (1-c)*((4/R^2)*∫ r in (0:ℝ)..R,(1-r/R)^2*L r)+
        c*∫ r in (0:ℝ)..R,(4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r := by
    rw [pointwise,intervalIntegral.integral_add
      ((weightedL.const_mul (1-c)).intervalIntegrable 0 R)
      ((base.const_mul c).intervalIntegrable 0 R),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [split,identity] at stable
  set I := ∫ r in (0:ℝ)..R,(1-r/R)^2*L r with hI
  have positiveSq : 0<R^2 := by positivity
  have expand : (1-c)*((4/R^2)*I)+c*(2*(2*Real.pi)-20/R^2*I)=
      4*Real.pi*c-(24*c-4)*(I/R^2) := by
    ring
  have normalized : (24*c-4)*(I/R^2)≤4*Real.pi*c := by linarith
  have positiveFactor : 0<24*c-4 := by linarith
  have target : 4*Real.pi*c≤(24*c-4)*(Real.pi/4) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ)≤2*c-1) Real.pi_pos.le]
  have ratio : I/R^2≤Real.pi/4 := le_of_mul_le_mul_left (normalized.trans target) positiveFactor
  rwa [div_le_iff₀ positiveSq] at ratio

/-- Weighted form of `radial_squared_cutoff_area_bound`. -/
theorem radial_squared_cutoff_weighted_stability_area_bound
    {L L₁ L₂ : ℝ → ℝ} {R c : ℝ} (positive : 0<R) (half : 1/2≤c)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂)
    (atOrigin : L 0=0) (initialLength : L₁ 0=2*Real.pi)
    (nonnegativeL : ∀ r,0≤r → 0≤L r)
    (stable : 0≤∫ r in (0:ℝ)..(2*R), (4/(2*R)^2)*(1-r/(2*R))^2*L r-
      2*(1-r/(2*R))^4*(c*L₂ r)) :
    (∫ r in (0:ℝ)..R,L r)≤4*Real.pi*R^2 := by
  have continuousL : Continuous L := continuous_iff_continuousAt.mpr
    (fun r => (first r).continuousAt)
  let w := fun r : ℝ => (1-r/(2*R))^2*L r
  have continuousW : Continuous w := by dsimp [w]; fun_prop
  have comparison : (∫ r in (0:ℝ)..R,L r)≤4*(∫ r in (0:ℝ)..R,w r) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on positive.le
      (continuousL.intervalIntegrable _ _) ((continuousW.const_mul 4).intervalIntegrable _ _)
    intro r hr
    have ratio : r/(2*R)≤(1:ℝ)/2 :=
      (div_le_iff₀ (by positivity : 0<2*R)).mpr (by linarith [hr.2])
    have squareBound : 1≤4*(1-r/(2*R))^2 := by nlinarith
    have weighted := mul_le_mul_of_nonneg_right squareBound (nonnegativeL r hr.1)
    simpa only [one_mul,mul_assoc,w] using weighted
  have nonnegativeW : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) (2*R))] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (sq_nonneg _) (nonnegativeL r hr.1.le)
  have monotoneIntegral := intervalIntegral.integral_mono_interval
    (le_refl (0:ℝ)) positive.le (by linarith : R≤2*R)
    nonnegativeW (continuousW.intervalIntegrable 0 (2*R))
  have weighted := radial_squared_cutoff_weighted_stability_bound (by positivity : 0<2*R) half
    first second continuousSecond atOrigin initialLength stable
  have total : (∫ r in (0:ℝ)..R,L r)≤4*((Real.pi/4)*(2*R)^2) :=
    comparison.trans (mul_le_mul_of_nonneg_left (monotoneIntegral.trans weighted) (by norm_num))
  nlinarith

/-- Local weighted Jacobi stability and the actual radial Jacobi identity
give the weighted squared radial stability integral. -/
theorem planar_local_weighted_stability_squared_radial_integral
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (c : ℝ)
    {R S : ℝ} (positiveR : 0<R) (margin : R<S)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤R → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆Metric.ball (0:ℂ) S → 0≤planarMetricJacobiEnergy b (fun z => c*V z) f) :
    0≤∫ r in (0:ℝ)..R,
      (4/R^2)*(1-r/R)^2*polarLength (signedPolarDensity b) r-
        2*(1-r/R)^4*(c*polarLength (radialPartial (radialPartial (signedPolarDensity b))) r) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have positiveε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have vanishes : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have smoothJ := signedPolarDensity_smooth smoothB positive
  have smoothL := polarLength_smooth smoothJ
  have smoothL₂ := polarLength_smooth (radialPartial_smooth (radialPartial_smooth smoothJ))
  have continuousCV : Continuous (fun z => c*V z) := continuous_const.mul continuousV
  have continuousCL₂ : Continuous
      (fun r : ℝ => c*polarLength (radialPartial (radialPartial (signedPolarDensity b))) r) :=
    continuous_const.mul smoothL₂.continuous
  have limit := regularizedRadialEnergy_tendsto positiveε vanishes positiveR
    smoothL.continuous continuousCL₂
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  apply Filter.Eventually.of_forall
  intro n
  have cutoffStable :
      0≤planarMetricJacobiEnergy b (fun z => c*V z) (regularizedRadialCutoff R (ε n)) :=
    coordinate_local_stability_extends_to_c1 ![1,I]
      (planarMetricEnergyCoefficients_continuous smoothB.continuous symmetric positive)
      (continuousCV.mul (metricCartesianAreaDensity_continuous smoothB.continuous))
      Metric.isOpen_ball stable (regularizedRadialCutoff_c1 R (positiveε n))
      (regularizedRadialCutoff_compact positiveR)
      ((regularizedRadialCutoff_support positiveR).trans (Metric.closedBall_subset_ball margin))
  rw [planar_metric_radial_energy_polar smoothB symmetric positive gauss origin
    continuousCV positiveR (positiveε n)] at cutoffStable
  have integralSame : (∫ r in (0:ℝ)..R,
      (radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2*polarLength (signedPolarDensity b) r-
        (regularizedRadialCutoff R (ε n) (r:ℂ))^2*polarPotentialIntegral b (fun z => c*V z) r)=
      regularizedRadialEnergy R (ε n) (polarLength (signedPolarDensity b))
        (fun r => c*polarLength (radialPartial (radialPartial (signedPolarDensity b))) r) := by
    unfold regularizedRadialEnergy
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le positiveR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [polarPotentialIntegral_const_mul,polarPotentialIntegral_eq_twice_second_length_at_radius r
      (fun z hz => jacobi z (by simpa only [hz] using hr.1) (by simpa only [hz] using hr.2))]
    ring
  rw [integralSame] at cutoffStable
  exact cutoffStable

/-- Weighted local stability with weight `c ≥ 1/2` on a slightly larger
disk gives quadratic area growth `4πR²` on the inner disk. -/
theorem planar_local_weighted_stability_disk_area_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) {c : ℝ} (half : 1/2≤c)
    {R S : ℝ} (positiveR : 0<R) (margin : 2*R<S)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤2*R → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆Metric.ball (0:ℂ) S → 0≤planarMetricJacobiEnergy b (fun z => c*V z) f) :
    (∫ z in Metric.ball (0:ℂ) R,metricCartesianAreaDensity b z)≤4*Real.pi*R^2 := by
  rw [metric_disk_area_eq_integral_polar_length smoothB.continuous symmetric gauss origin
    positiveR.le]
  have data := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  exact radial_squared_cutoff_weighted_stability_area_bound positiveR half data.1 data.2.1
    data.2.2.1 data.2.2.2.1 data.2.2.2.2 (fun _ hr => signedPolarLength_nonnegative b hr)
    (planar_local_weighted_stability_squared_radial_integral smoothB symmetric positive gauss
      origin continuousV c (by positivity : 0<2*R) margin jacobi stable)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_squared_cutoff_weighted_stability_bound
#print axioms TwoAxisHelicoid.radial_squared_cutoff_weighted_stability_area_bound
#print axioms TwoAxisHelicoid.planar_local_weighted_stability_squared_radial_integral
#print axioms TwoAxisHelicoid.planar_local_weighted_stability_disk_area_bound
