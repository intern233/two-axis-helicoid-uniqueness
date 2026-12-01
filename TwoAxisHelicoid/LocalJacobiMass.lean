import TwoAxisHelicoid.RadialExtensionJacobi
import TwoAxisHelicoid.FiniteRadiusJacobiMass

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

/-- A quantitative local consequence of the actual radial Jacobi
identity and stability. Smoothness, positivity and the Gauss identity
are only required inside a finite disk; no area bound or behavior
outside that disk is assumed. -/
theorem local_jacobi_potential_mass_bound
    {n : ℕ} (positiveN : 0<n)
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V : ℂ → ℝ}
    (smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*(8*(4:ℝ)^n))))
    (symmetric : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ u v,b z u v=b z v u)
    (positive : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ v,v≠0 → 0<b z v v)
    (gauss : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),∀ v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    (continuousV : ContinuousOn V (ball (0:ℂ) (3*(8*(4:ℝ)^n))))
    (nonnegative : ∀ z∈ball (0:ℂ) (3*(8*(4:ℝ)^n)),0≤V z)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤4*(4:ℝ)^n →
      V (polarCartesian z)*signedPolarDensity b z=
        2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy b V f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  let R : ℝ := 8*(4:ℝ)^n
  have positiveR : 0<R := by dsimp [R]; positivity
  have lowerR : 1≤R := by
    have h : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
    dsimp [R]
    linarith
  have margin : 4*(4:ℝ)^n<R := by
    dsimp [R]
    nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n]
  let c := radialMetricExtension b R
  let W := radialPotentialExtension V R
  have smoothC := radialMetricExtension_smooth positiveR smoothB
  have symmetricC := radialMetricExtension_symmetric positiveR symmetric
  have positiveC := radialMetricExtension_positive positiveR positive
  have gaussC := radialMetricExtension_gauss positiveR gauss
  have continuousW := radialPotentialExtension_continuous positiveR continuousV
  have nonnegativeW := radialPotentialExtension_nonnegative positiveR nonnegative
  have originC (u v : ℂ) : c 0 u v=inner ℝ u v := by
    unfold c
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le),origin]
  have jacobiC (z : ℂ) (hz : 0<z.re) (hr : z.re≤4*(4:ℝ)^n) :
      W (polarCartesian z)*signedPolarDensity c z=
        2*radialPartial (radialPartial (signedPolarDensity c)) z :=
    radial_extensions_preserve_local_jacobi positiveR margin jacobi hz hr
  have stableC : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy c W f := by
    intro f hf hc hs
    have support : tsupport f⊆closedBall (0:ℂ) R :=
      hs.trans ((ball_subset_ball margin.le).trans ball_subset_closedBall)
    rw [radial_extensions_preserve_jacobi_energy b V positiveR support]
    exact stable f hf hc hs
  have estimate := finite_radius_jacobi_potential_mass_bound positiveN smoothC symmetricC
    positiveC gaussC originC continuousW nonnegativeW jacobiC stableC nonnegativeD bound
  have sameMass : (∫ z : ℂ,W z*metricCartesianAreaDensity c z*(smoothRadialBump (1/4) z)^2)=
      ∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2 := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases zero : smoothRadialBump (1/4) z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
    · have inside := smoothRadialBump_support (by norm_num : (0:ℝ)<1/4) (subset_closure zero)
      have radius : ‖z‖≤R := by
        rw [mem_closedBall,dist_zero_right] at inside
        linarith
      unfold W c metricCartesianAreaDensity
      rw [radialPotentialExtension_eq_on_inner V positiveR radius,
        radialMetricExtension_eq_on_inner b positiveR radius]
  rwa [sameMass] at estimate

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_jacobi_potential_mass_bound
