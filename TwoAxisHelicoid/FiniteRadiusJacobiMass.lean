import TwoAxisHelicoid.LocalPolarStabilityArea
import TwoAxisHelicoid.FiniteRadiusMetricStability

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

/-- Local Jacobi stability and the actual radial Jacobi equation give
an explicit small potential-mass bound. The finite collection of area
bounds is derived here, rather than passed as a hypothesis. -/
theorem finite_radius_jacobi_potential_mass_bound
    {n : ℕ} (positiveN : 0<n)
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegative : ∀ z,0≤V z)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤4*(4:ℝ)^n →
      V (polarCartesian z)*signedPolarDensity b z=
        2*radialPartial (radialPartial (signedPolarDensity b)) z)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) → 0≤planarMetricJacobiEnergy b V f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,V z*metricCartesianAreaDensity b z*(smoothRadialBump (1/4) z)^2)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  have growth (i : Fin n) :
      (∫ z in ball (0:ℂ) (3*(4:ℝ)^i.1),metricCartesianAreaDensity b z)≤
        (16*Real.pi/5)*(3*(4:ℝ)^i.1)^2 := by
    have power := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (Nat.succ_le_of_lt i.2)
    rw [pow_succ] at power
    have margin : 2*(3*(4:ℝ)^i.1)<4*(4:ℝ)^n := by
      nlinarith [pow_pos (by norm_num : (0:ℝ)<4) i.1]
    exact planar_local_stability_disk_area_bound smoothB symmetric positive gauss origin
      continuousV (by positivity) margin
      (fun z hz hr => jacobi z hz (hr.trans margin.le)) stable
  apply local_stable_metric_potential_mass_bound smoothB.continuous symmetric positive gauss
    nonnegativeD bound positiveN growth continuousV nonnegative
  intro f hf hc hs
  exact stable f hf hc (hs.trans (closedBall_subset_ball (by
    nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n])))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_radius_jacobi_potential_mass_bound
