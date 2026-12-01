import TwoAxisHelicoid.HolomorphicDerivativeNoncollapse
import TwoAxisHelicoid.FiniteGaussJacobiDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric MeasureTheory

/-- The spherical energy density in an actual finite Gauss chart. -/
def finiteGaussEnergyDensity (g : ℂ → ℂ) (z : ℂ) : ℝ :=
  8*‖deriv g z‖^2/(1+normSq (g z))^2

theorem finiteGaussEnergyDensity_continuousOn
    {g : ℂ → ℂ} {U : Set ℂ} (analytic : AnalyticOnNhd ℂ g U) :
    ContinuousOn (finiteGaussEnergyDensity g) U := by
  unfold finiteGaussEnergyDensity
  exact (analytic.deriv.continuousOn.norm.pow 2 |>.const_mul 8).div
    ((continuousOn_const.add (Complex.continuous_normSq.comp_continuousOn analytic.continuousOn)).pow 2)
    (fun z _ => pow_ne_zero 2 (ne_of_gt (by linarith [normSq_nonneg (g z)])))

/-- Quantitative lower density in a normalized Gauss chart. The radius
and lower bound depend only on the given holomorphic disk and value bound. -/
theorem finite_gauss_energy_density_lower
    {g : ℂ → ℂ} {r B : ℝ} (positiveR : 0<r) (positiveB : 0<B)
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B)
    (center : (1:ℝ)/4≤‖deriv g 0‖)
    {z : ℂ} (inside : ‖z‖<min (r/4) (r^2/(128*B))) :
    1/(8*(1+B^2)^2)≤finiteGaussEnergyDensity g z := by
  have derivative := bounded_holomorphic_derivative_noncollapse positiveR positiveB analytic bound center inside
  have zmem : z∈ball (0:ℂ) r := mem_ball_zero_iff.mpr
    ((inside.trans_le (min_le_left _ _)).trans (by linarith))
  have square : normSq (g z)≤B^2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound z zmem) 2
  have positive : 0<1+normSq (g z) := by linarith [normSq_nonneg (g z)]
  have upper : (1+normSq (g z))^2≤(1+B^2)^2 :=
    pow_le_pow_left₀ positive.le (by linarith) 2
  calc
    1/(8*(1+B^2)^2)=(1/8)/(1+B^2)^2 := by rw [div_div]
    _ ≤ (1/8)/(1+normSq (g z))^2 :=
      (div_le_div_iff₀ (by positivity) (sq_pos_of_pos positive)).mpr (by linarith)
    _ ≤ finiteGaussEnergyDensity g z :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖deriv g z‖-1/8)])
        (sq_nonneg _)

/-- A normalized holomorphic Gauss chart carries a definite amount of
curvature on every sufficiently small closed disk. This lower bound is
for the actual area-weighted curvature density. -/
theorem finite_gauss_energy_mass_lower
    {g : ℂ → ℂ} {r B ρ : ℝ} (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ<min (r/4) (r^2/(128*B)))
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B)
    (center : (1:ℝ)/4≤‖deriv g 0‖) :
    Real.pi*ρ^2/(8*(1+B^2)^2)≤∫ z in closedBall (0:ℂ) ρ,finiteGaussEnergyDensity g z := by
  have sub : closedBall (0:ℂ) ρ⊆ball (0:ℂ) r :=
    closedBall_subset_ball ((small.trans_le (min_le_left _ _)).trans (by linarith))
  have integrable : IntegrableOn (finiteGaussEnergyDensity g) (closedBall (0:ℂ) ρ) :=
    (finiteGaussEnergyDensity_continuousOn analytic).mono sub
    |>.integrableOn_compact (isCompact_closedBall (0:ℂ) ρ)
  have estimate := setIntegral_mono_on
    (continuousOn_const.integrableOn_compact (isCompact_closedBall (0:ℂ) ρ))
    integrable isClosed_closedBall.measurableSet
    (fun z hz => finite_gauss_energy_density_lower positiveR positiveB analytic bound center
      ((mem_closedBall_zero_iff.mp hz).trans_lt small))
  have volumeValue : (volume (closedBall (0:ℂ) ρ)).toReal=Real.pi*ρ^2 := by
    rw [Complex.volume_closedBall,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal positiveρ.le]
    simp only [ENNReal.coe_toReal,NNReal.coe_real_pi]
    ring
  rw [setIntegral_const,smul_eq_mul,Measure.real,volumeValue] at estimate
  convert estimate using 1
  ring

/-- The same noncollapse statement for the true Jacobi potential of an
actual normalized minimal parametrization, not merely auxiliary Gauss data. -/
theorem actual_finite_gauss_jacobi_mass_lower
    {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ : ℝ}
    (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ<min (r/4) (r^2/(128*B)))
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B)
    (derivative : ∀ z∈ball 0 r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (normalization : ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) :
    Real.pi*ρ^2/(8*(1+B^2)^2)≤∫ z in closedBall (0:ℂ) ρ,jacobiPotentialDensity X z := by
  have center := (actual_finite_gauss_curvature_one_iff isOpen_ball analytic derivative
    (mem_ball_self positiveR)).mp normalization
  have lower : (1:ℝ)/4≤‖deriv g 0‖ := by nlinarith [normSq_nonneg (g 0)]
  have estimate := finite_gauss_energy_mass_lower positiveR positiveB positiveρ small analytic bound lower
  have sub : closedBall (0:ℂ) ρ⊆ball (0:ℂ) r :=
    closedBall_subset_ball ((small.trans_le (min_le_left _ _)).trans (by linarith))
  have same : (∫ z in closedBall (0:ℂ) ρ,finiteGaussEnergyDensity g z)=
      ∫ z in closedBall (0:ℂ) ρ,jacobiPotentialDensity X z :=
    setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz =>
      (actual_finite_gauss_jacobi_potential isOpen_ball analytic derivative (sub hz)).symm
  rwa [same] at estimate

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_jacobi_mass_lower
