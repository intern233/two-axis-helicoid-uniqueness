import TwoAxisHelicoid.SmoothRadialBumpEnergy
import TwoAxisHelicoid.CoordinateDirichletSum

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Function
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

def metricAveragedCutoff (n : ℕ) (z : ℂ) : ℝ :=
  ∑ i : Fin n,(1/(n:ℝ))*smoothRadialBump ((4:ℝ)^i.1) z

theorem metricAveragedCutoff_regular (n : ℕ) :
    ContDiff ℝ ∞ (metricAveragedCutoff n) ∧ HasCompactSupport (metricAveragedCutoff n) := by
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (smoothRadialBump_smooth _)),?_⟩
  have each (i : Fin n) :
      HasCompactSupport (fun z => (1/(n:ℝ))*smoothRadialBump ((4:ℝ)^i.1) z) :=
    (smoothRadialBump_compact (by positivity : 0<(4:ℝ)^i.1)).comp_left
      (g := fun x : ℝ => (1/(n:ℝ))*x) (mul_zero _)
  change HasCompactSupport (fun z => ∑ i : Fin n,(1/(n:ℝ))*smoothRadialBump ((4:ℝ)^i.1) z)
  convert HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => each i) using 1
  funext z
  simp only [Finset.sum_apply]

theorem metricAveragedCutoff_bounds {n : ℕ} (positive : 0<n) (z : ℂ) :
    0≤metricAveragedCutoff n z ∧ metricAveragedCutoff n z≤1 := by
  have np : 0<(n:ℝ) := by exact_mod_cast positive
  change 0≤(∑ i : Fin n,(1/(n:ℝ))*smoothRadialBump ((4:ℝ)^i.1) z) ∧
    (∑ i : Fin n,(1/(n:ℝ))*smoothRadialBump ((4:ℝ)^i.1) z)≤1
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity)
    (smoothRadialBump_bounds _ z).1),?_⟩
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (smoothRadialBump_bounds ((4:ℝ)^(i:Fin n).1) z).2
      (show 0≤1/(n:ℝ) by positivity))
  simpa only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div_cancel np.ne'] using bound

theorem metricAveragedCutoff_one {n : ℕ} (positive : 0<n) {z : ℂ}
    (inside : ‖z‖≤1) : metricAveragedCutoff n z=1 := by
  have np : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
  have one (i : Fin n) : smoothRadialBump ((4:ℝ)^i.1) z=1 :=
    smoothRadialBump_one (by positivity) (inside.trans (one_le_pow₀ (by norm_num)))
  simp only [metricAveragedCutoff,one,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel np]

theorem metricAveragedCutoff_energy
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v) (n : ℕ) :
    planarMetricJacobiEnergy b (fun _ => 0) (metricAveragedCutoff n)=
      ∑ i : Fin n,(1/(n:ℝ))^2*planarMetricJacobiEnergy b (fun _ => 0)
        (smoothRadialBump ((4:ℝ)^i.1)) := by
  unfold planarMetricJacobiEnergy metricAveragedCutoff
  simp only [zero_mul]
  apply coordinate_dirichlet_disjoint_sum ![1,Complex.I]
    (planarMetricEnergyCoefficients_continuous continuousB symmetric positive)
    (fun i => (smoothRadialBump_smooth ((4:ℝ)^(i:Fin n).1)).of_le (by simp))
    (fun i => smoothRadialBump_compact (by positivity : 0<(4:ℝ)^(i:Fin n).1))
  intro z i j distinct
  exact smoothRadialBump_disjoint_derivatives z (fun equal => distinct (Fin.ext equal))

/-- Actual quadratic area growth and Gauss' metric identity yield
smooth compact tests of arbitrarily small genuine Dirichlet energy.
No parabolicity or capacity hypothesis is introduced. -/
theorem exists_metric_smooth_cutoff_small_energy
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    {C : ℝ}
    (growth : ∀ r : ℝ,0<r → (∫ z in Metric.ball (0:ℂ) r,metricCartesianAreaDensity b z)≤C*r^2)
    {ε : ℝ} (positiveε : 0<ε) :
    ∃ f : ℂ → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ z,0≤f z ∧ f z≤1) ∧ (∀ z,‖z‖≤1 → f z=1) ∧
      planarMetricJacobiEnergy b (fun _ => 0) f<ε := by
  obtain ⟨D,nonnegativeD,bound⟩ := exists_radial_bump_derivative_bound
  let K := 324*C*D^2
  obtain ⟨n,large⟩ := exists_nat_gt (max 1 (K/ε))
  have np : 0<(n:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt large)
  have nn : 0<n := by exact_mod_cast np
  refine ⟨metricAveragedCutoff n,(metricAveragedCutoff_regular n).1,
    (metricAveragedCutoff_regular n).2,metricAveragedCutoff_bounds nn,
    fun z hz => metricAveragedCutoff_one nn hz,?_⟩
  rw [metricAveragedCutoff_energy continuousB symmetric positive]
  have boundEach (i : Fin n) := smoothRadialBump_uniform_energy_bound continuousB symmetric positive
    gauss nonnegativeD bound growth (by positivity : 0<(4:ℝ)^i.1)
  have sumBound := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (boundEach i) (sq_nonneg (1/(n:ℝ))))
  have scalar : (∑ _i : Fin n,(1/(n:ℝ))^2*K)=K/(n:ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have upper : K/(n:ℝ)<ε := by
    apply (div_lt_iff₀ np).mpr
    have below := (div_lt_iff₀ positiveε).mp ((le_max_right _ _).trans_lt large)
    simpa only [mul_comm] using below
  exact sumBound.trans_lt (scalar.trans_lt upper)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_metric_smooth_cutoff_small_energy
