import TwoAxisHelicoid.MinimalFiniteGaussDifferential
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- The stereographic unit normal is differentiable at every finite
Gauss coordinate. -/
theorem finite_gauss_normal_differentiable (g : ℂ) :
    DifferentiableAt ℝ (coordinateToEuclidean ∘ finiteGaussNormal) g := by
  apply coordinateToEuclidean.differentiableAt.comp
  apply differentiableAt_pi.mpr
  intro j
  have den : 1+normSq g≠0 := (by linarith [normSq_nonneg g] : 0<1+normSq g).ne'
  have d : DifferentiableAt ℝ (fun h : ℂ => 1+normSq h) g := by
    change DifferentiableAt ℝ (fun h : ℂ => 1+(h.re*h.re+h.im*h.im)) g
    fun_prop
  have dinv := (hasDerivAt_inv den).differentiableAt.comp g d
  fin_cases j
  · change DifferentiableAt ℝ (fun h : ℂ => 2*h.re/(1+normSq h)) g
    simp only [div_eq_mul_inv]
    exact (reCLM.differentiableAt.const_mul 2).mul dinv
  · change DifferentiableAt ℝ (fun h : ℂ => 2*h.im/(1+normSq h)) g
    simp only [div_eq_mul_inv]
    exact (imCLM.differentiableAt.const_mul 2).mul dinv
  · change DifferentiableAt ℝ (fun h : ℂ => (normSq h-1)/(1+normSq h)) g
    have num : DifferentiableAt ℝ (fun h : ℂ => normSq h-1) g := by
      change DifferentiableAt ℝ (fun h : ℂ => h.re*h.re+h.im*h.im-1) g
      fun_prop
    simp only [div_eq_mul_inv]
    exact num.mul dinv

/-- Exact differential metric of the actual stereographic unit normal.
This follows from the proved chord-distance identity, by differentiating
along a real line; no surface curvature formula is assumed. -/
theorem finite_gauss_normal_derivative_norm (g v : ℂ) :
    ‖fderiv ℝ (coordinateToEuclidean ∘ finiteGaussNormal) g v‖ =
      2*‖v‖/(1+normSq g) := by
  let S := coordinateToEuclidean ∘ finiteGaussNormal
  have curve : HasDerivAt (fun t : ℝ => g+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
  have d : HasDerivAt (fun t : ℝ => S (g+t • v)) (fderiv ℝ S g v) 0 := by
    exact (finite_gauss_normal_differentiable g).hasFDerivAt.comp_hasDerivAt_of_eq 0 curve (by simp)
  have slope : Tendsto (fun t : ℝ => t⁻¹ • (S (g+t • v)-S g)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ S g v)) := by simpa using d.tendsto_slope_zero
  have factor : Tendsto (fun t : ℝ => 1+normSq (g+t • v)) (𝓝[≠] 0)
      (𝓝 (1+normSq g)) := by
    have c : Continuous (fun t : ℝ => 1+normSq (g+t • v)) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have limiting := ((slope.norm.pow 2).mul factor).mul_const (1+normSq g)
  have identity : (fun t : ℝ => ‖t⁻¹ • (S (g+t • v)-S g)‖^2 *
      (1+normSq (g+t • v))*(1+normSq g)) =ᶠ[𝓝[≠] 0] fun _ => 4*‖v‖^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tn : t≠0 := ht
    have chord := finite_gauss_chord_distance (g+t • v) g
    change ‖S (g+t • v)-S g‖^2*(1+normSq (g+t • v))*(1+normSq g)=_ at chord
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at chord
    rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
    calc
      _ = (|t|⁻¹)^2 * (‖S (g+t • v)-S g‖^2*(1+normSq (g+t • v))*(1+normSq g)) := by ring
      _ = (|t|⁻¹)^2 * (4*(|t| * ‖v‖)^2) := by rw [chord]
      _ = 4*‖v‖^2 := by field_simp [tn]
  have square : ‖fderiv ℝ S g v‖^2*(1+normSq g)*(1+normSq g)=4*‖v‖^2 :=
    tendsto_nhds_unique limiting (tendsto_const_nhds.congr' identity.symm)
  have positive : 0<1+normSq g := by linarith [normSq_nonneg g]
  apply (eq_div_iff positive.ne').mpr
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) positive.le) (by positivity)).mp
  nlinarith only [square]

/-- Exact physical speed of a normalized finite Gauss differential. -/
theorem finite_gauss_differential_speed (g v : ℂ) :
    ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple g 1) v)‖ =
      (1+normSq g)/2*‖v‖ := by
  have h := physical_speed_in_finite_gauss_chart (finiteGaussTriple_null g 1)
    (by rw [finiteGaussTriple_horizontal]; exact one_ne_zero) v
  have gauss : nullGauss (finiteGaussTriple g 1) = g := by
    unfold nullGauss
    rw [finiteGaussTriple_horizontal]
    simp [finiteGaussTriple]
  simpa only [gauss, finiteGaussTriple_horizontal, one_mul] using h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_normal_derivative_norm
#print axioms TwoAxisHelicoid.finite_gauss_differential_speed
