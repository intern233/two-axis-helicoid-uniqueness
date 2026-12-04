import TwoAxisHelicoid.PolarMetricExpansion
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold
open scoped ContDiff Manifold

/-- Convert a polar Jacobi upper bound into a Cartesian quadratic form bound. -/
theorem planar_metric_upper_of_polar_density
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {R L : ℝ} (hL : 1≤L) (density : ∀ z : ℂ,0<z.re → z.re<R → signedPolarDensity b z ≤ L*z.re)
    {z : ℂ} (inside : ‖z‖<R) (v : ℂ) : b z v v ≤ L^2*‖v‖^2 := by
  by_cases zero : z=0
  · rw [zero,origin,real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [hL,sq_nonneg (L-1)])
  let w : ℂ := (‖z‖:ℂ)+(z.arg:ℂ)*I
  have realW : w.re=‖z‖ := by simp [w]
  have positiveW : 0<w.re := by rw [realW]; exact norm_pos_iff.mpr zero
  have same : polarCartesian w=z := by
    simp [polarCartesian,polarUnitDirection,w,Complex.real_smul]
  have surjective : Surjective (fderiv ℝ polarCartesian w) := by
    exact ((fderiv ℝ polarCartesian w).toLinearMap.linearEquivOfInjective
      (polarCartesian_derivative_injective positiveW.ne') rfl).surjective
  obtain ⟨a,ha⟩ := surjective v
  have diagonal := congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B a a)
    (polarMetricPullback_eq_diagonal symmetric positive gauss origin w)
  rw [polarMetricPullback_apply,same,ha,polarDiagonalBilinear_apply] at diagonal
  have normEqual := polarCartesian_differential_norm_sq w a
  rw [ha] at normEqual
  have upper := density w positiveW (by rwa [realW])
  have hJ := (signedPolarDensity_positive positive positiveW).le
  have square := (sq_le_sq₀ hJ (mul_nonneg (by linarith only [hL]) positiveW.le)).mpr upper
  have angular := mul_le_mul_of_nonneg_right square (sq_nonneg a.im)
  have radial := mul_le_mul_of_nonneg_right (show 1≤L^2 by nlinarith only [hL,sq_nonneg (L-1)]) (sq_nonneg a.re)
  rw [normEqual,diagonal]
  nlinarith only [angular,radial]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.planar_metric_upper_of_polar_density
