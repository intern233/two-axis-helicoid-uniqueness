import TwoAxisHelicoid.PolarLocalDiffeomorph
import TwoAxisHelicoid.PolarAreaDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold
open scoped ContDiff Manifold

theorem polarCartesian_differential_norm_sq (z v : ℂ) :
    ‖fderiv ℝ polarCartesian z v‖^2=v.re^2+z.re^2*v.im^2 := by
  have expression : fderiv ℝ polarCartesian z v=
      ((v.re:ℂ)+((z.re*v.im:ℝ):ℂ)*I)*polarUnitDirection z.im := by
    rw [polarCartesian_derivative]
    simp only [polarTransverse,Complex.real_smul,ofReal_mul]
    ring
  rw [expression,norm_mul,polarUnitDirection_norm,mul_one,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

/-- A Gauss-normal metric whose angular density dominates radius
dominates the Euclidean metric. This is an actual quadratic-form
inequality, without a coordinate conditioning assumption. -/
theorem planar_metric_lower_of_polar_density
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {R : ℝ} (density : ∀ z : ℂ,0<z.re → z.re<R → z.re≤signedPolarDensity b z)
    {z : ℂ} (inside : ‖z‖<R) (v : ℂ) : ‖v‖^2≤b z v v := by
  by_cases zero : z=0
  · rw [zero,origin,real_inner_self_eq_norm_sq]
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
  have lower := density w positiveW (by rwa [realW])
  have square : w.re^2≤(signedPolarDensity b w)^2 :=
    (sq_le_sq₀ positiveW.le (positiveW.le.trans lower)).mpr lower
  have weighted := mul_le_mul_of_nonneg_right square (sq_nonneg a.im)
  rw [normEqual,diagonal]
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_metric_lower_of_polar_density
