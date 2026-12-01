import TwoAxisHelicoid.SignedPolarDensity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

theorem polarCartesian_derivative (z v : ℂ) :
    fderiv ℝ polarCartesian z v=
      z.re • (v.im • polarTransverse z)+v.re • polarUnitDirection z.im := by
  have unitDerivative := (polarUnitDirection_derivative z.im).hasFDerivAt.comp z
    Complex.imCLM.hasFDerivAt
  have derivative := (Complex.reCLM.hasFDerivAt.smul unitDerivative).fderiv
  calc
    _ = (z.re • ((1:ℝ →L[ℝ] ℝ).smulRight (I*polarUnitDirection z.im)).comp Complex.imCLM+
        Complex.reCLM.smulRight (polarUnitDirection z.im)) v :=
      congrArg (fun D : ℂ →L[ℝ] ℂ => D v) derivative
    _ = _ := by simp [polarTransverse,ContinuousLinearMap.smulRight_apply]

@[simp] theorem polarCartesian_radial (z : ℂ) :
    fderiv ℝ polarCartesian z 1=polarUnitDirection z.im := by
  simp [polarCartesian_derivative]

@[simp] theorem polarCartesian_angular (z : ℂ) :
    fderiv ℝ polarCartesian z I=z.re • polarTransverse z := by
  simp [polarCartesian_derivative]

/-- Gauss' radial identity determines the radial row of the actual metric,
including at the polar center by the origin normalization. -/
theorem metric_radial_unit
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v, b z z v=inner ℝ z v)
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (z v : ℂ) :
    b (polarCartesian z) (polarUnitDirection z.im) v=
      inner ℝ (polarUnitDirection z.im) v := by
  by_cases zero : z.re=0
  · simp [polarCartesian,zero,origin]
  · have identity := gauss (polarCartesian z) v
    change b (z.re • polarUnitDirection z.im) (z.re • polarUnitDirection z.im) v=
      inner ℝ (z.re • polarUnitDirection z.im) v at identity
    have scaled : z.re*b (polarCartesian z) (polarUnitDirection z.im) v=
        z.re*inner ℝ (polarUnitDirection z.im) v := by
      simpa only [polarCartesian,map_smul,_root_.smul_apply,smul_eq_mul,real_inner_smul_left] using identity
    exact mul_left_cancel₀ zero scaled

/-- The true pullback of a coefficient field by polar coordinates. -/
def polarMetricPullback (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (b (polarCartesian z)).bilinearComp (fderiv ℝ polarCartesian z) (fderiv ℝ polarCartesian z)

theorem polarMetricPullback_apply (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z u v : ℂ) :
    polarMetricPullback b z u v=
      b (polarCartesian z) (fderiv ℝ polarCartesian z u) (fderiv ℝ polarCartesian z v) := rfl

theorem polarMetricPullback_radial
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v, b z z v=inner ℝ z v)
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (z : ℂ) :
    polarMetricPullback b z 1 1=1 := by
  rw [polarMetricPullback_apply,polarCartesian_radial,metric_radial_unit gauss origin]
  simp

theorem polarMetricPullback_cross
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v, b z z v=inner ℝ z v)
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (z : ℂ) :
    polarMetricPullback b z 1 I=0 := by
  rw [polarMetricPullback_apply,polarCartesian_radial,polarCartesian_angular,
    metric_radial_unit gauss origin,real_inner_smul_right]
  simp only [polarTransverse,polar_unit_transverse_inner,mul_zero]

theorem polarMetricPullback_angular
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (positive : ∀ z v, v≠0 → 0<b z v v) (z : ℂ) :
    polarMetricPullback b z I I=(signedPolarDensity b z)^2 := by
  rw [polarMetricPullback_apply,polarCartesian_angular]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,signedPolarDensity,
    polarAngularFactor,mul_pow,Real.sq_sqrt (positive _ _ (polarTransverse_nonzero z)).le]
  ring

/-- The actual polar pullback metric is the diagonal metric determined by
its actual signed angular density. No polar metric formula is assumed. -/
theorem polarMetricPullback_eq_diagonal
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v=b z v u)
    (positive : ∀ z v, v≠0 → 0<b z v v)
    (gauss : ∀ z v, b z z v=inner ℝ z v)
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (z : ℂ) :
    polarMetricPullback b z=polarDiagonalBilinear (signedPolarDensity b) z := by
  have reverse : polarMetricPullback b z I 1=0 := by
    rw [polarMetricPullback_apply,symmetric,←polarMetricPullback_apply,
      polarMetricPullback_cross gauss origin]
  have expansion (v : ℂ) : v=v.re • (1:ℂ)+v.im • I := by
    apply Complex.ext <;> simp
  ext u v
  rw [polarDiagonalBilinear_apply]
  conv_lhs => rw [expansion u,expansion v]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    polarMetricPullback_radial gauss origin,polarMetricPullback_cross gauss origin,
    polarMetricPullback_angular positive,reverse]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polarMetricPullback_eq_diagonal
