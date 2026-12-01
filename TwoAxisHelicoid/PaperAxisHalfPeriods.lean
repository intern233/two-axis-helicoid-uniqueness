import TwoAxisHelicoid.ZetaAxisEndpointLimits
import TwoAxisHelicoid.AxisTotalPhase

/-! # Both half-axis integrals in final-paper Lemma 7.1 -/

namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open scoped Interval
attribute [local irreducible] thetaZeta thetaEtaExpression

private theorem axisClosedRegularOmega_axis_expansion (t a : ℝ) (m : ℤ) :
    (fun y : ℝ => axisClosedRegularOmega t a m (I*y)) =
      fun y => zetaAxisDifference t a y +
        (2*(m : ℂ)*thetaEtaExpression t +
          2*((m : ℂ)-a)*((Real.pi : ℂ)/t-thetaEtaExpression t)) := by
  funext y
  unfold axisClosedRegularOmega zetaAxisDifference
  rw [show I*(y : ℂ)-(a : ℂ) = -(a : ℂ)+(y : ℂ)*I by ring,
    show I*(y : ℂ)+(a : ℂ) = (a : ℂ)+(y : ℂ)*I by ring]
  ring

/-- First half-axis integral, including the regularizing constant terms. -/
theorem axisClosedRegularOmega_first_half_integral {t a : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    I*(∫ y : ℝ in 0..t, axisClosedRegularOmega t a m (I*y)) =
      Real.pi*I*(2*(m : ℂ)-1) := by
  have hD := (zetaAxisDifference_continuous ht ha).intervalIntegrable (μ := volume) 0 t
  rw [axisClosedRegularOmega_axis_expansion,
    intervalIntegral.integral_add hD intervalIntegrable_const,
    intervalIntegral.integral_const, mul_add, thetaZeta_first_half_integral ht ha]
  simp only [sub_zero, Complex.real_smul]
  unfold zetaImaginaryQuasi
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring

/-- Second half-axis integral, with the same value as the first. -/
theorem axisClosedRegularOmega_second_half_integral {t a : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    I*(∫ y : ℝ in t..2*t, axisClosedRegularOmega t a m (I*y)) =
      Real.pi*I*(2*(m : ℂ)-1) := by
  have hD := (zetaAxisDifference_continuous ht ha).intervalIntegrable (μ := volume) t (2*t)
  rw [axisClosedRegularOmega_axis_expansion,
    intervalIntegral.integral_add hD intervalIntegrable_const,
    intervalIntegral.integral_const, mul_add, thetaZeta_second_half_integral ht ha]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  unfold zetaImaginaryQuasi
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring

theorem axisClosedRegularOmega_first_half_integral_re {t a : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    (∫ y : ℝ in 0..t, (axisClosedRegularOmega t a m (I*y)).re) =
      Real.pi*(2*(m : ℝ)-1) := by
  have hI := (axisClosedRegularOmega_continuous ht ha m).intervalIntegrable (μ := volume) 0 t
  have hi := congrArg Complex.im (axisClosedRegularOmega_first_half_integral ht ha m)
  have he := Complex.reCLM.intervalIntegral_comp_comm hI
  change (∫ y : ℝ in 0..t, (axisClosedRegularOmega t a m (I*y)).re) =
    (∫ y : ℝ in 0..t, axisClosedRegularOmega t a m (I*y)).re at he
  rw [he]
  simpa [Complex.mul_im, Complex.mul_re] using hi

theorem axisClosedRegularOmega_second_half_integral_re {t a : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    (∫ y : ℝ in t..2*t, (axisClosedRegularOmega t a m (I*y)).re) =
      Real.pi*(2*(m : ℝ)-1) := by
  have hI := (axisClosedRegularOmega_continuous ht ha m).intervalIntegrable (μ := volume) t (2*t)
  have hi := congrArg Complex.im (axisClosedRegularOmega_second_half_integral ht ha m)
  have he := Complex.reCLM.intervalIntegral_comp_comm hI
  change (∫ y : ℝ in t..2*t, (axisClosedRegularOmega t a m (I*y)).re) =
    (∫ y : ℝ in t..2*t, axisClosedRegularOmega t a m (I*y)).re at he
  rw [he]
  simpa [Complex.mul_im, Complex.mul_re] using hi

/-- All three ordinary real integrals in Lemma 7.1(2), for every integer branch. -/
theorem paper_lemma_7_1_integrals {t a : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) :
    ((∫ y : ℝ in 0..2*t, (axisClosedRegularOmega t a m (I*y)).re) =
      2*Real.pi*(2*(m : ℝ)-1)) ∧
    ((∫ y : ℝ in 0..t, (axisClosedRegularOmega t a m (I*y)).re) =
      Real.pi*(2*(m : ℝ)-1)) ∧
    ((∫ y : ℝ in t..2*t, (axisClosedRegularOmega t a m (I*y)).re) =
      Real.pi*(2*(m : ℝ)-1)) :=
  ⟨axisClosedRegularOmega_integral_re ht ha m,
    axisClosedRegularOmega_first_half_integral_re ht ha m,
    axisClosedRegularOmega_second_half_integral_re ht ha m⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_lemma_7_1_integrals
