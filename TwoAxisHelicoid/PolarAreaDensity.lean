import TwoAxisHelicoid.PolarMetricPullback
import TwoAxisHelicoid.PolarLengthCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

/-- The actual area density of a planar coefficient field in its
Cartesian coordinate basis. -/
def metricCartesianAreaDensity (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (b z 1 1*b z I I-(b z 1 I)^2)

theorem complex_bilinear_basis_formula (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (u v : ℂ) :
    B u v=u.re*v.re*B 1 1+u.re*v.im*B 1 I+u.im*v.re*B I 1+u.im*v.im*B I I := by
  have expansion (w : ℂ) : w=w.re • (1:ℂ)+w.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [expansion u,expansion v]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem complex_bilinear_rotation_gram (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (symmetric : ∀ u v,B u v=B v u) (u : ℂ) :
    B u u*B (I*u) (I*u)-(B u (I*u))^2=
      (u.re^2+u.im^2)^2*(B 1 1*B I I-(B 1 I)^2) := by
  rw [complex_bilinear_basis_formula B u u,
    complex_bilinear_basis_formula B (I*u) (I*u),
    complex_bilinear_basis_formula B u (I*u)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub,zero_add]
  rw [symmetric I 1]
  ring

theorem metricCartesianAreaDensity_continuous
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b) :
    Continuous (metricCartesianAreaDensity b) := by
  exact ((((continuousB.clm_apply continuous_const).clm_apply continuous_const).mul
    ((continuousB.clm_apply continuous_const).clm_apply continuous_const)).sub
      (((continuousB.clm_apply continuous_const).clm_apply continuous_const).pow 2)).sqrt

/-- The signed angular density equals radius times the actual Cartesian
area density, derived from the determinant under a unit rotation. -/
theorem signedPolarDensity_eq_radial_area
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v) (z : ℂ) :
    signedPolarDensity b z=z.re*metricCartesianAreaDensity b (polarCartesian z) := by
  have unit : (polarUnitDirection z.im).re^2+(polarUnitDirection z.im).im^2=1 := by
    have normOne := congrArg (fun t : ℝ => t^2) (polarUnitDirection_norm z.im)
    rw [Complex.sq_norm,Complex.normSq_apply] at normOne
    nlinarith [normOne]
  have determinant := complex_bilinear_rotation_gram (b (polarCartesian z))
    (symmetric _) (polarUnitDirection z.im)
  rw [metric_radial_unit gauss origin,real_inner_self_eq_norm_sq,
    polarUnitDirection_norm,one_pow,one_mul,
    metric_radial_unit gauss origin,polar_unit_transverse_inner,zero_pow (by decide : 2≠0),
    sub_zero,unit,one_pow,one_mul] at determinant
  change z.re*Real.sqrt (b (polarCartesian z) (I*polarUnitDirection z.im)
    (I*polarUnitDirection z.im))=z.re*Real.sqrt _
  rw [determinant]

theorem polarUnitDirection_periodic : Function.Periodic polarUnitDirection (2*Real.pi) := by
  intro θ
  unfold polarUnitDirection
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem signedPolarDensity_angular_periodic (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) :
    Function.Periodic (fun θ => signedPolarDensity b (polarParameterCLM (r,θ))) (2*Real.pi) := by
  intro θ
  simp only [polarParameterCLM_apply,signedPolarDensity,polarAngularFactor,
    polarCartesian,polarTransverse,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_add,add_zero,mul_one,sub_zero,polarUnitDirection_periodic θ]

theorem polarLength_eq_symmetric_integral (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) :
    polarLength (signedPolarDensity b) r=
      ∫ θ in (-Real.pi)..Real.pi,signedPolarDensity b (polarParameterCLM (r,θ)) := by
  have shift := (signedPolarDensity_angular_periodic b r).intervalIntegral_add_eq 0 (-Real.pi)
  simpa only [polarLength,zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] using shift

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.signedPolarDensity_eq_radial_area
#print axioms TwoAxisHelicoid.polarLength_eq_symmetric_integral
