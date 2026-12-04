import TwoAxisHelicoid.PaperOnePoleSpinMittagLeffler
import TwoAxisHelicoid.AnalyticCauchyRiemannContinuation
import TwoAxisHelicoid.ComplexCurveLocalStokes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory
open scoped Topology ContDiff ComplexConjugate

/-- The coefficient of d-bar in an ordinary complex coordinate. -/
def spinDbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I)/2

theorem spinDbar_eq_zero_iff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    spinDbar f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [complex_differentiable_iff_columns hf]
  unfold spinDbar
  constructor
  · intro h
    linear_combination -2*I*h + (fderiv ℝ f z I)*Complex.I_sq
  · intro h
    rw [h]
    simp [← mul_assoc]

theorem spinDbar_product {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    spinDbar (fun w=>f w*g w) z = f z*spinDbar g z + g z*spinDbar f z := by
  unfold spinDbar
  rw [fderiv_fun_mul hf hg]
  change (f z*fderiv ℝ g z 1 + g z*fderiv ℝ f z 1 + I*(f z*fderiv ℝ g z I + g z*fderiv ℝ f z I))/2 = _
  ring

theorem spinDbar_conjugation (z : ℂ) : spinDbar (fun w=>conj w) z = 1 := by
  unfold spinDbar
  have h : fderiv ℝ (fun w : ℂ=>conj w) z = _ := Complex.conjCLE.fderiv
  rw [h]
  change (conj 1 + I*conj I)/2 = 1
  simp

/-- Smooth approximation to the Cauchy kernel 1/z. -/
def spinCauchyKernel (eps : ℝ) (z : ℂ) : ℂ := conj z/(z*conj z+eps)

/-- Positive real density appearing as the d-bar derivative of the regularized kernel. -/
def spinCauchyDensity (eps : ℝ) (z : ℂ) : ℝ := eps/(‖z‖^2+eps)^2

private theorem spinCauchyDenom (eps : ℝ) (h : 0<eps) (z : ℂ) : z*conj z+eps ≠ 0 := by
  rw [Complex.mul_conj']
  exact_mod_cast (show ‖z‖^2+eps ≠ 0 by positivity)

theorem spinCauchyKernel_smooth (eps : ℝ) (pos : 0<eps) : ContDiff ℝ ∞ (spinCauchyKernel eps) := by
  unfold spinCauchyKernel
  have hj : ContDiff ℝ ∞ (fun z : ℂ=>conj z) := Complex.conjCLE.contDiff
  have hd : ContDiff ℝ ∞ (fun z : ℂ=>z*conj z+eps) := by fun_prop
  simpa only [div_eq_mul_inv,Pi.inv_apply] using hj.mul (hd.inv (spinCauchyDenom eps pos))

/-- The d-bar derivative of the regularized Cauchy kernel has no residual
singularity. Its value is the real positive Poisson-type approximate identity. -/
theorem spinCauchyKernel_dbar (eps : ℝ) (pos : 0<eps) (z : ℂ) :
    spinDbar (spinCauchyKernel eps) z = (spinCauchyDensity eps z : ℂ) := by
  let B (w : ℂ) := w*conj w+eps
  have nz : ∀ w,B w ≠ 0 := spinCauchyDenom eps pos
  have diff : Differentiable ℝ B := by dsimp [B]; fun_prop
  have prod : (fun w=>spinCauchyKernel eps w*B w) = fun w=>conj w := by
    funext w
    exact div_mul_cancel₀ _ (nz w)
  have ident : spinDbar (fun w : ℂ=>w) z = 0 := (spinDbar_eq_zero_iff differentiableAt_id).2 differentiableAt_id
  have db : spinDbar B z = z := by
    have eq : spinDbar B z = spinDbar (fun w : ℂ=>w*conj w) z := by
      unfold spinDbar B
      rw [fderiv_add_const]
    have dc : DifferentiableAt ℝ (fun w : ℂ=>conj w) z := Complex.conjCLE.differentiableAt
    rw [eq,spinDbar_product (f:=fun w : ℂ=>w) differentiableAt_id dc,spinDbar_conjugation,ident]
    ring
  have law := spinDbar_product ((spinCauchyKernel_smooth eps pos).differentiable (by simp) z) (diff z)
  rw [prod,db,spinDbar_conjugation] at law
  unfold spinCauchyKernel at law
  change 1 = conj z/B z*z+B z*spinDbar (spinCauchyKernel eps) z at law
  have density : (spinCauchyDensity eps z : ℂ) = (eps:ℂ)/(B z)^2 := by
    simp [spinCauchyDensity,B,Complex.mul_conj']
  rw [density]
  field_simp [nz z] at law ⊢
  dsimp [B] at law ⊢
  linear_combination -law

theorem spinDbar_stokes {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (supp : HasCompactSupport f) :
    (∫ z,spinDbar f z) = 0 := by
  have integral := compact_complex_form_stokes hf supp
  have eq (z : ℂ) : complexFormExteriorCoefficient f z = 2*I*spinDbar f z := by
    unfold complexFormExteriorCoefficient spinDbar
    linear_combination -(fderiv ℝ f z I)*Complex.I_sq
  rw [show complexFormExteriorCoefficient f = fun z=>2*I*spinDbar f z from funext eq,integral_const_mul] at integral
  exact (mul_eq_zero.mp integral).resolve_left (by simp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbar_eq_zero_iff
#print axioms TwoAxisHelicoid.Paper.spinCauchyKernel_dbar
#print axioms TwoAxisHelicoid.Paper.spinDbar_stokes
