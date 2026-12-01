/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.Norm

set_option autoImplicit false



noncomputable section

open InnerProductSpace

namespace DifferentialGeometry.Analysis


theorem gradient_complex_re (f : ℂ → ℝ) (z : ℂ) :
    (gradient f z).re = fderiv ℝ f z 1 := by
  have h := inner_gradient_left (f := f) (x := z) (y := (1 : ℂ))
  simpa only [Complex.inner, one_mul, Complex.conj_re] using h


theorem gradient_complex_im (f : ℂ → ℝ) (z : ℂ) :
    (gradient f z).im = fderiv ℝ f z Complex.I := by
  have h := inner_gradient_left (f := f) (x := z) (y := Complex.I)
  simpa only [Complex.inner, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg] using h



theorem norm_gradient_sub_complex_sq (f g : ℂ → ℝ) (z : ℂ) :
    ‖gradient f z - gradient g z‖ ^ 2 =
      (fderiv ℝ f z 1 - fderiv ℝ g z 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ g z Complex.I) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, gradient_complex_re, gradient_complex_im]
  ring

end DifferentialGeometry.Analysis
