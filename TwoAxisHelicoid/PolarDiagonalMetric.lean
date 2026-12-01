import TwoAxisHelicoid.PlateauOperatorInstances
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex
open scoped ContDiff TwoAxisHelicoid.PlateauOperators
noncomputable section

/-- The actual bilinear coefficient field `dr² + j² dθ²`, with
`re` the radial and `im` the angular coordinate. -/
def polarDiagonalBilinear (j : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.reCLM+
    (j z)^2 • Complex.imCLM.smulRight Complex.imCLM

theorem polarDiagonalBilinear_apply (j : ℂ → ℝ) (z u v : ℂ) :
    polarDiagonalBilinear j z u v=u.re*v.re+(j z)^2*u.im*v.im := by
  simp only [polarDiagonalBilinear,_root_.add_apply,
    _root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  ring

theorem polarDiagonalBilinear_smooth {j : ℂ → ℝ} {n : WithTop ℕ∞}
    (smooth : ContDiff ℝ n j) : ContDiff ℝ n (polarDiagonalBilinear j) := by
  let : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  exact contDiff_const.add ((smooth.pow 2).smul contDiff_const)

theorem polarDiagonalBilinear_symmetric (j : ℂ → ℝ) (z u v : ℂ) :
    polarDiagonalBilinear j z u v=polarDiagonalBilinear j z v u := by
  rw [polarDiagonalBilinear_apply,polarDiagonalBilinear_apply]
  ring

theorem polarDiagonalBilinear_positive {j : ℂ → ℝ} (z : ℂ)
    (positive : 0<j z) (v : ℂ) (nonzero : v≠0) : 0<polarDiagonalBilinear j z v v := by
  rw [polarDiagonalBilinear_apply]
  by_cases realZero : v.re=0
  · have imagNe : v.im≠0 := by
      intro imagZero
      apply nonzero
      apply Complex.ext <;> simp [realZero,imagZero]
    have product := mul_pos (sq_pos_of_pos positive) (sq_pos_of_ne_zero imagNe)
    nlinarith
  · have product := mul_nonneg (sq_nonneg (j z)) (sq_nonneg v.im)
    nlinarith [sq_pos_of_ne_zero realZero]

@[simp] theorem polarDiagonalBilinear_radial (j : ℂ → ℝ) (z : ℂ) :
    polarDiagonalBilinear j z 1 1=1 := by simp [polarDiagonalBilinear_apply]

@[simp] theorem polarDiagonalBilinear_cross (j : ℂ → ℝ) (z : ℂ) :
    polarDiagonalBilinear j z 1 I=0 := by simp [polarDiagonalBilinear_apply]

@[simp] theorem polarDiagonalBilinear_angular (j : ℂ → ℝ) (z : ℂ) :
    polarDiagonalBilinear j z I I=(j z)^2 := by simp [polarDiagonalBilinear_apply]

end
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polarDiagonalBilinear_positive
