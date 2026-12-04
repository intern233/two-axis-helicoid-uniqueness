import TwoAxisHelicoid.PaperSpinMarkedWirtingerPart
import Mathlib.LinearAlgebra.Complex.Determinant

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
open scoped Topology ContDiff

theorem spinMark_det (L:ℂ→L[ℝ]ℂ) : LinearMap.det L.toLinearMap=‖spinMarkDz L‖^2-‖spinMarkDbar L‖^2 := by
  rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two,Complex.sq_norm,Complex.sq_norm]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,spinMarkDz,spinMarkDbar,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem spinMark_positive_det_iff (L:ℂ→L[ℝ]ℂ) :
    0<LinearMap.det L.toLinearMap ↔ ‖spinMarkDbar L‖<‖spinMarkDz L‖ := by
  rw [spinMark_det,sub_pos]
  exact sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)

theorem spinMarkPart_smooth : ContDiff ℝ ∞ spinMarkDz := by
  unfold spinMarkDz
  have e (z:ℂ) : ContDiff ℝ ∞ (fun L:ℂ→L[ℝ]ℂ=>L z) := (ContinuousLinearMap.apply ℝ ℂ z).contDiff
  exact ((e 1).sub (contDiff_const.mul (e I))).div_const _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_positive_det_iff
#print axioms TwoAxisHelicoid.Paper.spinMarkPart_smooth
