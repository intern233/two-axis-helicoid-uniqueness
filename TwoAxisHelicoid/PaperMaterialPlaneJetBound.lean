import TwoAxisHelicoid.PaperWeakGraphHessianFullStability
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex
open scoped NormalGraphNorms

theorem material_plane_covector_norm (L:ℂ→L[ℝ]ℝ) : ‖L‖≤|L 1|+|L Complex.I| := by
  apply L.opNorm_le_bound (add_nonneg (abs_nonneg _) (abs_nonneg _))
  intro z
  have split : z=z.re • (1:ℂ)+z.im • Complex.I := by
    simp [Complex.real_smul]
  calc
    ‖L z‖ = |z.re*(L 1)+z.im*(L Complex.I)| := by
      conv_lhs => rw [split,map_add,map_smul,map_smul]
      rfl
    _ ≤ |z.re*(L 1)|+|z.im*(L Complex.I)| := abs_add_le _ _
    _ ≤ ‖z‖*|L 1|+‖z‖*|L Complex.I| := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
    _ = _ := by ring

theorem material_plane_jet_square (φ:ℂ→ℝ) (z:ℂ) :
    ‖graphHeightJet φ z‖^2 ≤ (φ z)^2+2*((fderiv ℝ φ z 1)^2+(fderiv ℝ φ z Complex.I)^2) := by
  let L:=fderiv ℝ φ z
  have h:=material_plane_covector_norm L
  have square:=sq_le_sq₀ (norm_nonneg L) (add_nonneg (abs_nonneg _) (abs_nonneg _)) |>.mpr h
  change (max |φ z| ‖L‖)^2≤(φ z)^2+2*((L 1)^2+(L Complex.I)^2)
  rcases le_total |φ z| ‖L‖ with lo|hi
  · rw [max_eq_right lo]
    nlinarith only [square,sq_abs (L 1),sq_abs (L Complex.I),sq_nonneg (|L 1|-|L Complex.I|),sq_nonneg (φ z)]
  · rw [max_eq_left hi,sq_abs]
    nlinarith only [sq_nonneg (L 1),sq_nonneg (L Complex.I)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_plane_covector_norm
#print axioms TwoAxisHelicoid.Paper.material_plane_jet_square
