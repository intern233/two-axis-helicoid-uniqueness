import TwoAxisHelicoid.ChartGaussianShapeIdentity
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-! # Gaussian curvature under arbitrary Euclidean frames -/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Matrix
open scoped Matrix

/-- An orthogonal coordinate change has determinant of square one. -/
theorem spatial_orthogonal_det_sq
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (orth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) :
    (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det ^ 2 = 1 := by
  let A := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  have hA : Aᵀ * A = 1 := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    change L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [orth]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hd := congrArg Matrix.det hA
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using hd

/-- The actual chart Gaussian curvature is unchanged by any Euclidean rigid
motion, including orientation reversal.  No curvature premise is transported by
renaming: this proves equality of the first/second derivative formulae. -/
theorem chartGaussianCurvature_orthogonal_affine {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (orth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) (o : Fin 3 → ℝ) :
    chartGaussianCurvature (fun w => o + L (X w)) z = chartGaussianCurvature X z := by
  let Y := fun w => o + L (X w)
  let d := (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det
  have hd : d ^ 2 = 1 := spatial_orthogonal_det_sq L orth
  have first : fderiv ℝ Y = fun w => L.toContinuousLinearMap.comp (fderiv ℝ X w) := by
    funext w
    rw [show fderiv ℝ Y w = fderiv ℝ (L ∘ X) w from fderiv_const_add o, L.comp_fderiv]
  have second (u v : ℂ) :
      fderiv ℝ (fderiv ℝ Y) z u v = L (fderiv ℝ (fderiv ℝ X) z u v) := by
    rw [first, fderiv_continuousLinearEquiv_comp]
    rfl
  have firstAt (u : ℂ) : fderiv ℝ Y z u = L (fderiv ℝ X z u) := by rw [first]; rfl
  have crossnorm (A B : Fin 3 → ℝ) :
      (L A ⨯₃ L B) ⬝ᵥ (L A ⨯₃ L B) = (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) := by
    simp only [cross_dot_cross, orth]
  have pair (C A B : Fin 3 → ℝ) :
      L C ⬝ᵥ unitCrossNormal (L A) (L B) = d * (C ⬝ᵥ unitCrossNormal A B) := by
    unfold unitCrossNormal
    rw [crossnorm]
    simp only [dotProduct_smul, smul_eq_mul]
    have triple : L C ⬝ᵥ (L A ⨯₃ L B) = (C ⬝ᵥ (A ⨯₃ B)) * d :=
      spatial_triple_product_map L.toLinearEquiv.toLinearMap C A B
    rw [triple]
    change _ = d * _
    ring
  have form (u v : ℂ) :
      chartScalarSecondFundamentalForm Y z u v = d * chartScalarSecondFundamentalForm X z u v := by
    unfold chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, second, firstAt, firstAt]
    exact pair _ _ _
  change chartGaussianCurvature Y z = chartGaussianCurvature X z
  unfold chartGaussianCurvature
  dsimp only
  rw [form, form, form, firstAt, firstAt]
  simp only [orth]
  congr 1
  calc
    (d * chartScalarSecondFundamentalForm X z 1 1) *
        (d * chartScalarSecondFundamentalForm X z I I) -
        (d * chartScalarSecondFundamentalForm X z 1 I) ^ 2 =
        d ^ 2 * (chartScalarSecondFundamentalForm X z 1 1 *
          chartScalarSecondFundamentalForm X z I I -
          (chartScalarSecondFundamentalForm X z 1 I) ^ 2) := by ring
    _ = _ := by rw [hd, one_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spatial_orthogonal_det_sq
#print axioms TwoAxisHelicoid.chartGaussianCurvature_orthogonal_affine
