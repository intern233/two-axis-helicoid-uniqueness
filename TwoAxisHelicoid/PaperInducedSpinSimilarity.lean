import TwoAxisHelicoid.PaperLemma83
import TwoAxisHelicoid.PaperTorusBiholomorphicSpin
import TwoAxisHelicoid.PaperProperRotation

/-!
# Euclidean Similarity Invariance of the Induced Spin Structure

This module proves that for **any** Riemann surface `Y`, **any** conformal immersion
`X : Y → ℝ³`, **any** positive scale `c > 0`, and **any** Euclidean isometry `U : E3 ≃ᵢ E3`
(orientation-preserving or orientation-reversing):
1. The transformed map `X'(y) = c • U(X(y))` is again a conformal immersion on `Y`.
2. Its induced spin structure `𝓢_{X'}` is smoothly isomorphic as a spin structure to `𝓢_X`.

The proof factors any `U ∈ Isom(ℝ³)` into translation, central inversion `±I`, and Euler
rotations `R_z(α) ∘ R_y(β) ∘ R_z(γ)` in `SO(3)`, and lifts each factor explicitly via constant
`2 × 2` linear combinations of the canonical global spinor sections of `𝓢_X`, followed by
uniqueness of the induced spin structure (`paper_definition_8_1_part_6_unique`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace BigOperators
set_option maxHeartbeats 4000000

section ElementaryLinearAlgebra

/-- Rotation around the `x₃`-axis by angle `θ` in Cartesian coordinates. -/
def rotZVec (θ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1,
    x 2]

/-- Rotation around the `x₂`-axis by angle `θ` in Cartesian coordinates. -/
def rotYVec (θ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * x 0 + Real.sin θ * x 2,
    x 1,
    -Real.sin θ * x 0 + Real.cos θ * x 2]

private theorem rotZVec_0 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotZVec θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl
private theorem rotZVec_1 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotZVec θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
private theorem rotZVec_2 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotZVec θ x 2 = x 2 := rfl

private theorem rotYVec_0 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotYVec θ x 0 = Real.cos θ * x 0 + Real.sin θ * x 2 := rfl
private theorem rotYVec_1 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotYVec θ x 1 = x 1 := rfl
private theorem rotYVec_2 (θ : ℝ) (x : Fin 3 → ℝ) :
    rotYVec θ x 2 = -Real.sin θ * x 0 + Real.cos θ * x 2 := rfl

private def rotZCLM (θ : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := rotZVec θ
      map_add' := fun x y => by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.add_apply, rotZVec_0]; ring
        · simp only [Fin.mk_one, Pi.add_apply, rotZVec_1]; ring
        · simp only [Fin.reduceFinMk, Pi.add_apply, rotZVec_2]
      map_smul' := fun r x => by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotZVec_0]; ring
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotZVec_1]; ring
        · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotZVec_2] }

private def rotYCLM (θ : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := rotYVec θ
      map_add' := fun x y => by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.add_apply, rotYVec_0]; ring
        · simp only [Fin.mk_one, Pi.add_apply, rotYVec_1]
        · simp only [Fin.reduceFinMk, Pi.add_apply, rotYVec_2]; ring
      map_smul' := fun r x => by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotYVec_0]; ring
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotYVec_1]
        · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rotYVec_2]; ring }

private theorem rotZVec_dot (θ : ℝ) (u v : Fin 3 → ℝ) :
    rotZVec θ u ⬝ᵥ rotZVec θ v = u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, rotZVec_0, rotZVec_1, rotZVec_2]
  have hc := Real.cos_sq_add_sin_sq θ
  linear_combination (u 0 * v 0 + u 1 * v 1) * hc

private theorem rotYVec_dot (θ : ℝ) (u v : Fin 3 → ℝ) :
    rotYVec θ u ⬝ᵥ rotYVec θ v = u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, rotYVec_0, rotYVec_1, rotYVec_2]
  have hc := Real.cos_sq_add_sin_sq θ
  linear_combination (u 0 * v 0 + u 2 * v 2) * hc

private theorem cross_0 (u v : Fin 3 → ℝ) : (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 := rfl
private theorem cross_1 (u v : Fin 3 → ℝ) : (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 := rfl
private theorem cross_2 (u v : Fin 3 → ℝ) : (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := rfl

private theorem rotZVec_cross (θ : ℝ) (u v : Fin 3 → ℝ) :
    rotZVec θ u ⨯₃ rotZVec θ v = rotZVec θ (u ⨯₃ v) := by
  have hc := Real.cos_sq_add_sin_sq θ
  ext j; fin_cases j
  · simp only [Fin.zero_eta, cross_0, cross_1, rotZVec_0, rotZVec_1, rotZVec_2]; ring
  · simp only [Fin.mk_one, cross_0, cross_1, rotZVec_0, rotZVec_1, rotZVec_2]; ring
  · simp only [Fin.reduceFinMk, cross_2, rotZVec_0, rotZVec_1, rotZVec_2]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hc

private theorem rotYVec_cross (θ : ℝ) (u v : Fin 3 → ℝ) :
    rotYVec θ u ⨯₃ rotYVec θ v = rotYVec θ (u ⨯₃ v) := by
  have hc := Real.cos_sq_add_sin_sq θ
  ext j; fin_cases j
  · simp only [Fin.zero_eta, cross_0, cross_2, rotYVec_0, rotYVec_1, rotYVec_2]; ring
  · simp only [Fin.mk_one, cross_1, rotYVec_0, rotYVec_1, rotYVec_2]
    linear_combination (u 2 * v 0 - u 0 * v 2) * hc
  · simp only [Fin.reduceFinMk, cross_0, cross_2, rotYVec_0, rotYVec_1, rotYVec_2]; ring

private theorem rotZVec_neg_comp (θ : ℝ) (x : Fin 3 → ℝ) :
    rotZVec (-θ) (rotZVec θ x) = x := by
  have hc := Real.cos_sq_add_sin_sq θ
  ext j; fin_cases j
  · simp only [Fin.zero_eta, rotZVec_0, rotZVec_1, Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * hc
  · simp only [Fin.mk_one, rotZVec_0, rotZVec_1, Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * hc
  · rfl

private theorem rotZVec_comp_neg (θ : ℝ) (x : Fin 3 → ℝ) :
    rotZVec θ (rotZVec (-θ) x) = x := by
  simpa using rotZVec_neg_comp (-θ) x

private theorem rotYVec_neg_comp (θ : ℝ) (x : Fin 3 → ℝ) :
    rotYVec (-θ) (rotYVec θ x) = x := by
  have hc := Real.cos_sq_add_sin_sq θ
  ext j; fin_cases j
  · simp only [Fin.zero_eta, rotYVec_0, rotYVec_2, Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * hc
  · rfl
  · simp only [Fin.reduceFinMk, rotYVec_0, rotYVec_2, Real.cos_neg, Real.sin_neg]
    linear_combination x 2 * hc

private theorem rotYVec_comp_neg (θ : ℝ) (x : Fin 3 → ℝ) :
    rotYVec θ (rotYVec (-θ) x) = x := by
  simpa using rotYVec_neg_comp (-θ) x

/-- Every orthogonal linear map `R : E3 ≃ₗᵢ[ℝ] E3` has determinant `±1`. -/
theorem paperRotationDeterminant_eq_one_or_neg_one (R : E3 ≃ₗᵢ[ℝ] E3) :
    paperRotationDeterminant R = 1 ∨ paperRotationDeterminant R = -1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix' (paperRotationCoordinates R).toLinearEquiv.toLinearMap
  have hMtM : Mᵀ * M = 1 := by
    ext i j
    have hmul : (Mᵀ * M) i j =
        (paperRotationCoordinates R (Pi.single i 1)) ⬝ᵥ
        (paperRotationCoordinates R (Pi.single j 1)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, M,
        LinearMap.toMatrix'_apply]
      rfl
    rw [hmul, paperRotationCoordinates_inner]
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  have hdet2 : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hMtM]
      _ = 1 := Matrix.det_one
  exact sq_eq_one_iff.mp hdet2

private theorem paperRotationDeterminant_neg (R : E3 ≃ₗᵢ[ℝ] E3) :
    paperRotationDeterminant (R.trans (LinearIsometryEquiv.neg ℝ)) = -paperRotationDeterminant R := by
  unfold paperRotationDeterminant
  have hmat : LinearMap.toMatrix'
      (paperRotationCoordinates (R.trans (LinearIsometryEquiv.neg ℝ))).toLinearEquiv.toLinearMap =
      -LinearMap.toMatrix' (paperRotationCoordinates R).toLinearEquiv.toLinearMap := by
    ext i j
    simp [LinearMap.toMatrix'_apply, paperRotationCoordinates, paperCartesianCoordinates]
  rw [hmat, Matrix.det_neg, Fintype.card_fin]
  ring

private theorem basis_vec_dot_self (j : Fin 3) :
    (Pi.single j (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (Pi.single j 1) = 1 := by
  fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]

private theorem basis_vec_dot_ne {i j : Fin 3} (h : i ≠ j) :
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (Pi.single j 1) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [dotProduct, Fin.sum_univ_three]

private theorem basis_vec_cross_20 :
    (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ⨯₃ (Pi.single (0 : Fin 3) 1) =
    Pi.single (1 : Fin 3) 1 := by
  ext j; fin_cases j
  · simp [cross_0]
  · simp [cross_1]
  · simp [cross_2]

/-- Euler `ZYZ` decomposition for every proper orthogonal transformation `R : E3 ≃ₗᵢ[ℝ] E3`
with `paperRotationDeterminant R = 1`. -/
theorem euler_zyz_decomposition (R : E3 ≃ₗᵢ[ℝ] E3) (hR : paperRotationDeterminant R = 1) :
    ∃ α β γ : ℝ, ∀ x : Fin 3 → ℝ,
      paperRotationCoordinates R x = rotZVec α (rotYVec β (rotZVec γ x)) := by
  let T := paperRotationCoordinates R
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  let e₁ : Fin 3 → ℝ := Pi.single 1 1
  let e₂ : Fin 3 → ℝ := Pi.single 2 1
  let u : Fin 3 → ℝ := T e₂
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := paperRotationCoordinates_inner R e₂ e₂
    rw [basis_vec_dot_self] at h
    simpa only [dotProduct, Fin.sum_univ_three, sq, u, T] using h
  have hu2_le : |u 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  let β : ℝ := Real.arccos (u 2)
  have hcosβ : Real.cos β = u 2 := Real.cos_arccos (abs_le.mp hu2_le).1 (abs_le.mp hu2_le).2
  have hsinβ : Real.sin β = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
    rw [Real.sin_arccos]
    congr 1
    linarith
  let w : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * I
  let α : ℝ := Complex.arg w
  have hw_norm : ‖w‖ = Real.sin β := by
    rw [hsinβ, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [w, sq]
  have hsin_cos : Real.sin β * Real.cos α = u 0 := by
    by_cases hw0 : w = 0
    · have h0 : u 0 = 0 := by simpa [w] using congrArg Complex.re hw0
      have h1 : u 1 = 0 := by simpa [w] using congrArg Complex.im hw0
      rw [hsinβ, h0, h1]; simp
    · rw [← hw_norm, Complex.cos_arg hw0]
      have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      field_simp [hne]
      simp [w]
  have hsin_sin : Real.sin β * Real.sin α = u 1 := by
    by_cases hw0 : w = 0
    · have h0 : u 0 = 0 := by simpa [w] using congrArg Complex.re hw0
      have h1 : u 1 = 0 := by simpa [w] using congrArg Complex.im hw0
      rw [hsinβ, h0, h1]; simp
    · rw [← hw_norm, Complex.sin_arg]
      have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      field_simp [hne]
      simp [w]
  have hZY_e2 : rotZVec α (rotYVec β e₂) = u := by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, rotZVec_0, rotYVec_0, rotYVec_1, e₂, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one, sub_zero]
      linarith [hsin_cos]
    · simp only [Fin.mk_one, rotZVec_1, rotYVec_0, rotYVec_1, e₂, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero]
      linarith [hsin_sin]
    · simp only [Fin.reduceFinMk, rotZVec_2, rotYVec_2, e₂, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one]
      exact hcosβ
  let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => rotYVec (-β) (rotZVec (-α) (T x))
  have hS_dot (x y : Fin 3 → ℝ) : S x ⬝ᵥ S y = x ⬝ᵥ y := by
    change rotYVec (-β) (rotZVec (-α) (T x)) ⬝ᵥ rotYVec (-β) (rotZVec (-α) (T y)) = x ⬝ᵥ y
    rw [rotYVec_dot, rotZVec_dot, paperRotationCoordinates_inner]
  have hS_cross (x y : Fin 3 → ℝ) : S x ⨯₃ S y = S (x ⨯₃ y) := by
    change rotYVec (-β) (rotZVec (-α) (T x)) ⨯₃ rotYVec (-β) (rotZVec (-α) (T y)) =
      rotYVec (-β) (rotZVec (-α) (T (x ⨯₃ y)))
    rw [rotYVec_cross, rotZVec_cross, paperRotationCoordinates_cross R hR]
  have hS_e2 : S e₂ = e₂ := by
    change rotYVec (-β) (rotZVec (-α) u) = e₂
    rw [← hZY_e2, rotZVec_neg_comp, rotYVec_neg_comp]
  let a : Fin 3 → ℝ := S e₀
  have ha2 : a 2 = 0 := by
    have h := hS_dot e₀ e₂
    rw [basis_vec_dot_ne (by decide : (0 : Fin 3) ≠ 2), hS_e2] at h
    simpa only [dotProduct, Fin.sum_univ_three, e₂, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_add, mul_one, a] using h
  have ha_norm : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h := hS_dot e₀ e₀
    rw [basis_vec_dot_self] at h
    have h' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      simpa only [dotProduct, Fin.sum_univ_three, sq, a] using h
    rw [ha2] at h'
    linarith
  let wa : ℂ := (a 0 : ℂ) + (a 1 : ℂ) * I
  let γ : ℝ := Complex.arg wa
  have hwa_norm : ‖wa‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [wa, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [show a 0 * a 0 + a 1 * a 1 = 1 by nlinarith [ha_norm], Real.sqrt_one]
  have hwa_ne : wa ≠ 0 := norm_ne_zero_iff.mp (by rw [hwa_norm]; norm_num)
  have hcosγ : Real.cos γ = a 0 := by
    rw [Complex.cos_arg hwa_ne, hwa_norm, div_one]
    simp [wa]
  have hsinγ : Real.sin γ = a 1 := by
    rw [Complex.sin_arg, hwa_norm, div_one]
    simp [wa]
  have hS_e0 : S e₀ = rotZVec γ e₀ := by
    ext j; fin_cases j
    · simp [rotZVec_0, e₀, hcosγ, a]
    · simp [rotZVec_1, e₀, hsinγ, a]
    · simp [rotZVec_2, e₀, ha2, a]
  have hS_e1 : S e₁ = rotZVec γ e₁ := by
    have h1 : S e₁ = S e₂ ⨯₃ S e₀ := by rw [hS_cross, basis_vec_cross_20]
    rw [h1, hS_e2, hS_e0]
    ext j; fin_cases j
    · simp [cross_0, rotZVec_0, rotZVec_1, rotZVec_2, e₀, e₁, e₂]
    · simp [cross_1, rotZVec_0, rotZVec_1, rotZVec_2, e₀, e₁, e₂]
    · simp [cross_2, rotZVec_0, rotZVec_1, rotZVec_2, e₀, e₁, e₂]
  have hS_eq (x : Fin 3 → ℝ) : S x = rotZVec γ x := by
    have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      ext j; fin_cases j <;> simp [e₀, e₁, e₂]
    have hS_lin : S x = x 0 • S e₀ + x 1 • S e₁ + x 2 • S e₂ := by
      have h1 : S = fun y => rotYCLM (-β) (rotZCLM (-α) (T y)) := rfl
      rw [h1]
      conv_lhs => rw [hx]
      simp only [map_add, map_smul]
    have hZ_lin : rotZVec γ x = x 0 • rotZVec γ e₀ + x 1 • rotZVec γ e₁ + x 2 • rotZVec γ e₂ := by
      change rotZCLM γ x = x 0 • rotZCLM γ e₀ + x 1 • rotZCLM γ e₁ + x 2 • rotZCLM γ e₂
      conv_lhs => rw [hx]
      simp only [map_add, map_smul]
    have hZ_e2 : rotZVec γ e₂ = e₂ := by
      ext j; fin_cases j <;> simp [rotZVec_0, rotZVec_1, rotZVec_2, e₂]
    rw [hS_lin, hZ_lin, hS_e0, hS_e1, hS_e2, hZ_e2]
  refine ⟨α, β, γ, fun x => ?_⟩
  have h := hS_eq x
  change rotYVec (-β) (rotZVec (-α) (T x)) = rotZVec γ x at h
  calc T x = rotZVec α (rotZVec (-α) (T x)) := (rotZVec_comp_neg α _).symm
    _ = rotZVec α (rotYVec β (rotYVec (-β) (rotZVec (-α) (T x)))) := by rw [rotYVec_comp_neg]
    _ = rotZVec α (rotYVec β (rotZVec γ x)) := by rw [h]

end ElementaryLinearAlgebra

section ConformalAndSpinTransport

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private theorem smooth_section_linear_comb {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) (a b : ℂ) :
    ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y => (⟨y, a • inducedSpinSection X hX 0 y + b • inducedSpinSection X hX 1 y⟩ :
        Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) := by
  intro y₀
  let e := trivializationAt ℂ (InducedSpinFiber X hX) y₀
  have h0 := (Bundle.contMDiffAt_totalSpace.mp
    ((inducedSpinSection_smooth X hX 0).contMDiffAt (x := y₀))).2
  have h1 := (Bundle.contMDiffAt_totalSpace.mp
    ((inducedSpinSection_smooth X hX 1).contMDiffAt (x := y₀))).2
  have ha : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => a * z)
      (e ⟨y₀, inducedSpinSection X hX 0 y₀⟩).2 :=
    (contDiffAt_const.mul contDiffAt_id).contMDiffAt
  have hb : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => b * z)
      (e ⟨y₀, inducedSpinSection X hX 1 y₀⟩).2 :=
    (contDiffAt_const.mul contDiffAt_id).contMDiffAt
  have hsum : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun y => a * (e ⟨y, inducedSpinSection X hX 0 y⟩).2 +
        b * (e ⟨y, inducedSpinSection X hX 1 y⟩).2) y₀ :=
    (ha.comp y₀ h0).add (hb.comp y₀ h1)
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ _ y₀)] with y hy
  have hlin := e.linear ℂ hy
  have hadd := hlin.map_add (a • inducedSpinSection X hX 0 y) (b • inducedSpinSection X hX 1 y)
  have hsm0 := hlin.map_smul a (inducedSpinSection X hX 0 y)
  have hsm1 := hlin.map_smul b (inducedSpinSection X hX 1 y)
  change (e ⟨y, a • inducedSpinSection X hX 0 y + b • inducedSpinSection X hX 1 y⟩).2 =
    a * (e ⟨y, inducedSpinSection X hX 0 y⟩).2 + b * (e ⟨y, inducedSpinSection X hX 1 y⟩).2
  rw [hadd, hsm0, hsm1]
  rfl

private theorem inducedSpin_quad_formula {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) (y : Y) (u v : InducedSpinFiber X hX y) :
    let η := spinSquareFiber (inducedSpinSquare X hX) y (1 : ℂ)
    let u' : ℂ := u
    let v' : ℂ := v
    cotangentPairForm (InducedSpinFiber X hX) (spinSquareFiber (inducedSpinSquare X hX)) y
      ![u, v] =
    ![(u' ^ 2 - v' ^ 2) • η,
      (I * (u' ^ 2 + v' ^ 2)) • η,
      (2 * u' * v') • η] := by
  intro η u' v'
  have hsq := (inducedSpinSquare_isSurfaceSpinSquare X hX).2.1 y
  let e1 : InducedSpinFiber X hX y := (1 : ℂ)
  have hval (z : ℂ) : spinSquareFiber (inducedSpinSquare X hX) y z = z ^ 2 • η := by
    have h := hsq z e1
    have h1 : z • e1 = (z : InducedSpinFiber X hX y) := mul_one z
    rw [h1] at h
    exact h
  funext j; fin_cases j
  · apply ContinuousLinearMap.ext; intro w
    change (spinSquareFiber (inducedSpinSquare X hX) y u' -
        spinSquareFiber (inducedSpinSquare X hX) y v') w = ((u' ^ 2 - v' ^ 2) • η) w
    rw [hval u', hval v']
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · apply ContinuousLinearMap.ext; intro w
    change (I • (spinSquareFiber (inducedSpinSquare X hX) y u' +
        spinSquareFiber (inducedSpinSquare X hX) y v')) w = ((I * (u' ^ 2 + v' ^ 2)) • η) w
    rw [hval u', hval v']
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · apply ContinuousLinearMap.ext; intro w
    change ((1 / 2 : ℂ) • (spinSquareFiber (inducedSpinSquare X hX) y (u' + v') -
        spinSquareFiber (inducedSpinSquare X hX) y (u' - v'))) w = ((2 * u' * v') • η) w
    rw [hval (u' + v'), hval (u' - v')]
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring

private theorem conformalImmersion_comp_affine {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X)
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (v₀ : Fin 3 → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hdot : ∀ u v : Fin 3 → ℝ, L u ⬝ᵥ L v = c ^ 2 * (u ⬝ᵥ v)) :
    IsConformalSurfaceImmersion (fun y => L (X y) + v₀) := by
  have hfderiv (q : Y) (z : ℂ) (hz : z ∈ (chartAt ℂ q).target) :
      HasFDerivAt ((fun y => L (X y) + v₀) ∘ (chartAt ℂ q).symm)
        (L.comp (fderiv ℝ (X ∘ (chartAt ℂ q).symm) z)) z := by
    have hd : DifferentiableAt ℝ (X ∘ (chartAt ℂ q).symm) z :=
      (hX.1 q z hz).1.differentiableAt (by simp)
    exact (L.hasFDerivAt.comp z hd.hasFDerivAt).add_const v₀
  have hLinj : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    have h := hdot (u - v) (u - v)
    rw [map_sub, huv, sub_self, dotProduct_zero] at h
    nlinarith [sq_pos_of_pos hc]
  refine ⟨fun q z hz => ?_, fun q z hz => ?_⟩
  · have hr := hX.1 q z hz
    have hsm : ContDiffAt ℝ ∞ ((fun y => L (X y) + v₀) ∘ (chartAt ℂ q).symm) z :=
      (L.contDiff.contDiffAt.comp z hr.1).add contDiffAt_const
    refine ⟨hsm, ?_⟩
    rw [(hfderiv q z hz).fderiv]
    exact hLinj.comp hr.2
  · have hc0 := hX.2 q z hz
    have hfd_j (j : Fin 3) (v : ℂ) :
        fderiv ℝ (fun w => ((fun y => L (X y) + v₀) ∘ (chartAt ℂ q).symm) w j) z v =
        L (fderiv ℝ (X ∘ (chartAt ℂ q).symm) z v) j := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp z
        (hfderiv q z hz)).fderiv
      exact congrArg (fun f : ℂ →L[ℝ] ℝ => f v) h1
    have hfd_orig (j : Fin 3) (v : ℂ) :
        fderiv ℝ (fun w => (X ∘ (chartAt ℂ q).symm) w j) z v =
        fderiv ℝ (X ∘ (chartAt ℂ q).symm) z v j := by
      have hd : DifferentiableAt ℝ (X ∘ (chartAt ℂ q).symm) z :=
        (hX.1 q z hz).1.differentiableAt (by simp)
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
      exact congrArg (fun f : ℂ →L[ℝ] ℝ => f v) h1
    let d1 : Fin 3 → ℝ := fderiv ℝ (X ∘ (chartAt ℂ q).symm) z 1
    let dI : Fin 3 → ℝ := fderiv ℝ (X ∘ (chartAt ℂ q).symm) z I
    have hdot11 : L d1 ⬝ᵥ L d1 = c ^ 2 * (d1 ⬝ᵥ d1) := hdot d1 d1
    have hdotII : L dI ⬝ᵥ L dI = c ^ 2 * (dI ⬝ᵥ dI) := hdot dI dI
    have hdot1I : L d1 ⬝ᵥ L dI = c ^ 2 * (d1 ⬝ᵥ dI) := hdot d1 dI
    unfold ConformalCoordinateDerivatives at hc0 ⊢
    simp only [hfd_j, hfd_orig, Fin.sum_univ_three] at hc0 ⊢
    simp only [dotProduct, Fin.sum_univ_three] at hdot11 hdotII hdot1I
    constructor
    · nlinarith [hdot11, hdotII, hc0.1]
    · nlinarith [hdot1I, hc0.2]

private theorem surfacePartialX_comp_affine {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X)
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (v₀ : Fin 3 → ℝ) (y : Y) (j : Fin 3) (v : ℂ) :
    surfacePartialX (fun b => L (X b) + v₀) y j v =
      ∑ k : Fin 3, (L (Pi.single k 1) j : ℂ) * surfacePartialX X y k v := by
  have hmdX : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X y :=
    conformalSurfaceMap_mdifferentiable hX y
  have hmdAff : MDifferentiableAt 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ)
      (fun x : Fin 3 → ℝ => L x + v₀) (X y) :=
    (L.hasFDerivAt.add (hasFDerivAt_const v₀ (X y))).differentiableAt.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (fun b => L (X b) + v₀) y =
      L.comp (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X y) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,Fin 3 → ℝ)) (I'' := 𝓘(ℝ,Fin 3 → ℝ))
      y hmdAff hmdX
    have h2 : mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) (fun x : Fin 3 → ℝ => L x + v₀) (X y) = L := by
      have hf : HasFDerivAt (fun x : Fin 3 → ℝ => L x + v₀) L (X y) :=
        L.hasFDerivAt.add_const v₀
      apply ContinuousLinearMap.ext
      intro u
      rw [mfderiv_eq_fderiv, hf.fderiv]
      rfl
    rw [h2] at h1
    exact h1
  have hLexp (w : Fin 3 → ℝ) : L w j = ∑ k : Fin 3, L (Pi.single k 1) j * w k := by
    have hw : w = ∑ k : Fin 3, w k • (Pi.single k 1 : Fin 3 → ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  let w₁ : Fin 3 → ℝ := (show ℂ →L[ℝ] (Fin 3 → ℝ) from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X y) v
  let w₂ : Fin 3 → ℝ := (show ℂ →L[ℝ] (Fin 3 → ℝ) from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X y) (I * v)
  have e1 := hLexp w₁
  have e2 := hLexp w₂
  rw [surfacePartialX_apply, hcomp]
  change ((L w₁ j : ℂ) - I * (L w₂ j : ℂ)) / 2 =
    ∑ k : Fin 3, (L (Pi.single k 1) j : ℂ) * surfacePartialX X y k v
  rw [e1, e2]
  simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul, surfacePartialX_apply]
  change (((L (Pi.single 0 1) j : ℂ) * (w₁ 0 : ℂ) + (L (Pi.single 1 1) j : ℂ) * (w₁ 1 : ℂ) +
      (L (Pi.single 2 1) j : ℂ) * (w₁ 2 : ℂ)) -
      I * ((L (Pi.single 0 1) j : ℂ) * (w₂ 0 : ℂ) + (L (Pi.single 1 1) j : ℂ) * (w₂ 1 : ℂ) +
      (L (Pi.single 2 1) j : ℂ) * (w₂ 2 : ℂ))) / 2 =
    (L (Pi.single 0 1) j : ℂ) * (((w₁ 0 : ℂ) - I * (w₂ 0 : ℂ)) / 2) +
    (L (Pi.single 1 1) j : ℂ) * (((w₁ 1 : ℂ) - I * (w₂ 1 : ℂ)) / 2) +
    (L (Pi.single 2 1) j : ℂ) * (((w₁ 2 : ℂ) - I * (w₂ 2 : ℂ)) / 2)
  ring

private theorem inducedSpin_lift_affine {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X)
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (v₀ : Fin 3 → ℝ)
    (hX' : IsConformalSurfaceImmersion (fun y => L (X y) + v₀))
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ)
    (hpoly : ∀ u v : ℂ,
      let p : Fin 3 → ℂ := ![u ^ 2 - v ^ 2, I * (u ^ 2 + v ^ 2), 2 * u * v]
      let t₀ := a₁₁ * u + a₁₂ * v
      let t₁ := a₂₁ * u + a₂₂ * v
      (t₀ ^ 2 - t₁ ^ 2 = ∑ k : Fin 3, (L (Pi.single k 1) 0 : ℂ) * p k) ∧
      (I * (t₀ ^ 2 + t₁ ^ 2) = ∑ k : Fin 3, (L (Pi.single k 1) 1 : ℂ) * p k) ∧
      (2 * t₀ * t₁ = ∑ k : Fin 3, (L (Pi.single k 1) 2 : ℂ) * p k)) :
    SurfaceSpinIsomorphic
      (InducedSpinFiber (fun y => L (X y) + v₀) hX')
      (InducedSpinFiber X hX)
      (inducedSpinSquare (fun y => L (X y) + v₀) hX')
      (inducedSpinSquare X hX) := by
  let T : Fin 2 → ∀ y, InducedSpinFiber X hX y :=
    ![fun y => a₁₁ • inducedSpinSection X hX 0 y + a₁₂ • inducedSpinSection X hX 1 y,
      fun y => a₂₁ • inducedSpinSection X hX 0 y + a₂₂ • inducedSpinSection X hX 1 y]
  have hT_sm : ∀ i, ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y => (⟨y, T i y⟩ : Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) := by
    intro i; fin_cases i
    · exact smooth_section_linear_comb hX a₁₁ a₁₂
    · exact smooth_section_linear_comb hX a₂₁ a₂₂
  apply paper_definition_8_1_part_6_unique hX' (InducedSpinFiber X hX)
    (inducedSpinSquare X hX) (inducedSpinSquare_isSurfaceSpinSquare X hX) T hT_sm
  intro y
  let s₀ : ℂ := inducedSpinSection X hX 0 y
  let s₁ : ℂ := inducedSpinSection X hX 1 y
  let η := spinSquareFiber (inducedSpinSquare X hX) y (1 : ℂ)
  have hS_lift := inducedSpinSection_lifts_partialX X hX y
  have hS_quad := inducedSpin_quad_formula hX y (inducedSpinSection X hX 0 y)
    (inducedSpinSection X hX 1 y)
  have hS_pair : (fun i => inducedSpinSection X hX i y) =
      ![inducedSpinSection X hX 0 y, inducedSpinSection X hX 1 y] := by
    ext i; fin_cases i <;> rfl
  have hT_pair : (fun i => T i y) = ![T 0 y, T 1 y] := by
    ext i; fin_cases i <;> rfl
  have hT_quad := inducedSpin_quad_formula hX y (T 0 y) (T 1 y)
  have hpx (k : Fin 3) (v : ℂ) :
      surfacePartialX X y k v =
        (![s₀ ^ 2 - s₁ ^ 2, I * (s₀ ^ 2 + s₁ ^ 2), 2 * s₀ * s₁] k) * η v := by
    have h1 := congrFun hS_lift k
    rw [hS_pair] at h1
    have h2 := congrFun hS_quad k
    have h3 : surfacePartialX X y k =
        (![s₀ ^ 2 - s₁ ^ 2, I * (s₀ ^ 2 + s₁ ^ 2), 2 * s₀ * s₁] k) • η := by
      rw [← h1]
      fin_cases k <;> exact h2
    exact congrArg (fun f : ℂ →L[ℂ] ℂ => f v) h3
  obtain ⟨hp0, hp1, hp2⟩ := hpoly s₀ s₁
  funext j
  apply ContinuousLinearMap.ext
  intro v
  rw [hT_pair]
  have hpx' (k : Fin 3) : surfacePartialX X y k v =
      (![s₀ ^ 2 - s₁ ^ 2, I * (s₀ ^ 2 + s₁ ^ 2), 2 * s₀ * s₁] k) * η v := hpx k v
  have haff := surfacePartialX_comp_affine hX L v₀ y j v
  change (cotangentPairForm (InducedSpinFiber X hX) (spinSquareFiber (inducedSpinSquare X hX)) y
      ![T 0 y, T 1 y] j) v = (surfacePartialX (fun b => L (X b) + v₀) y j) v
  rw [haff]
  simp only [hpx']
  fin_cases j
  · have hTj := congrArg (fun f : SurfaceCanonicalFiber y => f v) (congrFun hT_quad 0)
    change (cotangentPairForm (InducedSpinFiber X hX) (spinSquareFiber (inducedSpinSquare X hX)) y
      ![T 0 y, T 1 y] 0) v = _
    rw [hTj]
    change ((a₁₁ * s₀ + a₁₂ * s₁) ^ 2 - (a₂₁ * s₀ + a₂₂ * s₁) ^ 2) * η v = _
    rw [hp0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simp only [Fin.zero_eta]; ring
  · have hTj := congrArg (fun f : SurfaceCanonicalFiber y => f v) (congrFun hT_quad 1)
    change (cotangentPairForm (InducedSpinFiber X hX) (spinSquareFiber (inducedSpinSquare X hX)) y
      ![T 0 y, T 1 y] 1) v = _
    rw [hTj]
    change (I * ((a₁₁ * s₀ + a₁₂ * s₁) ^ 2 + (a₂₁ * s₀ + a₂₂ * s₁) ^ 2)) * η v = _
    rw [hp1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simp only [Fin.mk_one]; ring
  · have hTj := congrArg (fun f : SurfaceCanonicalFiber y => f v) (congrFun hT_quad 2)
    change (cotangentPairForm (InducedSpinFiber X hX) (spinSquareFiber (inducedSpinSquare X hX)) y
      ![T 0 y, T 1 y] 2) v = _
    rw [hTj]
    change (2 * (a₁₁ * s₀ + a₁₂ * s₁) * (a₂₁ * s₀ + a₂₂ * s₁)) * η v = _
    rw [hp2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simp only [Fin.reduceFinMk]; ring

/-- Positive scaling + translation preserves the induced spin structure. -/
theorem inducedSpin_posScale_translate_invariant {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) {c : ℝ} (hc : 0 < c) (v₀ : Fin 3 → ℝ) :
    let X' : Y → Fin 3 → ℝ := fun y => (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (X y) + v₀
    ∃ hX' : IsConformalSurfaceImmersion X',
      SurfaceSpinIsomorphic (InducedSpinFiber X' hX') (InducedSpinFiber X hX)
        (inducedSpinSquare X' hX') (inducedSpinSquare X hX) := by
  intro X'
  let L := c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hX' : IsConformalSurfaceImmersion X' :=
    conformalImmersion_comp_affine hX L v₀ hc (fun u v => by
      simp [L, dotProduct, Fin.sum_univ_three]; ring)
  refine ⟨hX', inducedSpin_lift_affine hX L v₀ hX' ((Real.sqrt c : ℝ) : ℂ) 0 0
    ((Real.sqrt c : ℝ) : ℂ) (fun u v => ?_)⟩
  have hsq : ((Real.sqrt c : ℝ) : ℂ) ^ 2 = (c : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]
  simp only [Fin.sum_univ_three, L, _root_.smul_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte, mul_one,
    mul_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u ^ 2 - v ^ 2) * hsq
  · linear_combination I * (u ^ 2 + v ^ 2) * hsq
  · linear_combination (2 * u * v) * hsq

/-- Central inversion `-I` preserves the induced spin structure. -/
theorem inducedSpin_neg_invariant {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) :
    let X' : Y → Fin 3 → ℝ := fun y => (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (X y) + 0
    ∃ hX' : IsConformalSurfaceImmersion X',
      SurfaceSpinIsomorphic (InducedSpinFiber X' hX') (InducedSpinFiber X hX)
        (inducedSpinSquare X' hX') (inducedSpinSquare X hX) := by
  intro X'
  let L := -ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hX' : IsConformalSurfaceImmersion X' :=
    conformalImmersion_comp_affine hX L 0 one_pos (fun u v => by
      simp [L, dotProduct, Fin.sum_univ_three])
  refine ⟨hX', inducedSpin_lift_affine hX L 0 hX' I 0 0 I (fun u v => ?_)⟩
  simp only [Fin.sum_univ_three, L, _root_.neg_apply, ContinuousLinearMap.id_apply,
    Pi.neg_apply, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte, neg_zero,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_mul, add_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u ^ 2 - v ^ 2) * Complex.I_sq
  · linear_combination I * (u ^ 2 + v ^ 2) * Complex.I_sq
  · linear_combination (2 * u * v) * Complex.I_sq

/-- Rotation around the `x₃`-axis preserves the induced spin structure. -/
theorem inducedSpin_rotZ_invariant {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) (θ : ℝ) :
    let X' : Y → Fin 3 → ℝ := fun y => rotZCLM θ (X y) + 0
    ∃ hX' : IsConformalSurfaceImmersion X',
      SurfaceSpinIsomorphic (InducedSpinFiber X' hX') (InducedSpinFiber X hX)
        (inducedSpinSquare X' hX') (inducedSpinSquare X hX) := by
  intro X'
  have hX' : IsConformalSurfaceImmersion X' :=
    conformalImmersion_comp_affine hX (rotZCLM θ) 0 one_pos (fun u v => by
      change rotZVec θ u ⬝ᵥ rotZVec θ v = 1 ^ 2 * (u ⬝ᵥ v)
      rw [one_pow, one_mul]
      exact rotZVec_dot θ u v)
  let a := Complex.exp (-I * ((θ / 2 : ℝ) : ℂ))
  let d := Complex.exp (I * ((θ / 2 : ℝ) : ℂ))
  have ha2 : a ^ 2 = (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) := by
    have h1 : a ^ 2 = Complex.exp (-(θ : ℂ) * I) := by
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hd2 : d ^ 2 = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
    have h1 : d ^ 2 = Complex.exp ((θ : ℂ) * I) := by
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have had : a * d = 1 := by
    rw [← Complex.exp_add]
    have h0 : -I * ((θ / 2 : ℝ) : ℂ) + I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  refine ⟨hX', inducedSpin_lift_affine hX (rotZCLM θ) 0 hX' a 0 0 d (fun u v => ?_)⟩
  simp only [Fin.sum_univ_three, rotZCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, rotZVec_0, rotZVec_1, rotZVec_2, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u ^ 2 * ha2 - v ^ 2 * hd2
  · linear_combination I * u ^ 2 * ha2 + I * v ^ 2 * hd2 -
      ((Real.sin θ : ℂ) * (u ^ 2 - v ^ 2)) * Complex.I_sq
  · linear_combination (2 * u * v) * had

/-- Rotation around the `x₂`-axis preserves the induced spin structure. -/
theorem inducedSpin_rotY_invariant {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) (θ : ℝ) :
    let X' : Y → Fin 3 → ℝ := fun y => rotYCLM θ (X y) + 0
    ∃ hX' : IsConformalSurfaceImmersion X',
      SurfaceSpinIsomorphic (InducedSpinFiber X' hX') (InducedSpinFiber X hX)
        (inducedSpinSquare X' hX') (inducedSpinSquare X hX) := by
  intro X'
  have hX' : IsConformalSurfaceImmersion X' :=
    conformalImmersion_comp_affine hX (rotYCLM θ) 0 one_pos (fun u v => by
      change rotYVec θ u ⬝ᵥ rotYVec θ v = 1 ^ 2 * (u ⬝ᵥ v)
      rw [one_pow, one_mul]
      exact rotYVec_dot θ u v)
  let c : ℂ := (Real.cos (θ / 2) : ℂ)
  let s : ℂ := (Real.sin (θ / 2) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hcos : c ^ 2 - s ^ 2 = (Real.cos θ : ℂ) := by
    dsimp only [c, s]
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have h1 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    exact_mod_cast h1
  have hsin : 2 * s * c = (Real.sin θ : ℂ) := by
    dsimp only [c, s]
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact_mod_cast h.symm
  refine ⟨hX', inducedSpin_lift_affine hX (rotYCLM θ) 0 hX' c s (-s) c (fun u v => ?_)⟩
  simp only [Fin.sum_univ_three, rotYCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, rotYVec_0, rotYVec_1, rotYVec_2, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero,
    Complex.ofReal_one, Complex.ofReal_neg]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (u ^ 2 - v ^ 2) * hcos + (2 * u * v) * hsin
  · linear_combination I * (u ^ 2 + v ^ 2) * hcs
  · linear_combination -(u ^ 2 - v ^ 2) * hsin + (2 * u * v) * hcos

/-- **Main similarity-invariance theorem**: for **any** Riemann surface `Y`, **any** conformal
immersion `X : Y → ℝ³`, **any** positive scale `c > 0`, and **any** Euclidean isometry
`U : E3 ≃ᵢ E3`, the transformed map `X'(y) = c • U(X(y))` is a conformal immersion on `Y`
whose induced spin structure `𝓢_{X'}` is smoothly spin-isomorphic to `𝓢_X`. -/
theorem inducedSpin_similarity_invariant {X : Y → Fin 3 → ℝ}
    (hX : IsConformalSurfaceImmersion X) {c : ℝ} (hc : 0 < c) (U : E3 ≃ᵢ E3) :
    let X' : Y → Fin 3 → ℝ := fun y => WithLp.ofLp (c • U (coordinateToEuclidean (X y)))
    ∃ hX' : IsConformalSurfaceImmersion X',
      SurfaceSpinIsomorphic (InducedSpinFiber X' hX') (InducedSpinFiber X hX)
        (inducedSpinSquare X' hX') (inducedSpinSquare X hX) := by
  intro X'
  let A := U.toRealAffineIsometryEquiv
  let DV : E3 ≃ₗᵢ[ℝ] E3 := A.linearIsometryEquiv
  have hU_aff (x : E3) : U x = DV x + U 0 := by
    have h1 := A.map_vadd (0 : E3) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    exact h1
  let v₀ : Fin 3 → ℝ := WithLp.ofLp (c • U 0)
  have hR_case : ∃ (negFlag : Bool) (R : E3 ≃ₗᵢ[ℝ] E3),
      paperRotationDeterminant R = 1 ∧
      ∀ x : Fin 3 → ℝ,
        paperRotationCoordinates DV x =
          if negFlag then -paperRotationCoordinates R x else paperRotationCoordinates R x := by
    rcases paperRotationDeterminant_eq_one_or_neg_one DV with hpos | hneg
    · exact ⟨false, DV, hpos, fun _ => rfl⟩
    · refine ⟨true, DV.trans (LinearIsometryEquiv.neg ℝ), ?_, fun x => ?_⟩
      · rw [paperRotationDeterminant_neg, hneg]; ring
      · simp [paperRotationCoordinates, paperCartesianCoordinates]
  obtain ⟨negFlag, R, hRdet, hDV_eq⟩ := hR_case
  obtain ⟨α, β, γ, hEuler⟩ := euler_zyz_decomposition R hRdet
  obtain ⟨hX1, hiso1⟩ := inducedSpin_rotZ_invariant hX γ
  obtain ⟨hX2, hiso2⟩ := inducedSpin_rotY_invariant hX1 β
  obtain ⟨hX3, hiso3⟩ := inducedSpin_rotZ_invariant hX2 α
  have hiso13 := surfaceSpinIsomorphic_trans _ _ _ hiso3
    (surfaceSpinIsomorphic_trans _ _ _ hiso2 hiso1)
  cases negFlag with
  | false =>
    obtain ⟨hX4, hiso4⟩ := inducedSpin_posScale_translate_invariant hX3 hc v₀
    have hEq : (fun y => (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        (rotZCLM α (rotYCLM β (rotZCLM γ (X y) + 0) + 0) + 0) + v₀) = X' := by
      funext y
      ext j
      have h1 := hU_aff (coordinateToEuclidean (X y))
      have h2 := hDV_eq (X y)
      simp only [Bool.false_eq_true, ↓reduceIte, hEuler] at h2
      simp only [add_zero, Pi.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul]
      change c * rotZVec α (rotYVec β (rotZVec γ (X y))) j + (c • U 0) j =
        (c • U (coordinateToEuclidean (X y))) j
      rw [h1, smul_add]
      change c * rotZVec α (rotYVec β (rotZVec γ (X y))) j + c * (U 0) j =
        c * (paperRotationCoordinates DV (X y)) j + c * (U 0) j
      rw [h2]
    rw [← hEq]
    exact ⟨hX4, surfaceSpinIsomorphic_trans _ _ _ hiso4 hiso13⟩
  | true =>
    obtain ⟨hX3n, hiso3n⟩ := inducedSpin_neg_invariant hX3
    obtain ⟨hX4, hiso4⟩ := inducedSpin_posScale_translate_invariant hX3n hc v₀
    have hEq : (fun y => (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        ((-ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
          (rotZCLM α (rotYCLM β (rotZCLM γ (X y) + 0) + 0) + 0) + 0) + v₀) = X' := by
      funext y
      ext j
      have h1 := hU_aff (coordinateToEuclidean (X y))
      have h2 := hDV_eq (X y)
      simp only [↓reduceIte, hEuler] at h2
      simp only [add_zero, Pi.add_apply, _root_.smul_apply, _root_.neg_apply,
        ContinuousLinearMap.id_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      change c * -(rotZVec α (rotYVec β (rotZVec γ (X y))) j) + (c • U 0) j =
        (c • U (coordinateToEuclidean (X y))) j
      rw [h1, smul_add]
      change c * -(rotZVec α (rotYVec β (rotZVec γ (X y))) j) + c * (U 0) j =
        c * (paperRotationCoordinates DV (X y)) j + c * (U 0) j
      rw [h2]
      rfl
    rw [← hEq]
    exact ⟨hX4, surfaceSpinIsomorphic_trans _ _ _ hiso4
      (surfaceSpinIsomorphic_trans _ _ _ hiso3n hiso13)⟩

end ConformalAndSpinTransport

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.euler_zyz_decomposition
#print axioms TwoAxisHelicoid.Paper.inducedSpin_similarity_invariant
