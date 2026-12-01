import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Two sheets with a common injective projection and different heights are transverse

Linear algebra behind `true_branch_double_arc_transverse`. Two parametrized sheets through the
same point of `ℝ³` have derivatives `A₁ = DX(z₁) ∘ M₁` and `A₂ = DX(z₂) ∘ M₂`, where `M₁, M₂` are
surjective reparametrizations, and:
* their tangent projections agree and are injective: `P ∘ A₁ = P ∘ A₂ = B`;
* some linear height functional `ℓ` separates them: `ℓ (A₁ w₀) ≠ ℓ (A₂ w₀)`.
Then both `DX(zᵢ)` are injective and their ranges (the two tangent planes) differ.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

/-- **Transversality from a common injective projection and a separating height.** -/
theorem sheets_transverse_of_height {X : ℂ → Fin 3 → ℝ} {z₁ z₂ : ℂ}
    {M₁ M₂ : ℂ →L[ℝ] ℂ} (surjective₁ : Function.Surjective M₁)
    (surjective₂ : Function.Surjective M₂)
    {P : (Fin 3 → ℝ) →L[ℝ] ℂ} {B : ℂ → ℂ} (injectiveB : Function.Injective B)
    (value₁ : ∀ w, P (fderiv ℝ X z₁ (M₁ w)) = B w) (value₂ : ∀ w, P (fderiv ℝ X z₂ (M₂ w)) = B w)
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {w₀ : ℂ}
    (differ : ℓ (fderiv ℝ X z₁ (M₁ w₀)) ≠ ℓ (fderiv ℝ X z₂ (M₂ w₀))) :
    Function.Injective (fderiv ℝ X z₁) ∧ Function.Injective (fderiv ℝ X z₂) ∧
      LinearMap.range (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) ≠
        LinearMap.range (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) := by
  have injectiveOf : ∀ (z : ℂ) (M : ℂ →L[ℝ] ℂ), Function.Surjective M →
      (∀ w, P (fderiv ℝ X z (M w)) = B w) → Function.Injective (fderiv ℝ X z) := by
    intro z M surjective value v v' equal
    obtain ⟨w, rfl⟩ := surjective v
    obtain ⟨w', rfl⟩ := surjective v'
    have h := congrArg P equal
    rw [value w, value w'] at h
    rw [injectiveB h]
  refine ⟨injectiveOf z₁ M₁ surjective₁ value₁, injectiveOf z₂ M₂ surjective₂ value₂, ?_⟩
  intro same
  apply differ
  have member : (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) (M₁ w₀) ∈
      LinearMap.range (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) := by
    rw [← same]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := member
  obtain ⟨b, rfl⟩ := surjective₂ v
  have hv' : fderiv ℝ X z₂ (M₂ b) = fderiv ℝ X z₁ (M₁ w₀) := hv
  have hb : b = w₀ := by
    have h := congrArg P hv'
    rw [value₂ b, value₁ w₀] at h
    exact injectiveB h
  rw [← hv', hb]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sheets_transverse_of_height
