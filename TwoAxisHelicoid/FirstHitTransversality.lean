import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# CM II Lemma 2.15: transversality of the normal line

The inverse-function step of the first-hit function (`local_normal_graph_of_transverse`,
`first_hit_eq_transverse_solution`) needs the map `(v, s) ↦ L v - s m` to be an isomorphism
`ℂ × ℝ ≃ E`, where `L` is the (injective) differential of the hit sheet and `m = n(z₀)` the
normal at the base point. In a 3-dimensional space this holds as soon as some linear
functional vanishing on the tangent plane is nonzero on `m`
(`exists_transversal_equiv`); with `ℓ = ⟨·, N⟩` for the unit normal `N` of the hit sheet,
the condition is `⟨n(z₀), N⟩ ≠ 0`, which follows from the tilt bound (2.12)
(`|N - σ n| ≤ d ≤ 1` gives `⟨n, N⟩² ≥ 1/4`, see `normal_graph_small_of_tilt`).
The trivial hit (`L = DX(z₀)`, `m = n(z₀)` with `n ⊥ DX`) is the case `N = n`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

/-- **Transversality is an isomorphism.** -/
theorem exists_transversal_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3) (L : ℂ →L[ℝ] E)
    (injective : Function.Injective L) (m : E) (ℓ : E →ₗ[ℝ] ℝ)
    (tangent : ∀ v, ℓ (L v) = 0) (transverse : ℓ m ≠ 0) :
    ∃ T : (ℂ × ℝ) ≃L[ℝ] E, ∀ v s, T (v, s) = L v - s • m := by
  let A : (ℂ × ℝ) →ₗ[ℝ] E := (L : ℂ →ₗ[ℝ] E).coprod (-(LinearMap.toSpanSingleton ℝ E m))
  have hA : ∀ v s, A (v, s) = L v - s • m := by
    intro v s
    simp [A, sub_eq_add_neg]
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, s⟩ h
    rw [hA] at h
    have h1 : ℓ (L v - s • m) = 0 := by rw [h, map_zero]
    rw [map_sub, map_smul, tangent, smul_eq_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h1
    rcases h1 with hs | hm
    · rw [hs, zero_smul, sub_zero] at h
      have hv : v = 0 := injective (by rw [h, map_zero])
      rw [hv, hs]
      rfl
    · exact absurd hm transverse
  have dims : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self, dim]
  have surj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  refine ⟨(LinearEquiv.ofBijective A ⟨inj, surj⟩).toContinuousLinearEquiv, fun v s => ?_⟩
  show A (v, s) = L v - s • m
  exact hA v s

/-- The trivial hit is transversal: a unit normal `n` orthogonal (for a dot-product
functional `ℓ` with `ℓ n ≠ 0`) to an injective tangent map. Special case of
`exists_transversal_equiv` with `m = n`. -/
theorem exists_self_transversal_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3) (L : ℂ →L[ℝ] E)
    (injective : Function.Injective L) (n : E) (ℓ : E →ₗ[ℝ] ℝ)
    (tangent : ∀ v, ℓ (L v) = 0) (unit : ℓ n = 1) :
    ∃ T : (ℂ × ℝ) ≃L[ℝ] E, ∀ v s, T (v, s) = L v - s • n :=
  exists_transversal_equiv dim L injective n ℓ tangent (by rw [unit]; exact one_ne_zero)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_transversal_equiv
