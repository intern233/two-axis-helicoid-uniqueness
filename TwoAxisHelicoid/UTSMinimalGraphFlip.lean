import TwoAxisHelicoid.UTSMinimalGraphCM
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-!
# The orientation flip `u ↦ -u` for UTS (study §2.2, "Sign")

CM IV normalize the separation to be negative (`w < 0`, l.516–517), while the repository's
growth lemma `sublinear_sep_multiscale_growth` needs `w > 0`. The reflection
`x₃ ↦ -x₃` (`utsMgHeightFlip`) is orthogonal, so `logarithmicGraph (-u)` is minimal where
`logarithmicGraph u` is (`coordinate_minimal_orthogonal_affine`); the flip negates the slope
and the separation and keeps the Hessian scale:

* `uts_mg_flip_minimal`, `uts_mg_flip_graph` (`SublinearSepMinimalGraph` is preserved);
* `uts_mg_flip_slope`, `uts_mg_flip_hess`, `uts_mg_flip_separation`;
* `uts_mg_uniform_of_growth_neg`: `uts_mg_uniform_of_growth` for negative separation.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Complex
open scoped Topology ContDiff

/-- The reflection `x₃ ↦ -x₃` of space. -/
def utsMgHeightFlip : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (show (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun v => ![v 0, v 1, -v 2]
      invFun := fun v => ![v 0, v 1, -v 2]
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp
      map_add' := fun v w => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp }).toContinuousLinearEquiv

theorem uts_mg_height_flip_apply (v : Fin 3 → ℝ) : utsMgHeightFlip v = ![v 0, v 1, -v 2] := rfl

theorem uts_mg_height_flip_orth (v w : Fin 3 → ℝ) :
    utsMgHeightFlip v ⬝ᵥ utsMgHeightFlip w = v ⬝ᵥ w := by
  simp only [uts_mg_height_flip_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem uts_mg_flip_minimal {u : ℂ → ℝ} {z : ℂ}
    (minimal : coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    coordinateMeanCurvature (logarithmicGraph (fun w => -u w)) z = 0 := by
  have h := coordinate_minimal_orthogonal_affine utsMgHeightFlip uts_mg_height_flip_orth 0 minimal
  have e : (fun w => (0 : Fin 3 → ℝ) + utsMgHeightFlip (logarithmicGraph u w)) =
      logarithmicGraph (fun w => -u w) := by
    funext w
    ext j
    fin_cases j <;> simp [uts_mg_height_flip_apply, logarithmicGraph]
  rw [e] at h
  exact h

theorem uts_mg_flip_grad (u : ℂ → ℝ) (z : ℂ) :
    utsMgGrad (fun w => -u w) z = -utsMgGrad u z := by
  have h : fderiv ℝ (fun w => -u w) z = -fderiv ℝ u z := fderiv_neg
  apply Complex.ext <;> simp [utsMgGrad, h]

theorem uts_mg_flip_slope (u : ℂ → ℝ) (z : ℂ) :
    utsMgSlope (fun w => -u w) z = -utsMgSlope u z := by
  unfold utsMgSlope
  rw [uts_mg_flip_grad]
  ring

theorem uts_mg_flip_hess (u : ℂ → ℝ) (z : ℂ) : utsMgHess (fun w => -u w) z = utsMgHess u z := by
  unfold utsMgHess
  have e : utsMgSlope (fun w => -u w) = fun w => -utsMgSlope u w :=
    funext (uts_mg_flip_slope u)
  have h : fderiv ℝ (fun w => -utsMgSlope u w) z = -fderiv ℝ (utsMgSlope u) z := fderiv_neg
  rw [e, h, norm_neg]

theorem uts_mg_flip_separation (u : ℂ → ℝ) (z : ℂ) :
    sublinearSepSeparation (fun w => -u w) z = -sublinearSepSeparation u z := by
  unfold sublinearSepSeparation
  ring

theorem uts_mg_flip_graph {u : ℂ → ℝ} {Ω : Set ℂ} (graph : SublinearSepMinimalGraph u Ω) :
    SublinearSepMinimalGraph (fun w => -u w) Ω where
  smooth z hz := (graph.smooth z hz).neg
  minimal z hz := uts_mg_flip_minimal (graph.minimal z hz)
  gradient z hz := by
    have h : fderiv ℝ (fun w => -u w) z = -fderiv ℝ u z := fderiv_neg
    rw [h]
    simpa using graph.gradient z hz

theorem uts_mg_flip_box {u : ℂ → ℝ} {S : Set ℂ} (smooth : ∀ z ∈ S, ContDiffAt ℝ ∞ u z) :
    ∀ z ∈ S, ContDiffAt ℝ ∞ (fun w => -u w) z := fun z hz => (smooth z hz).neg

/-- **UTS-M from the dyadic growth, negative separation** (CM's normalization `w < 0`). -/
theorem uts_mg_uniform_of_growth_neg :
    ∃ N : ℝ, 10 < N ∧ ∀ (u : ℂ → ℝ) (R₀ ε₀ t₁ t₂ b : ℝ) (k : ℕ) (ℓ : ℤ),
      0 < R₀ → Real.log R₀ ≤ t₁ → t₂ ≤ Real.log (2 ^ (k + 1) * R₀) →
      0 < b → b ≤ 1 / 2 → t₁ + 4 ≤ t₂ → 0 < ε₀ → ε₀ ≤ 1 / 3 →
      ε₀ ^ 2 * utsMgTinyConstant ≤ min (1 / 2) b →
      (∀ j : ℕ, j ≤ k →
        SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
            (sublinearSepGraphRegion (2 ^ j * R₀) N) ∧
          ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) N,
            sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z < 0) →
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε₀) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ContDiffAt ℝ ∞ u z) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi),
        coordinateMeanCurvature (logarithmicGraph u) z = 0) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ‖utsMgSlope u z‖ ≤ ε₀) →
      ∃ V : ℂ, ‖V‖ ≤ ε₀ ∧
        (∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
          utsMgHess u z ≤ utsMgConstant *
            (1 + 4 * Real.pi * sublinearSepSheetGradientConstant / min (1 / 2) b) * ε₀ *
              utsMgWeight (1 / 2) b t₁ t₂ z.re) ∧
        (∀ z : ℂ, t₁ + 1 ≤ z.re → z.re ≤ t₂ - 1 →
          |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
          ‖utsMgSlope u z - V‖ + utsMgHess u z ≤ utsMgConstant *
            (1 + 4 * Real.pi * sublinearSepSheetGradientConstant / min (1 / 2) b) * ε₀ *
              utsMgWeight (1 / 2) b t₁ t₂ z.re) := by
  obtain ⟨N, hN, main⟩ := uts_mg_uniform_of_growth
  refine ⟨N, hN, ?_⟩
  intro u R₀ ε₀ t₁ t₂ b k ℓ hR ht₁ ht₂ hb hb' long hε small tiny hyp base smooth minimal slope
  obtain ⟨V, hV, ha, hbb⟩ := main (fun w => -u w) R₀ ε₀ t₁ t₂ b k ℓ hR ht₁ ht₂ hb hb' long hε
    small tiny
    (fun j hj => ⟨uts_mg_flip_graph (hyp j hj).1, fun z hz => by
      have h := (hyp j hj).2 z hz
      rw [uts_mg_flip_separation]
      linarith⟩)
    (fun s hs => by rw [uts_mg_flip_slope, norm_neg]; exact base s hs)
    (uts_mg_flip_box smooth) (fun z hz => uts_mg_flip_minimal (minimal z hz))
    (fun z hz => by rw [uts_mg_flip_slope, norm_neg]; exact slope z hz)
  refine ⟨-V, by rw [norm_neg]; exact hV, fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_⟩
  · have h := ha z h1 h2 h3
    rwa [uts_mg_flip_hess] at h
  · have h := hbb z h1 h2 h3
    rw [uts_mg_flip_hess, uts_mg_flip_slope] at h
    have e : ‖-utsMgSlope u z - V‖ = ‖utsMgSlope u z - -V‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [e] at h
    exact h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_flip_minimal
#print axioms TwoAxisHelicoid.uts_mg_flip_graph
#print axioms TwoAxisHelicoid.uts_mg_flip_slope
#print axioms TwoAxisHelicoid.uts_mg_flip_hess
#print axioms TwoAxisHelicoid.uts_mg_uniform_of_growth_neg
