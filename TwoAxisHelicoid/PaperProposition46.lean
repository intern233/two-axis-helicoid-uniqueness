import TwoAxisHelicoid.PaperRemark

/-!
# Proposition 4.6 (`prop:examples`)

Literal formalization of Proposition 4.6 (`prop:examples`) from `reference/main_sysv2.tex`:
any embedded `𝓗e₁` (`IsEmbeddedHe1`) belongs to `𝓒`, any embedded symmetric nonperiodic
genus-`1` helicoid in the sense of [HW08] (`IsHW08SymmetricNonperiodic`) belongs to `𝓒`,
and in particular `𝓒 ≠ ∅` (both via the explicit model and via the two classes).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Set

/-- Every embedded `𝓗e₁` in the sense of Conjecture 1.1 (`conj:whw`) belongs to `𝓒`. -/
theorem he1_mem_classC {M : Set E3} (hM : IsEmbeddedHe1 M) : InClassC M := by
  obtain ⟨⟨_, -, uniq⟩, hrep, -⟩ := original_annals_theorem_one_one
  obtain ⟨σ, hσeq⟩ := hrep
  have hσ : IsEmbeddedHe1 σ.image := he1_of_axis_reading (positional_he1 σ)
  have hMσ : IsSimilar M σ.image := he1_similar hM hσ
  have hσ0 : (spatialSimilaritySetoid E3).r σ.image leanModelSurface :=
    Quotient.exact ((uniq _ ⟨σ, rfl⟩).trans (uniq _ ⟨σ, hσeq⟩).symm).symm |> fun _ =>
      Quotient.exact hσeq
  obtain ⟨k₁, U₁, hk₁, he₁⟩ := hMσ
  have hrel : (spatialSimilaritySetoid E3).r leanModelSurface M := by
    have h1 : (spatialSimilaritySetoid E3).r M σ.image :=
      (spatial_similarity_iff_positive_scale_isometry _ _).mpr ⟨k₁, U₁, hk₁, he₁.symm⟩
    exact (spatialSimilaritySetoid E3).iseqv.symm ((spatialSimilaritySetoid E3).iseqv.trans h1 hσ0)
  obtain ⟨k, V, hk, hMeq⟩ := (spatial_similarity_iff_positive_scale_isometry _ _).mp hrel
  rw [← hMeq]
  exact classC_similarity hk V model_in_classC

/-- Every embedded, symmetric, nonperiodic genus-`1` helicoid in the sense of [HW08]
belongs to `𝓒`. -/
theorem hw08_mem_classC {M : Set E3} (hM : IsHW08SymmetricNonperiodic M) : InClassC M := by
  obtain ⟨M₀, hM₀⟩ := corollary_1_3.1
  obtain ⟨c, U, hc, heq⟩ := corollary_1_3_hw08 M₀ M hM₀ hM
  rw [heq]
  exact classC_similarity hc U (he1_mem_classC hM₀)

/-- **Proposition 4.6 (`prop:examples`)**:
any embedded `𝓗e₁` belongs to `𝓒`, any embedded symmetric nonperiodic genus-`1` helicoid
in the sense of [HW08] belongs to `𝓒`, and in particular `𝓒 ≠ ∅`. -/
theorem paper_proposition_4_6 :
    (∀ M_WHW : Set E3, IsEmbeddedHe1 M_WHW → InClassC M_WHW) ∧
    (∀ M_HW : Set E3, IsHW08SymmetricNonperiodic M_HW → InClassC M_HW) ∧
    (∃ M : Set E3, InClassC M) :=
  ⟨fun _ h => he1_mem_classC h, fun _ h => hw08_mem_classC h, ⟨paperM0, theorem_1_5_part_1.1⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.he1_mem_classC
#print axioms TwoAxisHelicoid.Paper.hw08_mem_classC
#print axioms TwoAxisHelicoid.Paper.paper_proposition_4_6
