import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.OriginalAnnalsTheorem

/-!
# Theorem 1.2 (`thm:two-lines`) and Corollary 1.3 (`cor:whw`) of the final paper
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem positional_images_related (σ τ : OriginalPositionallyAsymptoticHelicoid) :
    (spatialSimilaritySetoid E3).r σ.image τ.image := by
  obtain ⟨⟨c, -, uniq⟩, -⟩ := original_annals_theorem_one_one
  exact Quotient.exact ((uniq _ ⟨σ, rfl⟩).trans (uniq _ ⟨τ, rfl⟩).symm)

/-- Theorem 1.2 (`thm:two-lines`) for surfaces already known to approach some helicoid at
infinity: no published input is used. -/
theorem two_lines_similar_of_asymptotic {M₁ M₂ : Set E3}
    (h₁ : IsEmbeddedMinimalPuncturedTorus M₁) (o₁ : ContainsOrthogonalLines M₁)
    (a₁ : ∃ H, IsHelicoid H ∧ DistTendsToZero M₁ H)
    (h₂ : IsEmbeddedMinimalPuncturedTorus M₂) (o₂ : ContainsOrthogonalLines M₂)
    (a₂ : ∃ H, IsHelicoid H ∧ DistTendsToZero M₂ H) : IsSimilar M₁ M₂ := by
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨H₁, hH₁, hd₁⟩ := a₁
  obtain ⟨H₂, hH₂, hd₂⟩ := a₂
  obtain ⟨σ₁, U₁, e₁⟩ := positional_model s₁ hH₁ hd₁ o₁
  obtain ⟨σ₂, U₂, e₂⟩ := positional_model s₂ hH₂ hd₂ o₂
  apply isSimilar_of_rel
  have r₁ : (spatialSimilaritySetoid E3).r s₁.image σ₁.image := e₁ ▸ isometric_rel _ U₁
  have r₂ : (spatialSimilaritySetoid E3).r s₂.image σ₂.image := e₂ ▸ isometric_rel _ U₂
  exact (spatialSimilaritySetoid E3).iseqv.trans r₁
    ((spatialSimilaritySetoid E3).iseqv.trans (positional_images_related σ₁ σ₂)
      ((spatialSimilaritySetoid E3).iseqv.symm r₂))

/-- Theorem 1.2 (`thm:two-lines`), from the published input of the paper's proof,
Construction-Theorem `consthm:bb`(4) ([BB11a, Corollary 1.3]). -/
theorem theorem_1_2_of_bernstein_breiner (bb : BernsteinBreinerAsymptoticHelicoid) : Theorem12 := by
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨c, U, hc, e⟩ := two_lines_similar_of_asymptotic h₁ o₁ (bb M₁ h₁) h₂ o₂ (bb M₂ h₂)
  exact ⟨c, U, hc, e⟩

/-- Uniqueness in Corollary 1.3 (`cor:whw`): any two embedded `𝓗e₁` are similar. -/
theorem he1_similar {M M' : Set E3} (h : IsEmbeddedHe1 M) (h' : IsEmbeddedHe1 M') : IsSimilar M M' :=
  two_lines_similar_of_asymptotic h.1 (orthogonal_lines_of_he1 h.2.2.1.exists h.2.2.2.exists) h.2.1
    h'.1 (orthogonal_lines_of_he1 h'.2.2.1.exists h'.2.2.2.exists) h'.2.1

/-- **Corollary 1.3 (`cor:whw`)** (first two sentences), weakest reading of
``asymptotic to the helicoid'': there exists an embedded `𝓗e₁`, and any two
embedded `𝓗e₁` are similar. No hypotheses. -/
theorem corollary_1_3 : Corollary13 := by
  obtain ⟨-, ⟨σ, -⟩, -⟩ := original_annals_theorem_one_one
  exact ⟨⟨σ.image, he1_of_axis_reading (positional_he1 σ)⟩, fun _ _ h h' => he1_similar h h'⟩

/-- **Corollary 1.3 (`cor:whw`)** with the words ``(the axis)'' read as the requirement that
the vertical line be the axis of `H` (Remark 1.4 (`rem:whw-scope`)). No hypotheses. -/
theorem corollary_1_3_axis_reading : Corollary13AxisReading := by
  obtain ⟨-, ⟨σ, -⟩, -⟩ := original_annals_theorem_one_one
  exact ⟨⟨σ.image, positional_he1 σ⟩,
    fun _ _ h h' => he1_similar (he1_of_axis_reading h) (he1_of_axis_reading h')⟩

/-- **Corollary 1.3 (`cor:whw`)**, last sentence: an embedded `𝓗e₁` and an embedded symmetric
nonperiodic genus-`1` helicoid of [HW08] are similar. No hypotheses. -/
theorem corollary_1_3_whw_hw {M M' : Set E3} (h : IsEmbeddedHe1 M)
    (h' : IsEmbeddedSymmetricNonperiodicHW M') : IsSimilar M M' := by
  obtain ⟨hs', hd', h1', h3'⟩ := h'
  have o' : ContainsOrthogonalLines M' := by
    refine ⟨x3Axis, x1Axis, e3, _, x3Axis_vertical, x1Axis_line, ?_, h3', h1'⟩
    rw [real_inner_comm, inner_e3]
    simp
  exact two_lines_similar_of_asymptotic h.1 (orthogonal_lines_of_he1 h.2.2.1.exists h.2.2.2.exists)
    h.2.1 hs' o' ⟨helicoidSurface 1, ⟨x3Axis, IsometryEquiv.refl E3, 1, one_ne_zero,
      (image_id _).symm, (image_id _).symm⟩, hd'⟩

/-- Theorem 1.2 (`thm:two-lines`) for surfaces known to approach some helicoid at infinity
(no published input). -/
theorem theorem_1_2_given_asymptotic_helicoids : Theorem12GivenAsymptoticHelicoids :=
  fun _ _ h₁ o₁ a₁ h₂ o₂ a₂ => two_lines_similar_of_asymptotic h₁ o₁ a₁ h₂ o₂ a₂

/-- Corollary 1.3 (`cor:whw`), last sentence, as a statement. -/
theorem corollary_1_3_whw_hw_statement : Corollary13WHWHW :=
  fun _ _ h h' => corollary_1_3_whw_hw h h'

end TwoAxisHelicoid.Paper
