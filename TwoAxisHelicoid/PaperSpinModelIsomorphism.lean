import TwoAxisHelicoid.PaperSpinMeromorphicSections

/-! An equality of the classified sign characters produces an actual
whole-bundle complex-linear square-preserving homeomorphism. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000
variable (L : PeriodPair) (χ ψ : L.lattice →+ ZMod 2)
variable (E F : PeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)]
variable (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
  (H : (analyticMultiplierBundleCore L ψ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ F)
  (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
    ∀ v,G ⟨b,v⟩=⟨b,g v⟩)
  (hH : ∀ b,∃ g : (analyticMultiplierBundleCore L ψ).Fiber b ≃ₗ[ℂ] F b,
    ∀ v,H ⟨b,v⟩=⟨b,g v⟩)
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L)
  (hμ : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)
  (hν : ∀ v,ν (H v)=multiplierSpinCotangentMap L ψ v)

include hG hH hμ hν in
theorem spin_models_character_isomorphism (he : χ=ψ) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ k : E b ≃ₗ[ℂ] F b,∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧
      ∀ v,ν (K v)=μ v := by
  subst ψ
  let K := G.symm.trans H
  refine ⟨K,?_,?_⟩
  · intro b
    obtain ⟨g,hg⟩ := hG b
    obtain ⟨h,hh⟩ := hH b
    refine ⟨g.symm.trans h,?_⟩
    intro v
    have hi : G.symm ⟨b,v⟩=⟨b,g.symm v⟩ := by
      apply G.injective
      rw [G.apply_symm_apply,hg,g.apply_symm_apply]
    change H (G.symm ⟨b,v⟩)=⟨b,h (g.symm v)⟩
    rw [hi,hh]
  · intro v
    have hg := hμ (G.symm v)
    rw [G.apply_symm_apply] at hg
    exact (hν (G.symm v)).trans hg.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_models_character_isomorphism
