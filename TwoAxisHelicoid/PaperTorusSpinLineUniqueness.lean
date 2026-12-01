import TwoAxisHelicoid.PaperTorusSpinLineClassification
import TwoAxisHelicoid.PaperMultiplierSpinCharacter

/-! Uniqueness of the multiplier character for every actual quadratic
complex line over the torus, under complex-linear topological isomorphisms
preserving the actual cotangent-valued square. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1500000

variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- Isomorphism means an actual total-space homeomorphism, with actual
complex-linear equivalences on every fiber and preservation of μ. -/
def HasTorusSpinModel (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (χ : L.lattice →+ ZMod 2) : Prop :=
  ∃ G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E,
    (∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
      ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩) ∧
    (∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)

theorem torus_spin_line_model_unique
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ) : ∃! χ,HasTorusSpinModel L E μ χ := by
  obtain ⟨χ,G,hGlin,hGμ⟩ := torus_spin_line_model_exists L E μ hμ hbase hhom hsurj
  refine ⟨χ,⟨G,hGlin,hGμ⟩,?_⟩
  rintro ψ ⟨F,_hFlin,hFμ⟩
  apply multiplierSquareHomeomorph_character_eq L ψ χ (F.trans G.symm)
  intro v
  have hh := hGμ (G.symm (F v))
  rw [G.apply_symm_apply] at hh
  exact hh.symm.trans (hFμ v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_spin_line_model_unique
