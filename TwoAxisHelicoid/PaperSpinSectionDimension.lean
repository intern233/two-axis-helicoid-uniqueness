import TwoAxisHelicoid.PaperSpinOriginalHolomorphicSections

/-! Finiteness and the exact dimension of the genuine holomorphic section
space in the original line-bundle atlas. In particular the finrank used in
the Arf parity identity is not the default value for an infinite module. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold Classical
set_option maxHeartbeats 1600000

 theorem holomorphicMultiplierSections_finite (L : PeriodPair) (χ : L.lattice →+ ZMod 2) :
    Module.Finite ℂ (holomorphicMultiplierSections L χ) := by
  by_cases h:χ=0
  · subst χ
    exact Module.Finite.equiv (trivialMultiplierSectionsEquiv L).symm
  · let : Subsingleton (holomorphicMultiplierSections L χ) :=
      ⟨fun a b => (holomorphicMultiplierSection_zero_of_character_ne_zero L χ h a).trans
        (holomorphicMultiplierSection_zero_of_character_ne_zero L χ h b).symm⟩
    infer_instance

 theorem analyticMultiplierSections_finite (L : PeriodPair) (χ : L.lattice →+ ZMod 2) :
    Module.Finite ℂ (MultiplierAnalyticSection L χ) := by
  let:=holomorphicMultiplierSections_finite L χ
  exact Module.Finite.equiv (holomorphicMultiplierSectionBundleEquiv L χ)

variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

include hμ hbase hhom hsurj in
 theorem actualSpin_original_sections_finite_dimension :
    Module.Finite ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E) ∧
      Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E)=
        if actualSpinCharacter L E μ hμ.continuous hbase hhom hsurj=0 then 1 else 0 := by
  let χ:=actualSpinCharacter L E μ hμ.continuous hbase hhom hsurj
  let G:=actualSpinModel L E μ hμ.continuous hbase hhom hsurj
  have hG:=actualSpinModel_linear L E μ hμ.continuous hbase hhom hsurj
  have hs:=actualSpinModel_square L E μ hμ.continuous hbase hhom hsurj
  obtain ⟨hol,inv⟩:=spinModel_original_holomorphic L E μ hμ hbase hhom hsurj χ G hG hs
  let e:MultiplierAnalyticSection L χ ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ) ℂ ω E:=
    (spinTransportSectionEquiv L χ E G hG).trans
      (spinTransportOriginalSectionEquiv L E χ G hG hol inv)
  let:=analyticMultiplierSections_finite L χ
  refine ⟨Module.Finite.equiv e,?_⟩
  rw [← e.finrank_eq,analyticMultiplierSections_finrank]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpin_original_sections_finite_dimension
