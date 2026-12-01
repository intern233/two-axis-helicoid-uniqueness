import TwoAxisHelicoid.PaperPuncturedSpinLineClassification
import TwoAxisHelicoid.PaperPuncturedSpinRestriction
import TwoAxisHelicoid.PaperTorusSpinLineUniqueness

/-! Uniqueness among all actual compact spin extensions, not only among
labels in the multiplier family: an arbitrary compact quadratic line
restricts to the given punctured line exactly when it is isomorphic to
the compact model already constructed for that punctured line. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)
  (χ : L.lattice →+ ZMod 2) (hχ : HasPuncturedSpinModel L E μ χ)
variable (F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L) (hν : Continuous ν)
  (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
  (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
    (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
  (hνsurj : Function.Surjective ν)

include hχ hν hνbase hνhom hνsurj in
omit [∀ b,TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem compact_spin_extension_iff_unique_model :
    (∃ K : PuncturedActualSpinLine L F ≃ₜ Bundle.TotalSpace ℂ E,
      ∀ v,(μ (K v)).1=ν v.1) ↔ HasTorusSpinModel L F ν χ := by
  obtain ⟨J,hJ,hμJ⟩ := hχ
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨ψ,G,hG,hνG⟩ := torus_spin_line_model_exists L F ν hν hνbase hνhom hνsurj
    let R := spinModelPuncturedHomeomorph L F ψ G hG
    have he : ψ=χ := by
      apply puncturedMultiplierHomeomorph_character_eq L ψ χ (R.trans (K.trans J.symm))
      intro v
      have h := hμJ (J.symm (K (R v)))
      rw [J.apply_symm_apply] at h
      exact h.symm.trans ((hK (R v)).trans (hνG v.1))
    subst ψ
    exact ⟨G,hG,hνG⟩
  · rintro ⟨G,hG,hνG⟩
    let R := spinModelPuncturedHomeomorph L F χ G hG
    refine ⟨R.symm.trans J,?_⟩
    intro v
    have h := hνG (G.symm v.1)
    rw [G.apply_symm_apply] at h
    exact (hμJ (R.symm v)).trans h.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spin_extension_iff_unique_model
