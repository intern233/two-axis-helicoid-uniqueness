import TwoAxisHelicoid.PaperPuncturedSpinModelUniqueness
import TwoAxisHelicoid.PaperSpinQuadraticTransport

/-! The uniqueness half of Lemma 8.4(1), for arbitrary actual compact spin
lines on the genuine quotient torus. An isomorphism after deleting the
puncture forces a complex-linear, square-preserving isomorphism of the
compact lines. No model or monodromy hypothesis is imposed on either line.
Existence for an arbitrary punctured line remains a separate obligation. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1800000
variable (L : PeriodPair)
variable (E F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]

abbrev PuncturedActualSpinLine := {v : Bundle.TotalSpace ℂ E // v.1≠0}

variable (χ : L.lattice →+ ZMod 2)
  (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
  (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
    ∀ v,G ⟨b,v⟩=⟨b,g v⟩)

include hG in
def spinModelPuncturedHomeomorph :
    PuncturedMultiplierLine L χ ≃ₜ PuncturedActualSpinLine L E := by
  have hf (v : (analyticMultiplierBundleCore L χ).TotalSpace) (hv : v.1≠0) :
      (G v).1≠0 := by simpa only [spinModel_base L E χ G hG] using hv
  have hi (v : Bundle.TotalSpace ℂ E) (hv : v.1≠0) :
      (G.symm v).1≠0 := by simpa only [spinModel_symm_base L E χ G hG] using hv
  exact {
    toFun := fun v => ⟨G v.1,hf v.1 v.2⟩
    invFun := fun v => ⟨G.symm v.1,hi v.1 v.2⟩
    left_inv := fun v => Subtype.ext (G.symm_apply_apply v.1)
    right_inv := fun v => Subtype.ext (G.apply_symm_apply v.1)
    continuous_toFun := (G.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (G.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

variable (ψ : L.lattice →+ ZMod 2)
  (H : (analyticMultiplierBundleCore L ψ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ F)
  (hH : ∀ b,∃ g : (analyticMultiplierBundleCore L ψ).Fiber b ≃ₗ[ℂ] F b,
    ∀ v,H ⟨b,v⟩=⟨b,g v⟩)
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L)
  (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)
  (hνH : ∀ v,ν (H v)=multiplierSpinCotangentMap L ψ v)

omit [∀ b,TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] in
include hG hH hμG hνH in
theorem punctured_actual_spin_models_character_eq
    (K : PuncturedActualSpinLine L E ≃ₜ PuncturedActualSpinLine L F)
    (hK : ∀ v,ν (K v).1=μ v.1) : χ=ψ := by
  let GP := spinModelPuncturedHomeomorph L E χ G hG
  let HP := spinModelPuncturedHomeomorph L F ψ H hH
  apply puncturedMultiplierHomeomorph_character_eq L χ ψ (GP.trans (K.trans HP.symm))
  intro v
  change multiplierSpinCotangentMap L ψ (H.symm (K (GP v)).1)=
    multiplierSpinCotangentMap L χ v.1
  rw [← hνH,H.apply_symm_apply,hK]
  exact hμG v.1

/-- Removing one point from the actual compact torus cannot make two
nonisomorphic compact quadratic complex lines become isomorphic. This
uses only the ordinary continuous spin-line axioms, and the given actual
punctured isomorphism; the compact models are constructed in the proof. -/
theorem actual_compact_spin_restriction_injective
    (hμ : Continuous μ) (hν : Continuous ν)
    (hμbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
    (hμhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
      (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
    (hμsurj : Function.Surjective μ) (hνsurj : Function.Surjective ν)
    (K : PuncturedActualSpinLine L E ≃ₜ PuncturedActualSpinLine L F)
    (hK : ∀ v,ν (K v).1=μ v.1) :
    ∃ J : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ j : E b ≃ₗ[ℂ] F b,∀ v,J ⟨b,v⟩=⟨b,j v⟩) ∧
      ∀ v,ν (J v)=μ v := by
  obtain ⟨χ,G,hG,hμG⟩ := torus_spin_line_model_exists L E μ hμ hμbase hμhom hμsurj
  obtain ⟨ψ,H,hH,hνH⟩ := torus_spin_line_model_exists L F ν hν hνbase hνhom hνsurj
  have he := punctured_actual_spin_models_character_eq L E F χ G hG ψ H hH μ ν hμG hνH K hK
  subst ψ
  refine ⟨G.symm.trans H,?_,?_⟩
  · intro b
    obtain ⟨g,hg⟩ := hG b
    obtain ⟨h,hh⟩ := hH b
    refine ⟨g.symm.trans h,?_⟩
    intro v
    change H (G.symm ⟨b,v⟩)=⟨b,h (g.symm v)⟩
    have hv : G.symm ⟨b,v⟩=⟨b,g.symm v⟩ := by
      apply G.injective
      rw [G.apply_symm_apply,hg,g.apply_symm_apply]
    rw [hv,hh]
  · intro v
    change ν (H (G.symm v))=μ v
    rw [hνH,← hμG,G.apply_symm_apply]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_actual_spin_models_character_eq
#print axioms TwoAxisHelicoid.Paper.actual_compact_spin_restriction_injective
