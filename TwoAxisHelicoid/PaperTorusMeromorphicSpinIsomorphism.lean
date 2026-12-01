import TwoAxisHelicoid.PaperTorusSpinMeromorphicParity
import TwoAxisHelicoid.PaperPuncturedMeromorphicSpinCharacter
import TwoAxisHelicoid.PaperSpinModelIsomorphism

/-! The same-square uniqueness statement on arbitrary actual quadratic spin
lines over a marked compact torus. The section hypothesis is meromorphicity
in genuine local holomorphic frames; nonzero means a nonzero meromorphic
germ, including when the section has zeros or poles. The conclusion is an
actual whole-bundle fiberwise complex-linear isomorphism respecting μ. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hμbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hμhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hμsurj : Function.Surjective μ)
variable (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L) (hν : Continuous ν)
  (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
  (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
    (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
  (hνsurj : Function.Surjective ν)

def ActualSpinNonzeroMeromorphicSection (S : ∀ b,E b) : Prop :=
  ActualSpinMeromorphicSection L E μ hμ hμbase hμhom hμsurj S ∧
    ∃ z∉L.lattice,meromorphicOrderAt
      (spinSectionPlane L (actualSpinCharacter L E μ hμ hμbase hμhom hμsurj) E
        (actualSpinModel L E μ hμ hμbase hμhom hμsurj)
        (actualSpinModel_linear L E μ hμ hμbase hμhom hμsurj) S) z≠⊤

theorem actualSpin_same_meromorphic_square_isomorphic (S : ∀ b,E b) (T : ∀ b,F b)
    (hS : ActualSpinNonzeroMeromorphicSection L E μ hμ hμbase hμhom hμsurj S)
    (hT : ActualSpinMeromorphicSection L F ν hν hνbase hνhom hνsurj T)
    (hsq : ∀ z∉L.lattice,
      μ ⟨periodTorusProjection L z,S (periodTorusProjection L z)⟩=
        ν ⟨periodTorusProjection L z,T (periodTorusProjection L z)⟩) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ k : E b ≃ₗ[ℂ] F b,∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧
      ∀ v,ν (K v)=μ v := by
  let χ := actualSpinCharacter L E μ hμ hμbase hμhom hμsurj
  let ψ := actualSpinCharacter L F ν hν hνbase hνhom hνsurj
  let G := actualSpinModel L E μ hμ hμbase hμhom hμsurj
  let H := actualSpinModel L F ν hν hνbase hνhom hνsurj
  have hG := actualSpinModel_linear L E μ hμ hμbase hμhom hμsurj
  have hH := actualSpinModel_linear L F ν hν hνbase hνhom hνsurj
  have hμG := actualSpinModel_square L E μ hμ hμbase hμhom hμsurj
  have hνH := actualSpinModel_square L F ν hν hνbase hνhom hνsurj
  let f := spinSectionPlane L χ E G hG S
  let g := spinSectionPlane L ψ F H hH T
  have hf : MeromorphicOn f univ := (spinMeromorphicSection_iff_plane L χ E G hG S).mp hS.1
  have hg : MeromorphicOn g univ := (spinMeromorphicSection_iff_plane L ψ F H hH T).mp hT
  have he : χ=ψ := by
    apply punctured_meromorphic_same_square_character L χ ψ
      (fun z _ => hf z (mem_univ z)) (fun z _ => hg z (mem_univ z))
      (fun z _ w => spinSectionPlane_automorphy L χ E G hG S z w)
      (fun z _ w => spinSectionPlane_automorphy L ψ F H hH T z w) hS.2
    intro z hz
    rw [spinSectionPlane_square L χ E G hG μ hμG S z,
      spinSectionPlane_square L ψ F H hH ν hνH T z,hsq z hz]
  exact spin_models_character_isomorphism L χ ψ E F G H hG hH μ ν hμG hνH he

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpin_same_meromorphic_square_isomorphic
