import TwoAxisHelicoid.PaperSpinMeromorphicSections
import TwoAxisHelicoid.PaperIntrinsicTorusSpin

/-! Lemma8.4 on the actual given spin line, with ordinary local meromorphic
sections and literal cotangent-valued squares. The output is the normalized
Gauss sum of its genuine singular-H1 winding quadratic form. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

def ActualSpinMeromorphicSection (S : ∀ b,E b) : Prop :=
  SpinMeromorphicSection L (actualSpinCharacter L E μ hμ hbase hhom hsurj) E
    (actualSpinModel L E μ hμ hbase hhom hsurj) S

/-- The dz-square test. Nonzero meromorphicity is automatic from the
literal square equation, so it is not added as a redundant premise. -/
theorem actualSpin_meromorphic_dz_odd (S : ∀ b,E b)
    (hS : ActualSpinMeromorphicSection L E μ hμ hbase hhom hsurj S)
    (hsq : ∀ z∉L.lattice,
      μ ⟨periodTorusProjection L z,S (periodTorusProjection L z)⟩=
        ⟨periodTorusProjection L z,ContinuousLinearMap.id ℂ ℂ⟩) :
    actualSpinArf L E μ hμ hbase hhom hsurj= -1 := by
  let χ := actualSpinCharacter L E μ hμ hbase hhom hsurj
  let G := actualSpinModel L E μ hμ hbase hhom hsurj
  have hG := actualSpinModel_linear L E μ hμ hbase hhom hsurj
  have hμG := actualSpinModel_square L E μ hμ hbase hhom hsurj
  let f := spinSectionPlane L χ E G hG S
  have hf : MeromorphicOn f univ := (spinMeromorphicSection_iff_plane L χ E G hG S).mp hS
  have hp := spinSectionPlane_automorphy L χ E G hG S
  have he : ∀ z∉L.lattice,f z^2=1 := by
    intro z hz
    rw [spinSectionPlane_square L χ E G hG μ hμG S z,hsq z hz]
    rfl
  exact meromorphic_multiplier_square_one_arf L χ hf hp he

/-- The (wp-c)dz-square test, in particular the paper's c=e(t).
This is proved for every marked torus and every constant c. -/
theorem actualSpin_meromorphic_wp_even (c : ℂ) (S : ∀ b,E b)
    (hS : ActualSpinMeromorphicSection L E μ hμ hbase hhom hsurj S)
    (hsq : ∀ z∉L.lattice,
      μ ⟨periodTorusProjection L z,S (periodTorusProjection L z)⟩=
        ⟨periodTorusProjection L z,(L.weierstrassP z-c) • ContinuousLinearMap.id ℂ ℂ⟩) :
    actualSpinArf L E μ hμ hbase hhom hsurj=1 := by
  let χ := actualSpinCharacter L E μ hμ hbase hhom hsurj
  let G := actualSpinModel L E μ hμ hbase hhom hsurj
  have hG := actualSpinModel_linear L E μ hμ hbase hhom hsurj
  have hμG := actualSpinModel_square L E μ hμ hbase hhom hsurj
  let f := spinSectionPlane L χ E G hG S
  have hf : MeromorphicOn f univ := (spinMeromorphicSection_iff_plane L χ E G hG S).mp hS
  have hp := spinSectionPlane_automorphy L χ E G hG S
  have he : ∀ z∉L.lattice,f z^2=L.weierstrassP z-c := by
    intro z hz
    rw [spinSectionPlane_square L χ E G hG μ hμG S z,hsq z hz]
    exact mul_one _
  exact meromorphic_multiplier_wp_square_arf L χ c hf hp he

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpin_meromorphic_dz_odd
#print axioms TwoAxisHelicoid.Paper.actualSpin_meromorphic_wp_even
