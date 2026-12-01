import TwoAxisHelicoid.PaperPuncturedQuadraticLineClassification

/-! Existence and uniqueness of the compact model of an arbitrary actual
spin line on the punctured torus. μ takes values in the actual cotangent
bundle restricted to that open torus, and ordinary spin axioms are the
only inputs. No character, extension or covering assumption is input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 2000000
variable (L : PeriodPair)

abbrev PuncturedTorusCotangentTotal := {v : TorusCotangentTotal L // v.1≠0}

variable (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)

def puncturedSpinCoefficient (v : Bundle.TotalSpace ℂ E) : ℂ :=
  (show ℂ →L[ℂ] ℂ from (μ v).1.2) 1

def HasPuncturedSpinModel (χ : L.lattice →+ ZMod 2) : Prop :=
  ∃ G : PuncturedMultiplierLine L χ ≃ₜ Bundle.TotalSpace ℂ E,
    (∀ b : PuncturedPeriodTorus L,
      ∃ g : (analyticMultiplierBundleCore L χ).Fiber b.1 ≃ₗ[ℂ] E b,
        ∀ v,G ⟨⟨b.1,v⟩,b.2⟩=⟨b,g v⟩) ∧
    ∀ v,(μ (G v)).1=multiplierSpinCotangentMap L χ v.1

variable (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1)
  (hhom : ∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).1.2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2))
  (hsurj : Function.Surjective μ)

omit [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hμ in
theorem puncturedSpinCoefficient_continuous : Continuous (puncturedSpinCoefficient L E μ) :=
  ((torusCotangentToProduct_analytic L).continuous.comp
    (continuous_subtype_val.comp hμ)).snd.clm_apply continuous_const

omit [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hhom in
theorem puncturedSpinCoefficient_homogeneous (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b) :
    puncturedSpinCoefficient L E μ ⟨b,a • v⟩=a^2*puncturedSpinCoefficient L E μ ⟨b,v⟩ :=
  congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (hhom b a v)

omit [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hbase hsurj in
theorem puncturedSpinCoefficient_surjective (b : PuncturedPeriodTorus L) :
    Function.Surjective (fun v : E b => puncturedSpinCoefficient L E μ ⟨b,v⟩) := by
  intro c
  obtain ⟨⟨q,v⟩,hv⟩ := hsurj ⟨⟨b.1,c • ContinuousLinearMap.id ℂ ℂ⟩,b.2⟩
  have hq : q=b := Subtype.ext ((hbase ⟨q,v⟩).symm.trans
    (congrArg (fun w : PuncturedTorusCotangentTotal L => w.1.1) hv))
  subst q
  refine ⟨v,?_⟩
  have he := congrArg (fun w : PuncturedTorusCotangentTotal L =>
    (show ℂ →L[ℂ] ℂ from w.1.2) 1) hv
  simpa only [puncturedSpinCoefficient,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one] using he

include hμ hbase hhom hsurj in
theorem punctured_spin_line_model_exists : ∃ χ,HasPuncturedSpinModel L E μ χ := by
  let P := puncturedSpinCoefficient L E μ
  obtain ⟨χ,G,hGlin,hGsq⟩ := punctured_quadratic_line_model_exists L E P
    (puncturedSpinCoefficient_continuous L E μ hμ)
    (puncturedSpinCoefficient_homogeneous L E μ hhom)
    (puncturedSpinCoefficient_surjective L E μ hbase hsurj)
  let J := (puncturedMultiplierTotalHomeomorph L χ).symm.trans G
  refine ⟨χ,J,?_,?_⟩
  · intro b
    obtain ⟨g,hg⟩ := hGlin b
    exact ⟨g,hg⟩
  · intro v
    apply torusCotangentTotal_ext_unit L
    · rw [hbase]
      obtain ⟨g,hg⟩ := hGlin (⟨v.1.1,v.2⟩ : PuncturedPeriodTorus L)
      exact congrArg (fun w : Bundle.TotalSpace ℂ E => w.1.1) (hg v.1.2)
    · change P (G ((puncturedMultiplierTotalHomeomorph L χ).symm v))=
        (show ℂ from v.1.2)^2*1
      rw [mul_one]
      exact hGsq _

include hμ hbase hhom hsurj in
theorem punctured_spin_line_model_unique : ∃! χ,HasPuncturedSpinModel L E μ χ := by
  obtain ⟨χ,G,hGlin,hGsq⟩ := punctured_spin_line_model_exists L E μ hμ hbase hhom hsurj
  refine ⟨χ,⟨G,hGlin,hGsq⟩,?_⟩
  rintro ψ ⟨K,_hKlin,hKsq⟩
  apply puncturedMultiplierHomeomorph_character_eq L ψ χ (K.trans G.symm)
  intro v
  have he := hGsq (G.symm (K v))
  rw [G.apply_symm_apply] at he
  exact he.symm.trans (hKsq v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_spin_line_model_exists
#print axioms TwoAxisHelicoid.Paper.punctured_spin_line_model_unique
