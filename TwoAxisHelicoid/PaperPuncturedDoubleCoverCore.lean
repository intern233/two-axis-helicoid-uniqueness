import TwoAxisHelicoid.PaperPuncturedGeneratorFibers
import TwoAxisHelicoid.PaperTorusDoubleCoverClassification
import TwoAxisHelicoid.SpinGeneratorCoreRetraction

/-! Genuine two-sheeted coverings restricted to the compact figure-eight
in the punctured torus. Matching the two actual lifted endpoint signs
constructs a homeomorphism over that core, rather than assuming one. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1800000

abbrev GeneratorSheetParameter := (Fin 2 × unitInterval) × ZMod 2

variable {E : Type*} [TopologicalSpace E]
  (τ : E ≃ₜ E) (f : Fin 2 → C(unitInterval,E))

def generatorSheetMap (x : GeneratorSheetParameter) : E :=
  twoSheetAction τ x.2 (f x.1.1 x.1.2)

theorem generatorSheetMap_continuous : Continuous (generatorSheetMap τ f) := by
  apply continuous_prod_of_discrete_right.mpr
  intro a
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (twoSheetAction_continuous τ a).comp (f i).continuous

variable (hτ : Function.Involutive τ) (e₀ : E) (a : Fin 2 → ZMod 2)
  (hf0 : ∀ i,f i 0=e₀) (hf1 : ∀ i,f i 1=twoSheetAction τ (a i) e₀)

include hτ hf0 hf1 in
theorem generatorSheetMap_endpoint (i : Fin 2) (t : unitInterval) (b : ZMod 2)
    (ht : t=0 ∨ t=1) :
    generatorSheetMap τ f ((i,t),b)=twoSheetAction τ (b+(if t=1 then a i else 0)) e₀ := by
  rcases ht with rfl | rfl
  · simp only [generatorSheetMap,hf0,zero_ne_one,ite_false,add_zero]
  · simp only [generatorSheetMap,hf1,ite_true,twoSheetAction_add τ hτ]

variable (L : PeriodPair) (p : E → PuncturedPeriodTorus L)
  (hpτ : ∀ e,p (τ e)=p e)
  (hfp : ∀ i t,p (f i t)=puncturedTorusGeneratorLoop L i t)

include hpτ hfp in
theorem generatorSheetMap_projection (x : GeneratorSheetParameter) :
    p (generatorSheetMap τ f x)=puncturedTorusGeneratorLoop L x.1.1 x.1.2 := by
  rcases zmod_two_cases x.2 with h | h <;> simp [generatorSheetMap,twoSheetAction,h,hpτ,hfp]

def generatorSheetCoreMap (x : GeneratorSheetParameter) : {e : E // p e∈puncturedGeneratorCore L} :=
  ⟨generatorSheetMap τ f x,by
    rw [generatorSheetMap_projection τ f L p hpτ hfp]
    exact puncturedTorusGeneratorLoop_mem_core L x.1.1 x.1.2⟩

theorem generatorSheetCoreMap_continuous :
    Continuous (generatorSheetCoreMap τ f L p hpτ hfp) :=
  (generatorSheetMap_continuous τ f).subtype_mk _

include hpτ hfp in
theorem generatorSheetCoreMap_surjective
    (hfib : ∀ x y,p x=p y ↔ x=y ∨ x=τ y) :
    Function.Surjective (generatorSheetCoreMap τ f L p hpτ hfp) := by
  intro e
  obtain ⟨i,t,ht⟩ : ∃ i t,p e.1=puncturedTorusGeneratorLoop L i t := by
    rcases e.2 with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨0,t,ht.symm⟩
    · exact ⟨1,t,ht.symm⟩
  rcases (hfib e.1 (f i t)).mp (ht.trans (hfp i t).symm) with he | he
  · exact ⟨((i,t),0),Subtype.ext (by simpa [generatorSheetCoreMap,generatorSheetMap] using he.symm)⟩
  · exact ⟨((i,t),1),Subtype.ext (by simpa [generatorSheetCoreMap,generatorSheetMap] using he.symm)⟩

variable {F : Type*} [TopologicalSpace F]
  (σ : F ≃ₜ F) (g : Fin 2 → C(unitInterval,F))
  (hσ : Function.Involutive σ) (d₀ : F)
  (hg0 : ∀ i,g i 0=d₀) (hg1 : ∀ i,g i 1=twoSheetAction σ (a i) d₀)

include hτ hf0 hf1 hpτ hfp hσ hg0 hg1 in
theorem generatorSheetMap_respects
    (hne : ∀ e,τ e≠e) (x y : GeneratorSheetParameter)
    (he : generatorSheetMap τ f x=generatorSheetMap τ f y) :
    generatorSheetMap σ g x=generatorSheetMap σ g y := by
  have hb : puncturedTorusGeneratorLoop L x.1.1 x.1.2=puncturedTorusGeneratorLoop L y.1.1 y.1.2 :=
    (generatorSheetMap_projection τ f L p hpτ hfp x).symm.trans
      ((congrArg p he).trans (generatorSheetMap_projection τ f L p hpτ hfp y))
  rcases puncturedGenerator_equal_cases L x.1.1 y.1.1 x.1.2 y.1.2 hb with ⟨hi,ht⟩ | ⟨hx,hy⟩
  · have hs : x.2=y.2 := by
      apply twoSheetAction_sign_injective τ hne (f y.1.1 y.1.2)
      simpa only [generatorSheetMap,hi,ht] using he
    simp only [generatorSheetMap,hi,ht,hs]
  · rw [generatorSheetMap_endpoint τ f hτ e₀ a hf0 hf1 _ _ _ hx,
      generatorSheetMap_endpoint τ f hτ e₀ a hf0 hf1 _ _ _ hy] at he
    have hs := twoSheetAction_sign_injective τ hne e₀ he
    rw [generatorSheetMap_endpoint σ g hσ d₀ a hg0 hg1 _ _ _ hx,
      generatorSheetMap_endpoint σ g hσ d₀ a hg0 hg1 _ _ _ hy,hs]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.generatorSheetMap_respects
