import TwoAxisHelicoid.PaperPuncturedDoubleCoverCore

/-! Matching actual endpoint holonomy along the two generator paths
constructs an actual isomorphism on the compact generator core. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology
set_option maxHeartbeats 1800000

variable (L : PeriodPair)
variable {E F : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace F] [T2Space F]
  (p : E → PuncturedPeriodTorus L) (q : F → PuncturedPeriodTorus L)
  (τ : E ≃ₜ E) (σ : F ≃ₜ F)
  (hτ : Function.Involutive τ) (hσ : Function.Involutive σ)
  (hneτ : ∀ e,τ e≠e) (hneσ : ∀ e,σ e≠e)
  (hpτ : ∀ e,p (τ e)=p e) (hqσ : ∀ e,q (σ e)=q e)
  (hfibp : ∀ x y,p x=p y ↔ x=y ∨ x=τ y)
  (hfibq : ∀ x y,q x=q y ↔ x=y ∨ x=σ y)
  (f : Fin 2 → C(unitInterval,E)) (g : Fin 2 → C(unitInterval,F))
  (hfp : ∀ i t,p (f i t)=puncturedTorusGeneratorLoop L i t)
  (hgq : ∀ i t,q (g i t)=puncturedTorusGeneratorLoop L i t)
  (e₀ : E) (d₀ : F) (a : Fin 2 → ZMod 2)
  (hf0 : ∀ i,f i 0=e₀) (hg0 : ∀ i,g i 0=d₀)
  (hf1 : ∀ i,f i 1=twoSheetAction τ (a i) e₀)
  (hg1 : ∀ i,g i 1=twoSheetAction σ (a i) d₀)

include hτ hσ hneτ hneσ hpτ hqσ hfibp hfibq hfp hgq hf0 hg0 hf1 hg1 in
theorem punctured_generator_core_double_cover_iso :
    ∃ H : {e : E // p e∈puncturedGeneratorCore L} ≃ₜ
      {d : F // q d∈puncturedGeneratorCore L},
      (∀ e,q (H e).1=p e.1) ∧
      ∀ x,H (generatorSheetCoreMap τ f L p hpτ hfp x)=
        generatorSheetCoreMap σ g L q hqσ hgq x := by
  let P := generatorSheetCoreMap τ f L p hpτ hfp
  let Q := generatorSheetCoreMap σ g L q hqσ hgq
  have hP := generatorSheetCoreMap_surjective τ f L p hpτ hfp hfibp
  have hQ := generatorSheetCoreMap_surjective σ g L q hqσ hgq hfibq
  have hcP := generatorSheetCoreMap_continuous τ f L p hpτ hfp
  have hcQ := generatorSheetCoreMap_continuous σ g L q hqσ hgq
  have hPQ : ∀ x y,P x=P y → Q x=Q y := by
    intro x y h
    apply Subtype.ext
    exact generatorSheetMap_respects τ f hτ e₀ a hf0 hf1 L p hpτ hfp
      σ g hσ d₀ hg0 hg1 hneτ x y (congrArg Subtype.val h)
  have hQP : ∀ x y,Q x=Q y → P x=P y := by
    intro x y h
    apply Subtype.ext
    exact generatorSheetMap_respects σ g hσ d₀ a hg0 hg1 L q hqσ hgq
      τ f hτ e₀ hf0 hf1 hneσ x y (congrArg Subtype.val h)
  have hquotP : IsQuotientMap P := IsQuotientMap.of_surjective_continuous hP hcP
  have hquotQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous hQ hcQ
  let u := quotientFiberDescend P hP Q
  let v := quotientFiberDescend Q hQ P
  have hu (x) : u (P x)=Q x := quotientFiberDescend_apply P hP Q hPQ x
  have hv (x) : v (Q x)=P x := quotientFiberDescend_apply Q hQ P hQP x
  let H : {e : E // p e∈puncturedGeneratorCore L} ≃ₜ
      {d : F // q d∈puncturedGeneratorCore L} :=
    { toFun := u
      invFun := v
      left_inv := by intro e;obtain ⟨x,rfl⟩ := hP e;rw [hu,hv]
      right_inv := by intro e;obtain ⟨x,rfl⟩ := hQ e;rw [hv,hu]
      continuous_toFun := quotientFiberDescend_continuous hquotP Q hPQ hcQ
      continuous_invFun := quotientFiberDescend_continuous hquotQ P hQP hcP }
  refine ⟨H,?_,hu⟩
  intro e
  obtain ⟨x,rfl⟩ := hP e
  change q (u (P x)).1=p (P x).1
  rw [hu]
  exact (generatorSheetMap_projection σ g L q hqσ hgq x).trans
    (generatorSheetMap_projection τ f L p hpτ hfp x).symm

include hτ hσ hneτ hneσ hpτ hqσ hfibp hfibq hfp hgq hf0 hg0 hf1 hg1 in
theorem punctured_double_cover_iso_of_generator_holonomy
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    ∃ H : E ≃ₜ F,(∀ e,q (H e)=p e) ∧ ∀ e,H (τ e)=σ (H e) := by
  obtain ⟨K,hKb,_⟩ := punctured_generator_core_double_cover_iso L p q τ σ
    hτ hσ hneτ hneσ hpτ hqσ hfibp hfibq f g hfp hgq e₀ d₀ a hf0 hg0 hf1 hg1
  obtain ⟨H,⟨hHb,_⟩,_⟩ := (puncturedMarkedGeneratorRetraction L).cover_isomorphism_extends hp hq K hKb
  refine ⟨H,hHb,?_⟩
  intro e
  have hb : q (H (τ e))=q (H e) := (hHb (τ e)).trans ((hpτ e).trans (hHb e).symm)
  exact ((hfibq _ _).mp hb).resolve_left (fun he => hneτ e (H.injective he))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_generator_core_double_cover_iso

#print axioms TwoAxisHelicoid.Paper.punctured_double_cover_iso_of_generator_holonomy
