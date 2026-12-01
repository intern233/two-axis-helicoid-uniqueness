import TwoAxisHelicoid.PaperPuncturedSignCoverGenerators
import TwoAxisHelicoid.PaperPuncturedDoubleCoverCoreEquiv

/-! Every actual double cover of the punctured torus is the restriction
of one of the four compact lattice-sign covers. The construction uses
literal path lifting and the actual strong deformation retract. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology
set_option maxHeartbeats 1800000
theorem coveringSpace_t2 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    (p : A → B) (hp : IsCoveringMap p) : T2Space A := by
  constructor
  intro x y hne
  by_cases h : p x=p y
  · exact hp.isSeparatedMap x y h hne
  · obtain ⟨U,V,hU,hV,hx,hy,hUV⟩ := t2_separation h
    exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage hp.continuous,hV.preimage hp.continuous,
      hx,hy,hUV.preimage p⟩

variable (L : PeriodPair)
variable {E : Type*} [TopologicalSpace E]
  (p : E → PuncturedPeriodTorus L) (hp : IsCoveringMap p)
  (τ : E ≃ₜ E) (hτ : Function.Involutive τ) (hne : ∀ e,τ e≠e)
  (hfib : ∀ x y,p x=p y ↔ x=y ∨ x=τ y)
  (e₀ : E) (he₀ : p e₀=puncturedTorusCenter L)

include hp hτ hne hfib he₀ in
theorem punctured_torus_double_cover_classification :
    ∃ χ : L.lattice →+ ZMod 2, ∃ H : PuncturedSignCover L χ ≃ₜ E,
      (∀ v,p (H v)=puncturedSignCoverProjection L χ v) ∧
      ∀ v,H (puncturedSignDeck L χ v)=τ (H v) := by
  classical
  let : T2Space E := coveringSpace_t2 p hp
  let f : Fin 2 → C(unitInterval,E) := fun i =>
    hp.liftPath (puncturedTorusGeneratorLoop L i) e₀
      ((puncturedTorusGeneratorLoop L i).source.trans he₀.symm)
  have hf0 (i) : f i 0=e₀ := hp.liftPath_zero _ _ _
  have hfp (i) (t : unitInterval) : p (f i t)=puncturedTorusGeneratorLoop L i t :=
    congrFun (hp.liftPath_lifts _ _ _) t
  let a : Fin 2 → ZMod 2 := fun i => if f i 1=e₀ then 0 else 1
  have hf1 (i) : f i 1=twoSheetAction τ (a i) e₀ := by
    have hbase : p (f i 1)=p e₀ := (hfp i 1).trans
      ((puncturedTorusGeneratorLoop L i).target.trans he₀.symm)
    by_cases h : f i 1=e₀
    · simp [a,h]
    · simpa only [a,ite_eq_right h,twoSheetAction_one] using ((hfib _ _).mp hbase).resolve_left h
  let χ := latticeCharacterFromPair L (a 0,a 1)
  have hχ (i : Fin 2) : χ (periodGeneratorPeriod L i)=a i := by
    fin_cases i <;> simp [χ,latticeCharacterFromPair,periodGeneratorPeriod]
  have hgen (i : Fin 2) : puncturedSignGeneratorLift L χ i 1=
      twoSheetAction (puncturedSignDeck L χ) (a i) (puncturedSignGeneratorBase L χ) := by
    rw [puncturedSignGeneratorLift_one,hχ]
  have hpτ (e) : p (τ e)=p e := (hfib (τ e) e).mpr (Or.inr rfl)
  obtain ⟨H,hb,hd⟩ := punctured_double_cover_iso_of_generator_holonomy L
    (puncturedSignCoverProjection L χ) p (puncturedSignDeck L χ) τ
    (puncturedSignDeck_involutive L χ) hτ (puncturedSignDeck_free L χ) hne
    (puncturedSignDeck_projection L χ) hpτ (puncturedSignCover_fibers L χ) hfib
    (puncturedSignGeneratorLift L χ) f (puncturedSignGeneratorLift_projection L χ) hfp
    (puncturedSignGeneratorBase L χ) e₀ a (puncturedSignGeneratorLift_zero L χ) hf0 hgen hf1
    (puncturedSignCover_isCoveringMap L χ) hp
  exact ⟨χ,H,hb,hd⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_torus_double_cover_classification
