import TwoAxisHelicoid.CoverFiberTransport
import TwoAxisHelicoid.LatticeSignDoubleCover
import Mathlib.Analysis.Convex.Contractible

/-! Classification of genuine two-sheeted covers of the actual complex
torus. A character and a cover homeomorphism are constructed from the covering
map and free deck involution; neither classification nor monodromy is a field
of the input. This is the topological core needed for arbitrary spin lines. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1500000

variable {E : Type*} [TopologicalSpace E]

def twoSheetAction (τ : E ≃ₜ E) (a : ZMod 2) (x : E) : E := if a=0 then x else τ x

@[simp] theorem twoSheetAction_zero (τ : E ≃ₜ E) (x : E) : twoSheetAction τ 0 x=x := by
  simp [twoSheetAction]
@[simp] theorem twoSheetAction_one (τ : E ≃ₜ E) (x : E) : twoSheetAction τ 1 x=τ x := by
  simp [twoSheetAction]

theorem twoSheetAction_add (τ : E ≃ₜ E) (hτ : Function.Involutive τ) (a b : ZMod 2) (x : E) :
    twoSheetAction τ (a+b) x=twoSheetAction τ a (twoSheetAction τ b x) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2)+1=0 by decide]
  exact (hτ x).symm

theorem twoSheetAction_sign_injective (τ : E ≃ₜ E) (hne : ∀ x, τ x≠x) (x : E) :
    Function.Injective (fun a : ZMod 2 => twoSheetAction τ a x) := by
  intro a b h
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rfl
  · exact False.elim (hne x (by simpa only [twoSheetAction_zero,twoSheetAction_one] using h.symm))
  · exact False.elim (hne x (by simpa only [twoSheetAction_zero,twoSheetAction_one] using h))
  · rfl

theorem twoSheetAction_continuous (τ : E ≃ₜ E) (a : ZMod 2) : Continuous (twoSheetAction τ a) := by
  rcases zmod_two_cases a with rfl | rfl
  · change Continuous (fun x : E => twoSheetAction τ 0 x)
    simp only [twoSheetAction_zero]
    exact continuous_id
  · change Continuous (fun x : E => twoSheetAction τ 1 x)
    simpa only [twoSheetAction_one] using τ.continuous

variable (L : PeriodPair) (p : E → PeriodTorus L) (hp : IsCoveringMap p)
    (τ : E ≃ₜ E) (hτ : Function.Involutive τ) (hne : ∀ x,τ x≠x)
    (hfib : ∀ x y, p x=p y ↔ x=y ∨ x=τ y)
    (e₀ : E) (he₀ : p e₀=periodTorusProjection L 0)

include hfib in
theorem twoSheetAction_projection (a : ZMod 2) (x : E) : p (twoSheetAction τ a x)=p x := by
  rcases zmod_two_cases a with rfl | rfl
  · rfl
  · exact (hfib (τ x) x).mpr (Or.inr rfl)

def torusCoverPlaneLift : C(ℂ,E) :=
  (hp.existsUnique_continuousMap_lifts
    ⟨periodTorusProjection L,QuotientAddGroup.continuous_mk⟩ 0 e₀ he₀).choose

theorem torusCoverPlaneLift_zero : torusCoverPlaneLift L p hp e₀ he₀ 0=e₀ :=
  (hp.existsUnique_continuousMap_lifts
    ⟨periodTorusProjection L,QuotientAddGroup.continuous_mk⟩ 0 e₀ he₀).choose_spec.1.1

theorem torusCoverPlaneLift_projection (z : ℂ) : p (torusCoverPlaneLift L p hp e₀ he₀ z)=periodTorusProjection L z :=
  congrFun ((hp.existsUnique_continuousMap_lifts
    ⟨periodTorusProjection L,QuotientAddGroup.continuous_mk⟩ 0 e₀ he₀).choose_spec.1.2) z

def torusCoverRawCharacter (ν : L.lattice) : ZMod 2 := by
  classical
  exact if torusCoverPlaneLift L p hp e₀ he₀ ν.1=e₀ then 0 else 1

include hfib in
theorem torusCoverRawCharacter_at_period (ν : L.lattice) :
    torusCoverPlaneLift L p hp e₀ he₀ ν.1=
      twoSheetAction τ (torusCoverRawCharacter L p hp e₀ he₀ ν) e₀ := by
  have hb : p (torusCoverPlaneLift L p hp e₀ he₀ ν.1)=p e₀ := by
    rw [torusCoverPlaneLift_projection L p hp e₀ he₀,he₀]
    simpa only [zero_add] using periodTorusProjection_add_lattice L 0 ν.1 ν.2
  by_cases h : torusCoverPlaneLift L p hp e₀ he₀ ν.1=e₀
  · simp [torusCoverRawCharacter,h]
  · have ht := ((hfib _ _).mp hb).resolve_left h
    simpa [torusCoverRawCharacter,h] using ht

include hfib in
theorem torusCoverPlaneLift_translate (ν : L.lattice) (z : ℂ) :
    torusCoverPlaneLift L p hp e₀ he₀ (z+ν.1)=
      twoSheetAction τ (torusCoverRawCharacter L p hp e₀ he₀ ν)
        (torusCoverPlaneLift L p hp e₀ he₀ z) := by
  let G := torusCoverPlaneLift L p hp e₀ he₀
  have hbase : p ∘ (fun z : ℂ => G (z+ν.1))=
      p ∘ (fun z : ℂ => twoSheetAction τ (torusCoverRawCharacter L p hp e₀ he₀ ν) (G z)) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,twoSheetAction_projection L p τ hfib]
    exact (torusCoverPlaneLift_projection L p hp e₀ he₀ _).trans
      ((periodTorusProjection_add_lattice L z ν.1 ν.2).trans
        (torusCoverPlaneLift_projection L p hp e₀ he₀ z).symm)
  have hinit : G (0+ν.1)=twoSheetAction τ (torusCoverRawCharacter L p hp e₀ he₀ ν) (G 0) := by
    rw [zero_add,torusCoverPlaneLift_zero]
    exact torusCoverRawCharacter_at_period L p hp τ hfib e₀ he₀ ν
  exact congrFun (hp.eq_of_comp_eq (G.continuous.comp (continuous_id.add continuous_const))
    ((twoSheetAction_continuous τ _).comp G.continuous) hbase 0 hinit) z

include hτ hne hfib in
theorem torusCoverRawCharacter_add (ν η : L.lattice) :
    torusCoverRawCharacter L p hp e₀ he₀ (ν+η)=
      torusCoverRawCharacter L p hp e₀ he₀ ν+torusCoverRawCharacter L p hp e₀ he₀ η := by
  apply twoSheetAction_sign_injective τ hne e₀
  dsimp only
  rw [twoSheetAction_add τ hτ,← torusCoverRawCharacter_at_period L p hp τ hfib e₀ he₀,
    ← torusCoverRawCharacter_at_period L p hp τ hfib e₀ he₀,
    ← torusCoverPlaneLift_translate L p hp τ hfib e₀ he₀]
  congr 1
  change ν.1+η.1=η.1+ν.1
  exact add_comm _ _

include hτ hne hfib in
def torusCoverCharacter : L.lattice →+ ZMod 2 where
  toFun := torusCoverRawCharacter L p hp e₀ he₀
  map_zero' := by simp [torusCoverRawCharacter,torusCoverPlaneLift_zero]
  map_add' := torusCoverRawCharacter_add L p hp τ hτ hne hfib e₀ he₀


local notation "χ₀" => torusCoverCharacter L p hp τ hτ hne hfib e₀ he₀
local notation "G₀" => torusCoverPlaneLift L p hp e₀ he₀

def torusCoverPairMap (v : ℂ × ZMod 2) : E := twoSheetAction τ v.2 (G₀ v.1)

include hfib in
theorem torusCoverPairMap_projection (v : ℂ × ZMod 2) :
    p (torusCoverPairMap L p hp τ e₀ he₀ v)=periodTorusProjection L v.1 :=
  (twoSheetAction_projection L p τ hfib v.2 _).trans
    (torusCoverPlaneLift_projection L p hp e₀ he₀ v.1)

include hτ hne hfib in
theorem torusCoverPairMap_respects (v w : ℂ × ZMod 2)
    (he : latticeSignCoverMk L χ₀ v=latticeSignCoverMk L χ₀ w) :
    torusCoverPairMap L p hp τ e₀ he₀ v=torusCoverPairMap L p hp τ e₀ he₀ w := by
  obtain ⟨ν,hz,ha⟩ := (latticeSignCoverMk_eq L χ₀ v w).mp he
  have hz' : v.1=w.1+ν.1 := by rw [← hz]; ring
  have ha' : v.2+χ₀ ν=w.2 := by
    rcases zmod_two_cases v.2 with h1 | h1 <;>
      rcases zmod_two_cases w.2 with h2 | h2 <;>
        rcases zmod_two_cases (χ₀ ν) with h3 | h3 <;> simp_all [show (1 : ZMod 2)+1=0 by decide]
  change twoSheetAction τ v.2 (G₀ v.1)=twoSheetAction τ w.2 (G₀ w.1)
  rw [hz',torusCoverPlaneLift_translate L p hp τ hfib e₀ he₀,
    ← twoSheetAction_add τ hτ]
  exact congrArg (fun a => twoSheetAction τ a (G₀ w.1)) ha'

def torusSignCoverToDoubleCover : LatticeSignCover L χ₀ → E :=
  Quotient.lift (torusCoverPairMap L p hp τ e₀ he₀) (fun v w he =>
    torusCoverPairMap_respects L p hp τ hτ hne hfib e₀ he₀ v w (Quotient.sound he))

@[simp] theorem torusSignCoverToDoubleCover_mk (v : ℂ × ZMod 2) :
    torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀ (latticeSignCoverMk L χ₀ v)=
      torusCoverPairMap L p hp τ e₀ he₀ v := rfl

theorem torusSignCoverToDoubleCover_projection (q : LatticeSignCover L χ₀) :
    p (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀ q)=latticeSignCoverProjection L χ₀ q := by
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  exact torusCoverPairMap_projection L p hp τ hfib e₀ he₀ v

theorem torusSignCoverToDoubleCover_continuous :
    Continuous (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀) := by
  have h : Continuous (torusCoverPairMap L p hp τ e₀ he₀) := by
    apply continuous_prod_of_discrete_right.mpr
    intro a
    exact (twoSheetAction_continuous τ a).comp (G₀).continuous
  exact h.quotient_lift _

theorem torusSignCoverToDoubleCover_surjective :
    Function.Surjective (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀) := by
  intro e
  obtain ⟨z,hz⟩ := (Quotient.mk_surjective : Function.Surjective (periodTorusProjection L)) (p e)
  have he : p e=p (G₀ z) := hz.symm.trans (torusCoverPlaneLift_projection L p hp e₀ he₀ z).symm
  rcases (hfib e (G₀ z)).mp he with hh | hh
  · refine ⟨latticeSignCoverMk L χ₀ (z,0),?_⟩
    exact (twoSheetAction_zero τ (G₀ z)).trans hh.symm
  · refine ⟨latticeSignCoverMk L χ₀ (z,1),?_⟩
    exact (twoSheetAction_one τ (G₀ z)).trans hh.symm

theorem torusSignCoverToDoubleCover_injective :
    Function.Injective (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀) := by
  intro q r h
  obtain ⟨⟨z,a⟩,rfl⟩ := Quotient.exists_rep q
  obtain ⟨⟨w,b⟩,rfl⟩ := Quotient.exists_rep r
  have hb : periodTorusProjection L z=periodTorusProjection L w :=
    (torusCoverPairMap_projection L p hp τ hfib e₀ he₀ (z,a)).symm.trans
      ((congrArg p h).trans (torusCoverPairMap_projection L p hp τ hfib e₀ he₀ (w,b)))
  let ν : L.lattice := ⟨z-w,QuotientAddGroup.eq_iff_sub_mem.mp hb⟩
  have hz : z=w+ν.1 := by dsimp [ν]; ring
  change twoSheetAction τ a (G₀ z)=twoSheetAction τ b (G₀ w) at h
  rw [hz,torusCoverPlaneLift_translate L p hp τ hfib e₀ he₀,
    ← twoSheetAction_add τ hτ] at h
  have ha : a+χ₀ ν=b := twoSheetAction_sign_injective τ hne (G₀ w) h
  have ha' : a-b=χ₀ ν := by
    rcases zmod_two_cases a with h1 | h1 <;>
      rcases zmod_two_cases b with h2 | h2 <;>
        rcases zmod_two_cases (χ₀ ν) with h3 | h3 <;> simp_all [show (1 : ZMod 2)+1=0 by decide]
  exact (latticeSignCoverMk_eq L χ₀ (z,a) (w,b)).mpr ⟨ν,rfl,ha'⟩

/-- Every genuine two-sheeted torus cover with its free deck involution
is isomorphic over the base to the lattice cover of the constructed character. -/
def torusDoubleCoverClassificationHomeomorph : LatticeSignCover L χ₀ ≃ₜ E :=
  (Equiv.ofBijective (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀)
    ⟨torusSignCoverToDoubleCover_injective L p hp τ hτ hne hfib e₀ he₀,
      torusSignCoverToDoubleCover_surjective L p hp τ hτ hne hfib e₀ he₀⟩).toHomeomorphOfContinuousOpen
    (torusSignCoverToDoubleCover_continuous L p hp τ hτ hne hfib e₀ he₀)
    (coverMap_isLocalHomeomorph (latticeSignCoverProjection_isCoveringMap L χ₀) hp
      (torusSignCoverToDoubleCover L p hp τ hτ hne hfib e₀ he₀)
      (torusSignCoverToDoubleCover_continuous L p hp τ hτ hne hfib e₀ he₀)
      (torusSignCoverToDoubleCover_projection L p hp τ hτ hne hfib e₀ he₀)).isOpenMap

theorem torusDoubleCoverClassification_deck (q : LatticeSignCover L χ₀) :
    torusDoubleCoverClassificationHomeomorph L p hp τ hτ hne hfib e₀ he₀ (latticeSignCoverDeck L χ₀ q)=
      τ (torusDoubleCoverClassificationHomeomorph L p hp τ hτ hne hfib e₀ he₀ q) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := Quotient.exists_rep q
  change torusDoubleCoverClassificationHomeomorph L p hp τ hτ hne hfib e₀ he₀
    (latticeSignCoverDeck L χ₀ (latticeSignCoverMk L χ₀ (z,a)))=
    τ (torusDoubleCoverClassificationHomeomorph L p hp τ hτ hne hfib e₀ he₀ (latticeSignCoverMk L χ₀ (z,a)))
  rw [latticeSignCoverDeck_mk]
  change twoSheetAction τ (a+1) (G₀ z)=τ (twoSheetAction τ a (G₀ z))
  rw [add_comm,twoSheetAction_add τ hτ,twoSheetAction_one]


include hp hτ hne hfib he₀ in
/-- The classification conclusion, with all data constructed from a
covering map, a free deck involution with two-point fibers, and a chosen lift
of the base point. These are the cover's geometric input conditions. -/
theorem torus_double_cover_classification :
    ∃ χ : L.lattice →+ ZMod 2, ∃ H : LatticeSignCover L χ ≃ₜ E,
      (∀ q, p (H q)=latticeSignCoverProjection L χ q) ∧
      (∀ q, H (latticeSignCoverDeck L χ q)=τ (H q)) := by
  exact ⟨χ₀,torusDoubleCoverClassificationHomeomorph L p hp τ hτ hne hfib e₀ he₀,
    torusSignCoverToDoubleCover_projection L p hp τ hτ hne hfib e₀ he₀,
    torusDoubleCoverClassification_deck L p hp τ hτ hne hfib e₀ he₀⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusCoverCharacter
#print axioms TwoAxisHelicoid.Paper.torusCoverPlaneLift_translate

#print axioms TwoAxisHelicoid.Paper.torusDoubleCoverClassificationHomeomorph
#print axioms TwoAxisHelicoid.Paper.torusDoubleCoverClassification_deck

#print axioms TwoAxisHelicoid.Paper.torus_double_cover_classification
