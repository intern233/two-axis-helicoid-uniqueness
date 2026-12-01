import TwoAxisHelicoid.PaperTorusDoubleCoverClassification
import TwoAxisHelicoid.PaperMultiplierSpinCharacter
import TwoAxisHelicoid.PuncturedSignCover

/-! The actual compact multiplier-sign cover restricted to the punctured
torus, with its literal deck map and lifted generator paths. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1500000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def puncturedSignDeck : PuncturedSignCover L χ ≃ₜ PuncturedSignCover L χ :=
  (latticeSignCoverDeck L χ).subtype (fun v => by rw [latticeSignCoverProjection_deck])

theorem puncturedSignDeck_involutive : Function.Involutive (puncturedSignDeck L χ) :=
  fun v => Subtype.ext (latticeSignCoverDeck_involutive L χ v.1)

theorem puncturedSignDeck_free (v : PuncturedSignCover L χ) : puncturedSignDeck L χ v≠v :=
  fun h => latticeSignCoverDeck_ne L χ v.1 (congrArg Subtype.val h)

theorem puncturedSignDeck_projection (v : PuncturedSignCover L χ) :
    puncturedSignCoverProjection L χ (puncturedSignDeck L χ v)=puncturedSignCoverProjection L χ v :=
  Subtype.ext (latticeSignCoverProjection_deck L χ v.1)

theorem puncturedSignCover_fibers (v w : PuncturedSignCover L χ) :
    puncturedSignCoverProjection L χ v=puncturedSignCoverProjection L χ w ↔
      v=w ∨ v=puncturedSignDeck L χ w := by
  rw [Subtype.ext_iff]
  change latticeSignCoverProjection L χ v.1=latticeSignCoverProjection L χ w.1 ↔ _
  rw [latticeSignCoverProjection_fibers]
  simp only [Subtype.ext_iff]
  rfl

theorem puncturedSignCover_isCoveringMap : IsCoveringMap (puncturedSignCoverProjection L χ) :=
  (latticeSignCoverProjection_isCoveringMap L χ).restrictPreimage {b | b≠0}

def puncturedSignGeneratorLift (i : Fin 2) : C(unitInterval,PuncturedSignCover L χ) :=
  ⟨fun t => puncturedSignCoverMk L χ (puncturedBasisLine L i t,0),
    (puncturedSignCoverMk_continuous L χ).comp
      (((puncturedBasisLine_continuous L i).comp continuous_subtype_val).prodMk continuous_const)⟩

def puncturedSignGeneratorBase : PuncturedSignCover L χ :=
  puncturedSignCoverMk L χ (puncturedBasisLine L 0 0,0)

theorem puncturedSignGeneratorLift_projection (i : Fin 2) (t : unitInterval) :
    puncturedSignCoverProjection L χ (puncturedSignGeneratorLift L χ i t)=
      puncturedTorusGeneratorLoop L i t := rfl

theorem puncturedSignGeneratorLift_zero (i : Fin 2) :
    puncturedSignGeneratorLift L χ i 0=puncturedSignGeneratorBase L χ := by
  apply Subtype.ext
  change latticeSignCoverMk L χ (periodBasisLine L i 0,0)=
    latticeSignCoverMk L χ (periodBasisLine L 0 0,0)
  simp only [periodBasisLine,zero_smul,add_zero]

theorem puncturedSignGeneratorLift_one (i : Fin 2) :
    puncturedSignGeneratorLift L χ i 1=
      twoSheetAction (puncturedSignDeck L χ) (χ (periodGeneratorPeriod L i))
        (puncturedSignGeneratorBase L χ) := by
  have hv : periodBasisLine L i 1=periodBasisLine L 0 0+(periodGeneratorPeriod L i).1 := by
    simp only [periodBasisLine,zero_smul,one_smul,add_zero,periodGeneratorPeriod_val]
  rcases zmod_two_cases (χ (periodGeneratorPeriod L i)) with h | h
  · simp only [h,twoSheetAction_zero]
    apply Subtype.ext
    change latticeSignCoverMk L χ (periodBasisLine L i 1,0)=
      latticeSignCoverMk L χ (periodBasisLine L 0 0,0)
    rw [hv,latticeSignCoverMk_translate,h,sub_zero]
  · simp only [h,twoSheetAction_one]
    apply Subtype.ext
    change latticeSignCoverMk L χ (periodBasisLine L i 1,0)=
      latticeSignCoverDeck L χ (latticeSignCoverMk L χ (periodBasisLine L 0 0,0))
    rw [hv,latticeSignCoverMk_translate,h,latticeSignCoverDeck_mk]
    norm_num only [zero_sub,zero_add]
    rw [show (-1 : ZMod 2)=1 by decide]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedSignCover_isCoveringMap
#print axioms TwoAxisHelicoid.Paper.puncturedSignGeneratorLift_one
