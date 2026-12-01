import TwoAxisHelicoid.TorusHolomorphicAtlasEquivalence
import TwoAxisHelicoid.RhombicLattice

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1400000

/-- The first sentence of 6.1(2) preserves the actual complex atlas,
puncture, and both normalized physical reflections. -/
theorem paper_negative_rhombic_marking {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (E : Y) (R Q : Y → Y)
    {t : ℝ} (ht : 0<t) (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J)
    (inv : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm) (zero : J E=0)
    (refl : ∀ x,J (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x))
    (reflQ : ∀ x,J (Q x)= -periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x)) :
    ∃ Jminus : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht),
      (∀ x,Jminus x= -J x) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Jminus ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Jminus.symm ∧ Jminus E=0 ∧
      (∀ x,Jminus (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (Jminus x)) ∧
      (∀ x,Jminus (Q x)= -periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (Jminus x)) := by
  let L:=rhombicPeriodPair t ht
  let Jminus:=J.trans (Homeomorph.neg (PeriodTorus L))
  refine ⟨Jminus,fun _ => rfl,(periodTorus_neg_contMDiff L).comp hol,
    inv.comp (periodTorus_neg_contMDiff L),?_,?_,?_⟩
  · change -J E=0
    rw [zero,neg_zero]
  · intro x
    change -J (R x)=periodTorusConjugation _ _ (-J x)
    rw [refl]
    exact (periodTorusConjugation_neg _ _ (J x)).symm
  · intro x
    change -J (Q x)= -periodTorusConjugation _ _ (-J x)
    rw [reflQ]
    exact congrArg Neg.neg (periodTorusConjugation_neg _ _ (J x)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_negative_rhombic_marking
