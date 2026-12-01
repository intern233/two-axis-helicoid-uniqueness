import TwoAxisHelicoid.PaperPuncturedMultiplierCotangent

/-! The literal pair has holomorphic sections in the ordinary pullback atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

theorem paperPuncturedSpinorPair_analytic {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) (C : ℂ)
    (i : Fin 2) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun q => (⟨q,paperPuncturedSpinorPair ht a m C i q⟩ :
        Bundle.TotalSpace ℂ (PuncturedMultiplierFiber (rhombicPeriodPair t ht)
          (latticeSpinParity (rhombicPeriodPair t ht) m)))) := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  let S := ![paperSpinorOneSection ht a m C,paperSpinorTwoSection ht a m C] i
  intro q
  have hi : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (multiplierBundleSectionMap L χ S) q.1 := by
    fin_cases i
    · exact (paperSpinorSections_analytic ht a m C q.1 q.2).1
    · exact (paperSpinorSections_analytic ht a m C q.1 q.2).2
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id,?_⟩
  have h := (Bundle.contMDiffAt_totalSpace.mp hi).2.comp q
    (puncturedTorusHolomorphicInclusion L).contMDiff.contMDiffAt
  exact h

theorem paperPuncturedSpinorPair_smooth {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) (C : ℂ)
    (i : Fin 2) :
    ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun q => (⟨q,paperPuncturedSpinorPair ht a m C i q⟩ :
        Bundle.TotalSpace ℂ (PuncturedMultiplierFiber (rhombicPeriodPair t ht)
          (latticeSpinParity (rhombicPeriodPair t ht) m)))) := by
  intro q
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (paperPuncturedSpinorPair_analytic ht a m C i q)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le le_top⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperPuncturedSpinorPair_analytic

#print axioms TwoAxisHelicoid.Paper.paperPuncturedSpinorPair_smooth
