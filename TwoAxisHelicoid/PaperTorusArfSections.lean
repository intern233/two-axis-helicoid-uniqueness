import TwoAxisHelicoid.PaperTorusHomologyArfBasis
import TwoAxisHelicoid.PaperAllMultiplierSections

/-! For every multiplier spin line on every marked complex torus, the
normalized Gauss sum over actual singular H₁ equals the parity of the
ordinary analytic section space. Neither side is defined to be the other. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Classical Topology
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem latticeCharacter_generators_zero_iff :
    (χ (periodGeneratorPeriod L 0)=0 ∧ χ (periodGeneratorPeriod L 1)=0) ↔ χ=0 := by
  constructor
  · intro h
    apply (latticeCharacterPairEquiv L).injective
    exact Prod.ext h.1 h.2
  · rintro rfl
    simp

theorem torusHomologySpinArf_eq_character :
    torusHomologySpinArf L χ=if χ=0 then -1 else 1 := by
  simp only [torusHomologySpinArf_eq,latticeCharacter_generators_zero_iff]

/-- The torus case of the manuscript's parity identity, with genuine
singular homology and genuine holomorphic bundle sections. -/
theorem torusHomologySpinArf_eq_analytic_sections :
    torusHomologySpinArf L χ=
      (-1 : ℝ)^(Module.finrank ℂ (MultiplierAnalyticSection L χ)) := by
  rw [torusHomologySpinArf_eq_character,analyticMultiplierSections_finrank]
  by_cases h : χ=0 <;> simp [h]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusHomologySpinArf_eq_analytic_sections
