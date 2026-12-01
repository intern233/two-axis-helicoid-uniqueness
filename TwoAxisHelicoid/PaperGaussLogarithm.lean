import TwoAxisHelicoid.PaperMarkedGaussLogOrder
import TwoAxisHelicoid.GaussLogUniqueInteger

/-! Definition-Lemma 6.7 for the same original surface, unit normal,
compactification and divisor-normalized marking. The end order is derived
from the geometric surface. Both identities also hold as meromorphic germs
at every point, including the divisor and the puncture. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2400000

theorem GaussIntegerLogFormula.germs {t a : ℝ} {ht : 0<t} {g : ℂ → ℂ} {m : ℤ}
    (h : GaussIntegerLogFormula (a:=a) ht g m) :
    (∀ z : ℂ,logDeriv g =ᶠ[𝓝[≠] z] thetaGaussLogDerivative t a ht m) ∧
    ∃ C : ℂ,C≠0 ∧ ∀ z : ℂ,g =ᶠ[𝓝[≠] z] fun w=> -I*C*thetaGauss t a m w := by
  have off (z : ℂ) : ∀ᶠ w in 𝓝[≠] z,w∉gaussLogPoleSet (rhombicPeriodPair t ht) a :=
    latticePoleSet_punctured_avoids (rhombicPeriodPair t ht)
      (show ({0,(a:ℂ),-(a:ℂ)}:Set ℂ).Finite by simp) z
  refine ⟨fun z=>(off z).mono fun w hw=>h.1 w hw,?_⟩
  obtain ⟨C,hC,eq⟩:=h.2
  exact ⟨C,hC,fun z=>(off z).mono fun w hw=>eq w hw⟩

namespace Paper

/-- The divisor normalization is exactly the conclusion of Lemma 6.5;
no logarithmic pole, principal part, integer, or phase is assumed. -/
theorem paper_definition_lemma_6_7 {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {t a : ℝ} (ht : 0<t),a∈Ioo (0:ℝ) 1 →
    ∀ (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    GaussZeroPoleData t a ht (paperMarkedGauss N J) →
    ∃! m : ℤ,GaussIntegerLogFormula (a:=a) ht (paperMarkedGauss N J) m := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  intro t a ht ha J zero hol inv data
  exact data.unique_integer_log_formula ht ha
    (paper_marked_gauss_log_order standard hS normal unit E hE J zero hol inv)

end Paper
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GaussIntegerLogFormula.germs
#print axioms TwoAxisHelicoid.Paper.paper_definition_lemma_6_7
