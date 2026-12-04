import TwoAxisHelicoid.PaperSignedHeightCriticalFiberCountability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function

theorem HasSignedHolomorphicHeightCharts.countable_exceptional_values {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] {u v : M → ℝ} (data : HasSignedHolomorphicHeightCharts u v) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c∉B, ∀ p : M, u p=c → IsLocalHomeomorphOn (fun q => (u q,v q)) {p} := by
  by_cases non : ∃ p q, u p ≠ u q
  · exact data.countable_critical_values non
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  refine ⟨{u p₀},countable_singleton _,?_⟩
  intro c cb p eq
  have same : u p₀=u p := by_contra (fun ne => non ⟨p₀,p,ne⟩)
  exact (cb (same.trans eq).symm).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSignedHolomorphicHeightCharts.countable_exceptional_values
