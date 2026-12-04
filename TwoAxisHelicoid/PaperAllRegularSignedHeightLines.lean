import TwoAxisHelicoid.PaperOpenRealCoordinateLineParametrization
import TwoAxisHelicoid.PaperPhysicalConjugateGlobalOnLevelComponent
import TwoAxisHelicoid.PaperSignedHeightCriticalFiberCountability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Outside a countable set of heights, every actual component is a real
line, with conjugate height a single global coordinate of convex range. -/
theorem HasSignedHolomorphicHeightCharts.countable_exceptions_all_lines {M : Type*}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    {u v : M → ℝ} (data : HasSignedHolomorphicHeightCharts u v) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c∉B, ∀ p : u ⁻¹' {c},
      IsOpenEmbedding (fun q : connectedComponent p => v q.val.val) ∧
        Convex ℝ (range (fun q : connectedComponent p => v q.val.val)) ∧
          Nonempty (ℝ ≃ₜ connectedComponent p) := by
  by_cases non : ∃ p q, u p≠u q
  · obtain ⟨B,count,good⟩ := data.countable_critical_values non
    refine ⟨B,count,?_⟩
    intro c cb p
    obtain ⟨coord,conv⟩ := real_conjugate_embeds_regular_component u v p (fun q _ => good c cb q.val q.property)
    let _ : ConnectedSpace (connectedComponent p) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact ⟨coord,conv,open_real_coordinate_gives_real_line coord⟩
  · obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
    refine ⟨{u p₀},countable_singleton _,?_⟩
    intro c cb p
    have flat : u p₀ = u p.val := by_contra (fun ne => non ⟨p₀,p.val,ne⟩)
    exact (cb (flat.trans p.property).symm).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSignedHolomorphicHeightCharts.countable_exceptions_all_lines
