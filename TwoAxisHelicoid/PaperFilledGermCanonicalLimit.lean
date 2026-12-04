import Mathlib.Topology.Separation.Hausdorff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology

/-- Mutually compatible continuous local fillings are canonically recovered
by limits on deleted neighborhoods. This applies to any closed discrete
collection of isolated removable singularities at once. -/
theorem canonical_deleted_neighborhood_filling {M E : Type*} [TopologicalSpace M] [T1Space M]
    [TopologicalSpace E] [T2Space E] (f : M → E)
    (notisolated : ∀ p : M, (𝓝[≠] p).NeBot)
    (existsLim : ∀ p : M, ∃ e : E, Tendsto f (𝓝[≠] p) (𝓝 e)) :
    ∃ F : M → E, (∀ p : M, Tendsto f (𝓝[≠] p) (𝓝 (F p))) ∧
      ∀ (O : Set M) (c : M) (g : M → E), IsOpen O → ContinuousOn g O →
        (∀ z ∈ O, z ≠ c → f z = g z) → EqOn F g O := by
  choose F limit using existsLim
  refine ⟨F,limit,?_⟩
  intro O c g op ct eq p po
  let _ := notisolated p
  have avoid : ∀ᶠ z in 𝓝[≠] p, z ≠ c := by
    by_cases same : p = c
    · subst c
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds same)
  have agree : f =ᶠ[𝓝[≠] p] g := by
    filter_upwards [nhdsWithin_le_nhds (op.mem_nhds po),avoid] with z zo nz using eq z zo nz
  have trg := ((ct p po).continuousAt (op.mem_nhds po)).tendsto.mono_left (nhdsWithin_le_nhds (s:={p}ᶜ))
  exact tendsto_nhds_unique (limit p) (trg.congr' agree.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.canonical_deleted_neighborhood_filling

