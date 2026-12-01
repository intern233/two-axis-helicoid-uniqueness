import TwoAxisHelicoid.AnalyticSurfaceContinuation
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- A scalar equation analytic in actual local parameters propagates
from one open patch on a connected space. No compatible analytic atlas
or global parametrization is assumed. -/
theorem analytic_equation_continues_in_local_charts {M : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] {f : M → ℝ}
    (charts : ∀ p : M, ∃ e : OpenPartialHomeomorph M ℂ,
      p∈e.source ∧ AnalyticAt ℝ (f ∘ e.symm) (e p))
    {b : M} (seed : f =ᶠ[𝓝 b] 0) : ∀ p, f p=0 := by
  let P := interior (f ⁻¹' {0})
  have first : b∈P := mem_interior_iff_mem_nhds.mpr seed
  have closedIn : closure P∩(univ:Set M)⊆P := by
    rintro p ⟨limit,_⟩
    obtain ⟨e,source,analytic⟩ := charts p
    obtain ⟨r,positive,near⟩ := Metric.mem_nhds_iff.mp
      ((show ∀ᶠ z in 𝓝 (e p), z∈e.target from
        e.open_target.mem_nhds (e.map_source source)).and analytic.eventually_analyticAt)
    let W := e.source∩e ⁻¹' ball (e p) r
    have openW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
    have member : p∈W := ⟨source,mem_ball_self positive⟩
    obtain ⟨q,qW,qP⟩ := mem_closure_iff.mp limit W openW member
    have zero : (f ∘ e.symm) =ᶠ[𝓝 (e q)] 0 := by
      have atq : f ⁻¹' {0}∈𝓝 q := mem_interior_iff_mem_nhds.mp qP
      exact (e.tendsto_symm qW.1).eventually atq
    have all := (show AnalyticOnNhd ℝ (f ∘ e.symm) (ball (e p) r) from
      fun z hz => (near hz).2).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected qW.2 zero
    have contained : W⊆f ⁻¹' {0} := by
      intro q hq
      have zeroAt : f (e.symm (e q))=(0:ℝ) := all hq.2
      rw [e.left_inv hq.1] at zeroAt
      simpa only [mem_preimage,mem_singleton_iff] using zeroAt
    exact interior_maximal contained openW member
  have all : (univ:Set M)⊆P := isPreconnected_univ.subset_of_closure_inter_subset
    isOpen_interior ⟨b,mem_univ _,first⟩ closedIn
  intro p
  have zeroAt : p∈f ⁻¹' ({0}:Set ℝ) :=
    interior_subset (all (mem_univ p))
  simpa only [mem_preimage,mem_singleton_iff] using zeroAt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analytic_equation_continues_in_local_charts
