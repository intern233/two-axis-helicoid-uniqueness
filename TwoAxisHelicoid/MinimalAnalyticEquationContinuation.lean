import TwoAxisHelicoid.AnalyticEquationLocalCharts
import TwoAxisHelicoid.MinimalManifoldComplexStructure

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Real analyticity in actual local coordinates is a consequence of
regular minimality, without an oriented or conformal atlas input. -/
theorem regular_minimal_local_analytic_parameters {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) : ∃ e : OpenPartialHomeomorph M ℂ, p∈e.source ∧
      AnalyticAt ℝ (Y ∘ e.symm) (e p) := by
  let d := chartAt ℂ p
  have source : p∈d.source := mem_chart_source ℂ p
  have target := d.map_source source
  have data := regular p (d p) target
  have zero : ∀ᶠ w in 𝓝 (d p), coordinateMeanCurvature (Y ∘ d.symm) w=0 := by
    filter_upwards [d.open_target.mem_nhds target] with w hw
    exact minimal_surface_chart_meanCurvature_zero regular minimal (regular p) hw
  obtain ⟨k,inside,_,_,_,harmonic,_⟩ := regular_minimal_chart_actual_complex_data
    (data.1.of_le (by norm_num)) data.2 zero
  refine ⟨d.trans k,⟨source,inside⟩,?_⟩
  exact analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (harmonic.comp_CLM (ContinuousLinearMap.proj j))

/-- An actual minimal surface satisfying an analytic ambient equation
on one patch satisfies it throughout its connected parameter manifold. -/
theorem minimal_surface_analytic_equation_continues {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {G : (Fin 3 → ℝ) → ℝ} (analytic : AnalyticOnNhd ℝ G univ)
    {p : M} (seed : (G ∘ Y) =ᶠ[𝓝 p] 0) : ∀ q, G (Y q)=0 := by
  apply analytic_equation_continues_in_local_charts _ seed
  intro q
  obtain ⟨e,source,data⟩ := regular_minimal_local_analytic_parameters regular minimal q
  refine ⟨e,source,?_⟩
  exact (analytic _ (mem_univ _)).comp (f:=Y ∘ e.symm) data

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_surface_analytic_equation_continues
