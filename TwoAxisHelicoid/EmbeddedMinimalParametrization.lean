import TwoAxisHelicoid.SurfaceParameterChartLift
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import TwoAxisHelicoid.MinimalSurfaceGraphChart

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- A smooth actual map into a smoothly embedded surface has smooth
coordinates in the given surface atlas. -/
theorem embedded_surface_parameter_chart_smooth {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (regular : RegularImmersionChart Y e)
    {s : E → M} {u : E} (inside : s u ∈ e.source)
    (smooth : ContDiffAt ℝ ∞ (Y ∘ s) u) : ContDiffAt ℝ ∞ (e ∘ s) u := by
  have cs : ContinuousAt s u := embedded.isInducing.continuousAt_iff.mpr smooth.continuousAt
  have ce : ContinuousAt (e ∘ s) u := (e.continuousAt inside).comp cs
  have data := regular (e (s u)) (e.map_source inside)
  have equal : (Y ∘ e.symm) ∘ (e ∘ s) =ᶠ[𝓝 u] Y ∘ s := by
    filter_upwards [cs.eventually (e.open_source.mem_nhds inside)] with v hv
    exact congrArg Y (e.left_inv hv)
  exact contDiffAt_of_comp_immersion data.1 data.2 ce
    (smooth.congr_of_eventuallyEq equal)

/-- Zero mean curvature in the original atlas holds in every smooth
actual parametrization, without assuming the parametrization is itself
one of the originally supplied charts. -/
theorem embedded_minimal_surface_parameter {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {s : ℂ → M} {u : ℂ} (smooth : ContDiffAt ℝ ∞ (Y ∘ s) u) :
    coordinateMeanCurvature (Y ∘ s) u = 0 := by
  let e := chartAt ℂ (s u)
  have inside : s u ∈ e.source := mem_chart_source ℂ (s u)
  have ds := embedded_surface_parameter_chart_smooth embedded (regular (s u)) inside smooth
  have cs : ContinuousAt s u := embedded.isInducing.continuousAt_iff.mpr smooth.continuousAt
  have equal : Y ∘ s =ᶠ[𝓝 u] (Y ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [cs.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  rw [coordinateMeanCurvature_congr equal]
  exact minimal_surface_reparametrization
    ((regular (s u) _ (e.map_source inside)).1.of_le (by norm_num))
    (ds.of_le (by norm_num)) (minimal (s u))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_surface_parameter_chart_smooth
#print axioms TwoAxisHelicoid.embedded_minimal_surface_parameter
