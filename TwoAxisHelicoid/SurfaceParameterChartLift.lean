import TwoAxisHelicoid.SurfaceCurveChartLift

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Differentiability of any finite- or infinite-dimensional parameter
map into the actual embedded surface lifts to its regular surface chart.
The derivative identity identifies the actual ambient differential. -/
theorem embedded_surface_parameter_chart_derivative {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (regular : RegularImmersionChart Y e)
    {s : E → M} {u : E} {A : E →L[ℝ] (Fin 3 → ℝ)}
    (inside : s u ∈ e.source) (parameter : HasFDerivAt (Y ∘ s) A u) :
    ∃ D : E →L[ℝ] ℂ, HasFDerivAt (e ∘ s) D u ∧
      (fderiv ℝ (Y ∘ e.symm) (e (s u))).comp D = A := by
  let z := e (s u)
  have cs : ContinuousAt s u := embedded.isInducing.continuousAt_iff.mpr parameter.continuousAt
  have ce : ContinuousAt (e ∘ s) u := (e.continuousAt inside).comp cs
  have data := regular z (e.map_source inside)
  obtain ⟨τ, smooth, inverse⟩ := regular_smooth_surface_local_inverse
    (data.1.of_le (by norm_num)) data.2
  have point : (Y ∘ e.symm) z = Y (s u) := congrArg Y (e.left_inv inside)
  have dτ : HasFDerivAt τ (fderiv ℝ τ (Y (s u))) (Y (s u)) :=
    ((point ▸ smooth).differentiableAt (by norm_num)).hasFDerivAt
  have inverseParameter : e ∘ s =ᶠ[𝓝 u] τ ∘ (Y ∘ s) := by
    filter_upwards [cs.eventually (e.open_source.mem_nhds inside), ce.eventually inverse] with v hv hi
    change e (s v) = τ (Y (s v))
    simpa only [Function.comp_apply, e.left_inv hv] using hi.symm
  let D := (fderiv ℝ τ (Y (s u))).comp A
  have coordinate : HasFDerivAt (e ∘ s) D u :=
    (dτ.comp u parameter).congr_of_eventuallyEq inverseParameter
  have position : Y ∘ s =ᶠ[𝓝 u] (Y ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [cs.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  have ambient := (data.1.differentiableAt (by simp)).hasFDerivAt.comp u coordinate
  exact ⟨D, coordinate, (ambient.congr_of_eventuallyEq position).unique parameter⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_surface_parameter_chart_derivative
