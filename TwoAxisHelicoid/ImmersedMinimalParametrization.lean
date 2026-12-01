import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.ChartNormalDerivativeTransport
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology
open scoped Topology ContDiff

/-- Continuity of the parameter map and a regular immersion chart are
enough to recover smooth parameters. No global embedding is needed. -/
theorem continuous_surface_parameter_chart_smooth {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : M → Fin 3 → ℝ}
    {e : OpenPartialHomeomorph M ℂ} (regular : RegularImmersionChart Y e)
    {s : E → M} {u : E} (inside : s u∈e.source)
    (continuous : ContinuousAt s u) (smooth : ContDiffAt ℝ ∞ (Y ∘ s) u) :
    ContDiffAt ℝ ∞ (e ∘ s) u := by
  have ce : ContinuousAt (e ∘ s) u := (e.continuousAt inside).comp continuous
  have data := regular (e (s u)) (e.map_source inside)
  have equal : (Y ∘ e.symm) ∘ (e ∘ s)=ᶠ[𝓝 u] Y ∘ s := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside)] with v hv
    exact congrArg Y (e.left_inv hv)
  exact contDiffAt_of_comp_immersion data.1 data.2 ce (smooth.congr_of_eventuallyEq equal)

/-- Actual minimality transports along a continuous smooth spatial
parametrization of an immersed surface. -/
theorem continuous_minimal_surface_parameter {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {s : ℂ → M} {u : ℂ} (continuous : ContinuousAt s u)
    (smooth : ContDiffAt ℝ ∞ (Y ∘ s) u) :
    coordinateMeanCurvature (Y ∘ s) u=0 := by
  let e := chartAt ℂ (s u)
  have inside : s u∈e.source := mem_chart_source ℂ (s u)
  have ds := continuous_surface_parameter_chart_smooth (regular (s u)) inside continuous smooth
  have equal : Y ∘ s=ᶠ[𝓝 u] (Y ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  rw [coordinateMeanCurvature_congr equal]
  exact minimal_surface_reparametrization
    ((regular (s u) _ (e.map_source inside)).1.of_le (by norm_num))
    (ds.of_le (by norm_num)) (minimal (s u))

/-- The norm of the actual chart-normal derivative is intrinsic to a
regular immersed minimal surface. Neither an embedding nor a chosen
global unit normal is required. -/
theorem continuous_minimal_parameter_chart_curvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {s : ℂ → M} {u : ℂ} (continuous : ContinuousAt s u)
    (data : ∀ᶠ w in 𝓝 u,ContDiffAt ℝ ∞ (Y ∘ s) w ∧ Injective (fderiv ℝ (Y ∘ s) w))
    (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ s)) u v‖=
      surfaceCurvatureScale Y (s u)*‖coordinateToEuclidean (fderiv ℝ (Y ∘ s) u v)‖ := by
  let e := chartAt ℂ (s u)
  let k := e ∘ s
  let F := Y ∘ e.symm
  have inside : s u∈e.source := mem_chart_source ℂ (s u)
  have target : k u∈e.target := e.map_source inside
  have ds : ContDiffAt ℝ ∞ k u :=
    continuous_surface_parameter_chart_smooth (regular (s u)) inside continuous data.self_of_nhds.1
  have equal : Y ∘ s=ᶠ[𝓝 u] F ∘ k := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  have ry : ∀ᶠ w in 𝓝 (k u),ContDiffAt ℝ 2 F w ∧ Injective (fderiv ℝ F w) := by
    filter_upwards [e.open_target.mem_nhds target] with w hw
    exact ⟨((regular (s u)) w hw).1.of_le (by norm_num),((regular (s u)) w hw).2⟩
  have rx : ∀ᶠ w in 𝓝 u,ContDiffAt ℝ 2 (Y ∘ s) w ∧ Injective (fderiv ℝ (Y ∘ s) w) :=
    data.mono (fun _ h => ⟨h.1.of_le (by norm_num),h.2⟩)
  have transport := chart_normal_derivative_norm_of_change equal (ds.of_le (by norm_num)) rx ry v
  rw [transport]
  have curvature := regular_minimal_chart_normal_derivative_length (regular (s u)) target
    (minimal (s u)) (fderiv ℝ k u v)
  change ‖fderiv ℝ (euclideanUnitChartNormal F) (k u) (fderiv ℝ k u v)‖=
    surfaceCurvatureScale Y (s u)*‖coordinateToEuclidean (fderiv ℝ F (k u) (fderiv ℝ k u v))‖ at curvature
  rw [curvature]
  have chain := fderiv_comp u (ry.self_of_nhds.1.differentiableAt two_ne_zero)
    (ds.differentiableAt (by simp))
  rw [equal.fderiv_eq,chain]
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_minimal_parameter_chart_curvature
