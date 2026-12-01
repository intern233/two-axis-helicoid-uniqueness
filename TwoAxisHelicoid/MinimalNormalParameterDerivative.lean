import TwoAxisHelicoid.SurfaceParameterChartLift
import TwoAxisHelicoid.ContinuousMinimalNormalCurvature

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- The genuine normal derivative in any actual parametrization of
the embedded minimal surface has length equal to curvature times spatial
speed. The parametrization and its tangent directions are identified by
the inverse embedding, not supplied as independent geometric assumptions. -/
theorem minimal_normal_parameter_derivative {M E : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {s : E → M} {u : E} {D : E →L[ℝ] SurfaceEuclideanSpace}
    (parameter : HasFDerivAt ((coordinateToEuclidean ∘ Y) ∘ s) D u) :
    ∃ A : E →L[ℝ] SurfaceEuclideanSpace, HasFDerivAt (N ∘ s) A u ∧
      ∀ v, ‖A v‖ = surfaceCurvatureScale Y (s u) * ‖D v‖ ∧ ⟪D v,N (s u)⟫ = 0 := by
  have position : HasFDerivAt (Y ∘ s) (surfaceCartesianEquiv.toContinuousLinearMap.comp D) u := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, surfaceCartesian_toEuclidean] using
      surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp u parameter
  let q := s u
  let e := chartAt ℂ q
  have inside : s u ∈ e.source := mem_chart_source ℂ q
  obtain ⟨T, coordinate, identifies⟩ := embedded_surface_parameter_chart_derivative
    embedded (regular q) inside position
  have tangent (v : E) : coordinateToEuclidean
      (fderiv ℝ (Y ∘ e.symm) (e q) (T v)) = D v := by
    have h := congrArg (fun A => A v) identifies
    change fderiv ℝ (Y ∘ e.symm) (e q) (T v) = surfaceCartesianEquiv (D v) at h
    rw [h, surfaceEuclidean_toCartesian]
  obtain ⟨smooth, length⟩ := continuous_minimal_normal_derivative_length
    regular minimal continuous unit perpendicular q
  let A := (fderiv ℝ (N ∘ e.symm) (e q)).comp T
  have cs : ContinuousAt s u := embedded.isInducing.continuousAt_iff.mpr position.continuousAt
  have equal : N ∘ s =ᶠ[𝓝 u] (N ∘ e.symm) ∘ (e ∘ s) := by
    filter_upwards [cs.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg N (e.left_inv hv)).symm
  refine ⟨A, (smooth.differentiableAt_one.hasFDerivAt.comp u coordinate).congr_of_eventuallyEq equal, ?_⟩
  intro v
  have h := length (T v)
  change ‖A v‖ = surfaceCurvatureScale Y q *
    ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) (T v))‖ at h
  rw [tangent] at h
  exact ⟨h, by rw [← tangent]; exact perpendicular q (T v)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_normal_parameter_derivative
