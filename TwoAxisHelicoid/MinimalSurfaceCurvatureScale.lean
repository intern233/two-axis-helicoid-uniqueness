import TwoAxisHelicoid.MinimalChartCurvatureScale
import TwoAxisHelicoid.MinimalManifoldComplexStructure

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

/-- The actual unsigned principal-curvature scale at a surface point,
initially evaluated in its preferred real smooth chart. -/
noncomputable def surfaceCurvatureScale {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (X : M → Fin 3 → ℝ) (q : M) : ℝ :=
  chartCurvatureScale (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)

theorem surfaceCurvatureScale_nonnegative {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (X : M → Fin 3 → ℝ) (q : M) : 0 ≤ surfaceCurvatureScale X q :=
  Real.sqrt_nonneg _

/-- This curvature scale can be evaluated in any overlapping regular
chart; no continuity of the choice `chartAt` is required. -/
theorem surfaceCurvatureScale_eq_in_chart {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {X : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {e : OpenPartialHomeomorph M ℂ} (re : RegularImmersionChart X e)
    {q : M} (inside : q ∈ e.source) :
    surfaceCurvatureScale X q = chartCurvatureScale (X ∘ e.symm) (e q) :=
  regular_minimal_chart_curvature_scale_eq (regular q) re (mem_chart_source ℂ q) inside
    (minimal q) (minimal_surface_chart_meanCurvature_zero regular minimal re (e.map_source inside))

/-- Continuous actual curvature on a smooth minimal immersion, proved
from derivatives in its original real charts and chart invariance. -/
theorem surfaceCurvatureScale_continuous {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {X : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) :
    Continuous (surfaceCurvatureScale X) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let e := chartAt ℂ q
  have qe : q ∈ e.source := mem_chart_source ℂ q
  have ce : ContinuousAt (chartCurvatureScale (X ∘ e.symm)) (e q) :=
    regular_minimal_chart_curvature_scale_continuousAt (regular q)
      (fun _ h => minimal_surface_chart_meanCurvature_zero regular minimal (regular q) h)
      (e.map_source qe)
  have equal : surfaceCurvatureScale X =ᶠ[𝓝 q]
      (fun p => chartCurvatureScale (X ∘ e.symm) (e p)) := by
    filter_upwards [e.open_source.mem_nhds qe] with p hp
    exact surfaceCurvatureScale_eq_in_chart regular minimal (regular q) hp
  exact (ce.comp (e.continuousAt qe)).congr equal.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surfaceCurvatureScale_eq_in_chart
#print axioms TwoAxisHelicoid.surfaceCurvatureScale_continuous
