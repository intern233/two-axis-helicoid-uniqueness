import TwoAxisHelicoid.PlateauOperatorInstances
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Naturality.Pullback.CoefficientChart

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

theorem coefficientRm04_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (same : b=ᶠ[𝓝 z] c) (v w t u : E) :
    coefficientRm04 b z v w t u=coefficientRm04 c z v w t u := by
  have gram : coefficientGram b=ᶠ[𝓝 z] coefficientGram c := by
    filter_upwards [same] with y hy
    simp only [coefficientGram,hy]
  unfold coefficientRm04
  rw [jet2_congr_of_eventuallyEq gram]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The actual Riemann curvature numerator of a smooth metric agrees
with the coefficient curvature in every genuine local parametrization. -/
theorem local_diffeomorph_curvature_numerator
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) {F : E → M} {z : E}
    (isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F z) (v w : E) :
    metricRm04StandardAt g (F z) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F z v)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F z w) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F z w)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F z v)=
      coefficientRm04 (pullbackMetricCoefficients g F) z v w w v := by
  obtain ⟨Φ,hz,sameOn⟩ := isLocal
  have same : F=ᶠ[𝓝 z] Φ := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz) sameOn
  have metricSame : pullbackMetricCoefficients g F=ᶠ[𝓝 z] pullbackMetricCoefficients g Φ := by
    filter_upwards [same.eventuallyEq_nhds] with y hy
    ext a b
    change (g.inner (F y) : E →L[ℝ] E →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F y : E →L[ℝ] E) a)
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F y : E →L[ℝ] E) b)=_
    rw [hy.eq_of_nhds,hy.mfderiv_eq]
    rfl
  have coordinate := metricRm04StandardAt_partialDiffeomorph_eq_coefficientRm04 g Φ hz v w
  rw [coefficientRm04_germ metricSame]
  convert coordinate using 1
  rw [same.eq_of_nhds,same.mfderiv_eq,same.eq_of_nhds]
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_diffeomorph_curvature_numerator
