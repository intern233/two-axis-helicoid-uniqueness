import TwoAxisHelicoid.PlanarRiemannianVolume
import TwoAxisHelicoid.IntrinsicJacobiRestriction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by
  let : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  infer_instance

/-- Set integrals for a genuine planar metric carry its actual area
density, including all canonical measure normalization factors. -/
theorem planar_riemannian_setIntegral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (f : ℂ → ℝ)
    {A : Set ℂ} (measurableA : MeasurableSet A) :
    (∫ z in A,f z ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) g)=
      ∫ z in A,metricCartesianAreaDensity (planarMetricCoefficients g) z*f z := by
  rw [←integral_indicator measurableA,planar_riemannian_integral,
    ←integral_indicator measurableA]
  apply integral_congr_ae
  filter_upwards with z
  by_cases inside : z∈A
  · simp only [indicator_of_mem inside]
  · simp only [indicator_of_notMem inside,mul_zero]

/-- A metric on an actual open planar submanifold can be integrated
using any smooth extension which agrees there. This theorem proves
the measure transport, rather than postulating a coordinate measure. -/
theorem planar_open_metric_setIntegral
    (N : TopologicalSpace.Opens ℂ)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ (q : N) (v w : ℂ),g.inner q v w=h.inner (q:ℂ) v w)
    (f : ℂ → ℝ) {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A⊆N) :
    (∫ q in (Subtype.val : N → ℂ) ⁻¹' A,f q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) g)=
      ∫ z in A,metricCartesianAreaDensity (planarMetricCoefficients h) z*f z := by
  have equality : g=h.restrictOpen N := SmoothRiemannianMetric.ext_inner same
  have embedding : MeasurableEmbedding (Subtype.val : N → ℂ) :=
    N.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel N)
  have transformed := embedding.setIntegral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) (h.restrictOpen N)) f A
  rw [riemannianVolumeMeasure_map_restrictOpen h N,
    Measure.restrict_restrict measurableA,inter_eq_left.mpr inside] at transformed
  rw [equality,←transformed]
  exact planar_riemannian_setIntegral h f measurableA

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_open_metric_setIntegral
