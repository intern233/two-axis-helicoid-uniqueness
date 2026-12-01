import TwoAxisHelicoid.PartialChartIntegral
import TwoAxisHelicoid.GaussianCurvatureNaturality
import TwoAxisHelicoid.BallChartMetricExtension

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens ℂ) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens ℂ) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- Actual curvature mass is invariant under genuine partial coordinates. -/
theorem partialChart_intrinsic_curvature_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source)
    {A : Set ℂ} (inside : A ⊆ U) :
    (∫ p in Φ '' A,-2*surfaceGaussianCurvature g p
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ q in (Subtype.val : U → ℂ) ⁻¹' A,
        -2*surfaceGaussianCurvature (partialChartMetric g Φ within) q
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (partialChartMetric g Φ within) := by
  rw [partialChartMetric_setIntegral g Φ within _ inside]
  apply integral_congr_ae
  filter_upwards with q
  rw [partialChartMetric_gaussian_curvature]

/-- The integral of true Gaussian curvature on a chart image equals
the coefficient curvature density in that same chart. The positive
global metric extension is constructed internally. -/
theorem ball_chart_curvature_density_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {R : ℝ} (positiveR : 0<R) (domain : ball (0:ℂ) (3*R) ⊆ Φ.source)
    {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A ⊆ ball (0:ℂ) R) :
    (∫ p in Φ '' A,-2*surfaceGaussianCurvature g p
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ z in A,(-2*coefficientSectional (pullbackMetricCoefficients g Φ) z 1 Complex.I)*
        metricCartesianAreaDensity (pullbackMetricCoefficients g Φ) z := by
  obtain ⟨h,coefficients⟩ := exists_ball_chart_metric_extension g Φ positiveR domain
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have within : (U : Set ℂ) ⊆ Φ.source :=
    (ball_subset_ball (by linarith : R≤3*R)).trans domain
  have same (q : U) (v w : ℂ) : h.inner (q:ℂ) v w=
      g.inner (Φ q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) w) :=
    congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B v w)
      (coefficients q (ball_subset_closedBall q.property))
  rw [partialChart_planar_setIntegral g Φ within h same _ measurableA inside]
  apply setIntegral_congr_fun measurableA
  intro z hz
  have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
    ⟨Φ,within (inside hz),fun _ _ => rfl⟩
  have area : metricCartesianAreaDensity (planarMetricCoefficients h) z=
      metricCartesianAreaDensity (pullbackMetricCoefficients g Φ) z :=
    congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ =>
      Real.sqrt (B 1 1*B Complex.I Complex.I-(B 1 Complex.I)^2))
      (coefficients z (ball_subset_closedBall (inside hz)))
  dsimp only
  rw [←local_diffeomorph_gaussian_curvature g isLocal,area,mul_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ball_chart_curvature_density_integral
