import TwoAxisHelicoid.FiniteGaussSurfaceMass

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- Actual metric agreement only on a Gauss chart identifies its induced
metric. No global immersion outside that chart is needed. -/
theorem actualFiniteGaussMetric_eq_partialChart_of_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {N : TopologicalSpace.Opens ℂ} (within : (N : Set ℂ)⊆Φ.source)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ G N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (metric : ∀ z∈N,∀ v w : ℂ,pullbackMetricCoefficients g Φ z v w=
      inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (coordinateToEuclidean (fderiv ℝ X z w))) :
    actualFiniteGaussMetric N analytic derivative=partialChartMetric g Φ within := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  have computed := euclideanChartMetric_inner N (coordinateToEuclidean ∘ X)
    (actual_finite_gauss_euclidean_data N analytic derivative).1
    (actual_finite_gauss_euclidean_data N analytic derivative).2.1 q v w
  have differential := (coordinateToEuclidean.hasFDerivAt.comp (q:ℂ)
    (derivative q q.property).differentiableAt.hasFDerivAt).fderiv
  change (actualFiniteGaussMetric N analytic derivative).inner q v w=
    inner ℝ (fderiv ℝ (coordinateToEuclidean ∘ X) q v)
      (fderiv ℝ (coordinateToEuclidean ∘ X) q w) at computed
  rw [differential] at computed
  exact computed.trans ((metric q q.property v w).symm.trans
    (partialChartMetric_inner g Φ within q v w).symm)

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A normalized finite Gauss chart forces true curvature mass on its
image whenever its local induced metric matches the target metric. -/
theorem actual_local_gauss_surface_mass_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ : ℝ}
    (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ < min (r/4) (r^2/(128*B)))
    (domain : ball (0:ℂ) r⊆Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖G z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (metric : ∀ z∈ball (0:ℂ) r,∀ v w : ℂ,pullbackMetricCoefficients g Φ z v w=
      inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (coordinateToEuclidean (fderiv ℝ X z w)))
    (normalization : ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) :
    Real.pi*ρ^2/(8*(1+B^2)^2)≤
      ∫ p in Φ '' closedBall (0:ℂ) ρ,-2*surfaceGaussianCurvature g p
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (r/4),isOpen_ball⟩
  have sub : (N : Set ℂ)⊆ball (0:ℂ) r := ball_subset_ball (by linarith)
  have within : (N : Set ℂ)⊆Φ.source := sub.trans domain
  have inside : closedBall (0:ℂ) ρ⊆N := closedBall_subset_ball (small.trans_le (min_le_left _ _))
  have metricEquality := actualFiniteGaussMetric_eq_partialChart_of_coefficients g Φ within
    (analytic.mono sub) (fun z hz => derivative z (sub hz)) (fun z hz => metric z (sub hz))
  have transformed := partialChart_intrinsic_curvature_integral g Φ within inside
  rw [←metricEquality] at transformed
  rw [transformed]
  set_option backward.isDefEq.respectTransparency false in
    exact actual_finite_gauss_intrinsic_mass_lower positiveR positiveB positiveρ small
      analytic bound derivative normalization

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_local_gauss_surface_mass_lower
