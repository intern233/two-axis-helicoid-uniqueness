import TwoAxisHelicoid.FiniteGaussSurfaceMetric
import TwoAxisHelicoid.FiniteGaussIntrinsicMassLower
import TwoAxisHelicoid.PartialChartCurvatureIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A curvature-normalized finite Gauss chart forces a positive amount
of true curvature mass on its image in the surface. All volume and
curvature changes of coordinates are proved. -/
theorem actual_finite_gauss_surface_mass_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ : ℝ}
    (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ < min (r/4) (r^2/(128*B)))
    (domain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖G z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r,f (Φ z)=coordinateToEuclidean (X z))
    (normalization : ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) :
    Real.pi*ρ^2/(8*(1+B^2)^2)≤
      ∫ p in Φ '' closedBall (0:ℂ) ρ,-2*surfaceGaussianCurvature g p
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (r/4),isOpen_ball⟩
  have sub : (N : Set ℂ) ⊆ ball (0:ℂ) r := ball_subset_ball (by linarith)
  have within : (N : Set ℂ) ⊆ Φ.source := sub.trans domain
  have inside : closedBall (0:ℂ) ρ ⊆ N :=
    closedBall_subset_ball (small.trans_le (min_le_left _ _))
  have metricEquality := actual_finite_gauss_metric_eq_partialChart g smooth isometric Φ within
    (analytic.mono sub) (fun z hz => derivative z (sub hz)) (fun z hz => same z (sub hz))
  have transformed := partialChart_intrinsic_curvature_integral g Φ within inside
  rw [←metricEquality] at transformed
  rw [transformed]
  set_option backward.isDefEq.respectTransparency false in
    exact actual_finite_gauss_intrinsic_mass_lower positiveR positiveB positiveρ small
      analytic bound derivative normalization

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_surface_mass_lower
