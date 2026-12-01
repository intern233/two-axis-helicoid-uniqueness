import TwoAxisHelicoid.FiniteExponentialImmersionMetric
import TwoAxisHelicoid.PlanarRiemannianVolume

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The Gauss chart constructed inside the exponential parameter plane
has precisely the pullback of any local extension of the actual metric. -/
theorem finite_exponential_chart_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (p : M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    {Φ : ℂ → ℂ} {z : ℂ} (smoothΦ : DifferentiableAt ℝ Φ z)
    (domain : normalFrame g p (Φ z)∈expDomain g p)
    (same : planarMetricCoefficients h (Φ z)=hadamardMetricCoefficients g p (Φ z))
    (v w : ℂ) :
    pullbackMetricCoefficients h Φ z v w=
      inner ℝ (coordinateToEuclidean (fderiv ℝ ((Y ∘ framedExpMap g p) ∘ Φ) z v))
        (coordinateToEuclidean (fderiv ℝ ((Y ∘ framedExpMap g p) ∘ Φ) z w)) := by
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ framedExpMap g p) (Φ z) :=
    (smooth.contMDiffAt.comp (Φ z) (contMDiffAt_framedExpMap g p domain)).contDiffAt
  rw [fderiv_comp z (smoothX.differentiableAt (by simp)) smoothΦ]
  simp only [ContinuousLinearMap.comp_apply]
  rw [finite_exponential_immersion_metric g smooth isometric p domain]
  change h.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w)=_
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun B => B (fderiv ℝ Φ z v) (fderiv ℝ Φ z w)) same

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_chart_metric
