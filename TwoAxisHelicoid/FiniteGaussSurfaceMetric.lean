import TwoAxisHelicoid.FiniteGaussIntrinsicMetric
import TwoAxisHelicoid.IntrinsicJacobiPartialChart

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- A finite Gauss parametrization of an isometrically immersed surface
induces exactly the surface's partial-chart metric. -/
theorem actual_finite_gauss_metric_eq_partialChart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {N : TopologicalSpace.Opens ℂ} (within : (N : Set ℂ) ⊆ Φ.source)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ G N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈N,f (Φ z)=coordinateToEuclidean (X z)) :
    actualFiniteGaussMetric N analytic derivative=partialChartMetric g Φ within := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  have germ : f ∘ (Φ : ℂ → M)=ᶠ[𝓝 (q:ℂ)] coordinateToEuclidean ∘ X :=
    Filter.eventuallyEq_of_mem (N.isOpen.mem_nhds q.property) same
  have chain := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
    (I'' := 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))) (q:ℂ)
    ((smooth.mdifferentiable (by simp)) (Φ q))
    (Φ.mdifferentiableAt (by simp) (within q.property))
  rw [germ.mfderiv_eq,mfderiv_eq_fderiv] at chain
  change fderiv ℝ (coordinateToEuclidean ∘ X) (q:ℂ)=
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f (Φ q) :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) : ℂ →L[ℝ] ℂ) at chain
  have computed := euclideanChartMetric_inner N (coordinateToEuclidean ∘ X)
    (actual_finite_gauss_euclidean_data N analytic derivative).1
    (actual_finite_gauss_euclidean_data N analytic derivative).2.1 q v w
  change (actualFiniteGaussMetric N analytic derivative).inner q v w=
    inner ℝ (fderiv ℝ (coordinateToEuclidean ∘ X) q v)
      (fderiv ℝ (coordinateToEuclidean ∘ X) q w) at computed
  have innerEquality := congrArg₂ (inner ℝ)
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) chain)
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) chain)
  exact computed.trans (innerEquality.trans
    ((isometric (Φ q) _ _).trans (partialChartMetric_inner g Φ within q v w).symm))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_metric_eq_partialChart
