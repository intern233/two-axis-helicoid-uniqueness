import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.PullbackCross
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.GradientPullback
import TwoAxisHelicoid.PlateauOperatorInstances

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Bundle Manifold MeasureTheory Function
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The intrinsic Jacobi form uses the actual metric gradient and
canonical Riemannian volume. -/
def intrinsicJacobiEnergy (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (V u : M → ℝ) : ℝ :=
  ∫ x,normGradSqFun g u x-V x*u x^2
    ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g

/-- Exact invariance of the intrinsic Jacobi form under an actual
diffeomorphism, including its volume and gradient factors. -/
theorem intrinsicJacobiEnergy_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (Φ : M ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ N) (V u : N → ℝ)
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u) :
    intrinsicJacobiEnergy (Diffeomorph.pullbackMetricCross g Φ) (V ∘ Φ) (u ∘ Φ)=
      intrinsicJacobiEnergy g V u := by
  have pointwise (x : M) :
      normGradSqFun (Diffeomorph.pullbackMetricCross g Φ) (u ∘ Φ) x=
        normGradSqFun g u (Φ x) :=
    normGradSqFun_eq_of_pullback_inner (Diffeomorph.pullbackMetricCross g Φ) g Φ x
      (Φ.contMDiff.mdifferentiableAt (by simp))
      (Diffeomorph.pullbackMetricCross_inner g Φ x)
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective u
      (smooth.mdifferentiableAt (by simp))
  unfold intrinsicJacobiEnergy
  simp_rw [pointwise]
  rw [riemannianVolumeMeasure_pullback_cross]
  have measurableEmbedding : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  rw [measurableEmbedding.integral_map]
  congr 1
  funext y
  simp only [Function.comp_apply,Φ.apply_symm_apply]

/-- Stability on a surface supplies stability of the same actual metric
and potential in any global smooth coordinate system. No new stability
parameter is attached to the coordinate map. -/
theorem intrinsic_jacobi_stability_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (Φ : M ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ N) (V : N → ℝ)
    (stable : ∀ u : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g V u)
    {u : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (compact : HasCompactSupport u) :
    0 ≤ intrinsicJacobiEnergy (Diffeomorph.pullbackMetricCross g Φ) (V ∘ Φ) u := by
  let v := u ∘ Φ.symm
  have smoothV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ v := smooth.comp Φ.symm.contMDiff
  have compactV : HasCompactSupport v := compact.comp_homeomorph Φ.symm.toHomeomorph
  have nonnegative := stable v smoothV compactV
  rw [←intrinsicJacobiEnergy_pullback g Φ V v smoothV] at nonnegative
  have same : v ∘ Φ=u := by funext x; simp [v]
  rwa [same] at nonnegative

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsicJacobiEnergy_pullback
#print axioms TwoAxisHelicoid.intrinsic_jacobi_stability_pullback
