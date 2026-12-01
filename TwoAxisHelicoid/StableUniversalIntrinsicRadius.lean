import TwoAxisHelicoid.StableUniversalCurvatureScale
import TwoAxisHelicoid.FiniteExponentialDistance

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The normalized obstruction stated entirely in the intrinsic distance
of the actual smooth metric. Exponential existence and Gauss charts are
both derived; compact intrinsic balls supply the finite continuation. -/
theorem stable_immersed_universal_intrinsic_radius :
    ∀
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (_ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (_ : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_ : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_ : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (_ : surfaceCurvatureScale Y p=1)
    (_ : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (_ : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    , (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal (1/32) → surfaceCurvatureScale Y q≤2) →
      ¬ IsCompact {q | riemannianEDistOf g p q≤ENNReal.ofReal universalStableCurvatureConstant} := by
  have obstruction := stable_immersed_universal_exponential_radius (M := M)
  intro g Y smooth isometric regular minimal p one
    nonpositive stable curvature compact
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) universalStableCurvatureConstant) :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  apply obstruction g smooth isometric regular minimal p one
    nonpositive stable ?_ domain
  intro z hz
  apply curvature
  have large := universalStableCurvatureConstant_ge_one
  have inside : z∈ball (0:ℂ) universalStableCurvatureConstant :=
    ball_subset_ball (by linarith : (1:ℝ)/32≤universalStableCurvatureConstant) hz
  exact (finite_exponential_distance_le_norm g p domain inside).trans
    (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_universal_intrinsic_radius
