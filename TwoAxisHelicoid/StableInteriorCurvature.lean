import TwoAxisHelicoid.StableUniversalCurvatureEstimate
import TwoAxisHelicoid.IntrinsicBallContainment

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- One compact intrinsic ball controls curvature uniformly on its
concentric inner half, using the same universal constant. -/
theorem stable_immersed_inner_ball_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (p : M) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ENNReal.ofReal (2*R)})
    {q : M} (inside : riemannianEDistOf g p q≤ENNReal.ofReal R) :
    surfaceCurvatureScale Y q≤2*universalStableCurvatureConstant/R := by
  have inclusion := intrinsic_surface_ball_subset_of_radius_sum g p q positive.le positive.le
    inside (by linarith : R+R≤2*R)
  have compactQ : IsCompact {x | riemannianEDistOf g q x≤ENNReal.ofReal (2*(R/2))} := by
    have radius : 2*(R/2)=R := by ring
    rw [radius]
    exact compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g q positive.le) inclusion
  have estimate := stable_immersed_universal_curvature_estimate g smooth isometric regular minimal
    nonpositive stable q (R/2) (by positivity) compactQ
  apply (le_div_iff₀ positive).mpr
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_inner_ball_curvature
