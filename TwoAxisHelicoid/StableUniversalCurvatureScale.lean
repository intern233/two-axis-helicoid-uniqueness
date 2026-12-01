import TwoAxisHelicoid.StableImmersedNormalizedMass
import TwoAxisHelicoid.StableNormalizedGaussRadius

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

/-- A fixed positive Gauss-coordinate radius, independent of the surface. -/
def universalStableGaussRadius : ℝ := (1/4096)^2/(256*6)

theorem universalStableGaussRadius_pos : 0<universalStableGaussRadius := by
  norm_num [universalStableGaussRadius]

theorem universalStableGaussRadius_small :
    universalStableGaussRadius < min ((1/4096)/4) ((1/4096)^2/(128*6)) := by
  norm_num [universalStableGaussRadius]

private theorem universal_stable_mass_obstruction :
    ∃ n : ℕ,0<n ∧ ∃ D : ℝ,0≤D ∧
      (∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) ∧
      324*(16*Real.pi/5)*D^2/(n:ℝ)<
        Real.pi*universalStableGaussRadius^2/(8*(1+(6:ℝ)^2)^2) := by
  apply exists_stable_mass_obstruction
  have positive := universalStableGaussRadius_pos
  positivity

/-- The chosen integer only depends on one fixed real bump function and
numerical constants. It does not depend on a manifold, metric or immersion. -/
def universalStableRadiusIndex : ℕ := universal_stable_mass_obstruction.choose

theorem universalStableRadiusIndex_spec :
    0<universalStableRadiusIndex ∧ ∃ D : ℝ,0≤D ∧
      (∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) ∧
      324*(16*Real.pi/5)*D^2/(universalStableRadiusIndex:ℝ)<
        Real.pi*universalStableGaussRadius^2/(8*(1+(6:ℝ)^2)^2) :=
  universal_stable_mass_obstruction.choose_spec

/-- One common curvature constant for all parameter domains and metrics. -/
def universalStableCurvatureConstant : ℝ := 3*(3*(8*(4:ℝ)^universalStableRadiusIndex))

theorem universalStableCurvatureConstant_ge_one : 1≤universalStableCurvatureConstant := by
  have power : (1:ℝ)≤(4:ℝ)^universalStableRadiusIndex := one_le_pow₀ (by norm_num)
  dsimp [universalStableCurvatureConstant]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- A universal finite exponential radius obstruction for an actual
stable normalized immersed minimal surface. The Gauss chart and its
positive mass are conclusions of the preceding construction, not inputs. -/
theorem stable_immersed_universal_exponential_radius :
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
    , (∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2) →
      ¬ (∀ z∈ball (0:ℂ) universalStableCurvatureConstant,normalFrame g p z∈expDomain g p) := by
  obtain ⟨positiveN,D,nonnegativeD,bound,less⟩ := universalStableRadiusIndex_spec
  intro g Y smooth isometric regular minimal p one nonpositive stable curvature domain
  have upper := stable_immersed_normalized_exponential_mass g smooth isometric regular minimal
    p one positiveN domain nonpositive curvature stable nonnegativeD bound
    universalStableGaussRadius_pos universalStableGaussRadius_small
  exact (not_lt_of_ge upper) less

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_universal_exponential_radius
