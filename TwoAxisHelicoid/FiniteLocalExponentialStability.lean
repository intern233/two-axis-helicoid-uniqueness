import TwoAxisHelicoid.FiniteExponentialStableMass
import TwoAxisHelicoid.LocalParametrizationIntrinsicStability

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Actual intrinsic stability passes to the finite exponential domain.
No injectivity of the exponential map is assumed. -/
theorem finite_exponential_stability_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {f : ℂ → ℝ} (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (support : tsupport f⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (hadamardMetricCoefficients g p)
      (fun z => -2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I) f := by
  have localDiffeo := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  exact intrinsic_gaussian_stability_local_parametrization g stable positiveR localDiffeo
    smooth compact support

/-- A finite exponential domain on an intrinsically stable nonpositively curved
surface has a quantitative central curvature-mass bound. All analytic
and coordinate stability assumptions of the earlier estimate are derived. -/
theorem finite_intrinsic_stable_mass_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)*
      metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*(smoothRadialBump (1/4) z)^2)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  apply finite_exponential_stable_curvature_mass g p positiveN domain nonpositive
    ?_ nonnegativeD bound
  intro f smooth compact support
  exact finite_exponential_stability_without_injectivity g p (by positivity)
    (fun z hz => domain z (ball_subset_ball (by nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n] :
      3*(4*(4:ℝ)^n)≤3*(3*(8*(4:ℝ)^n))) hz)) nonpositive stable smooth compact support

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_intrinsic_stable_mass_without_injectivity
