import TwoAxisHelicoid.FiniteExponentialCurvatureData
import TwoAxisHelicoid.LocalJacobiMass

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A finite-radius curvature mass estimate for the actual exponential
metric. Its area bounds, coefficient regularity, Gaussian sign and radial
Jacobi identity are all derived from the actual metric geometry.
The only analytic input is local Jacobi stability on the stated disk. -/
theorem finite_exponential_stable_curvature_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) →
      0≤planarMetricJacobiEnergy (hadamardMetricCoefficients g p)
        (fun z => -2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)*
      metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*(smoothRadialBump (1/4) z)^2)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  let R : ℝ := 3*(8*(4:ℝ)^n)
  have positiveR : 0<R := by dsimp [R]; positivity
  have positiveS : 0<8*(4:ℝ)^n := by positivity
  have inclusion : ball (0:ℂ) R⊆ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have continuousK := finite_exponential_gaussian_continuous g p positiveR domain nonpositive
  have nonnegativeV (z : ℂ) (hz : z∈ball (0:ℂ) R) :
      0≤-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive (inclusion hz))
  have jacobi (z : ℂ) (hz : 0<z.re) (hr : z.re≤4*(4:ℝ)^n) :
      (-2*coefficientSectional (hadamardMetricCoefficients g p) (polarCartesian z) 1 I)*
        signedPolarDensity (hadamardMetricCoefficients g p) z=
        2*radialPartial (radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))) z := by
    have identity := finite_exponential_curvature_density g p positiveS
      (fun w hw => domain w (inclusion hw)) nonpositive hz
      (by nlinarith [pow_pos (by norm_num : (0:ℝ)<4) n] : z.re<8*(4:ℝ)^n)
    change coefficientSectional (hadamardMetricCoefficients g p) (polarCartesian z) 1 I*
      signedPolarDensity (hadamardMetricCoefficients g p) z=
      -radialPartial (radialPartial (signedPolarDensity (hadamardMetricCoefficients g p))) z at identity
    nlinarith [identity]
  exact local_jacobi_potential_mass_bound positiveN (data.1.mono inclusion)
    (fun z hz => data.2.1 z (inclusion hz)) (fun z hz => data.2.2.1 z (inclusion hz))
    (fun z hz => data.2.2.2.1 z (inclusion hz)) (hadamard_metric_at_origin g p)
    (continuousK.const_mul (-2)) nonnegativeV jacobi stable nonnegativeD bound

variable [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ,ℂ) M]
  [IsContinuousRiemannianBundle ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]

/-- The same estimate from compactness of one finite intrinsic closed
ball, without completeness of the surface or a prescribed polar density. -/
theorem compact_ball_stable_curvature_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (compact : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (closedEBall p (ENNReal.ofReal (3*(3*(8*(4:ℝ)^n))))))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f⊆ball (0:ℂ) (4*(4:ℝ)^n) →
      0≤planarMetricJacobiEnergy (hadamardMetricCoefficients g p)
        (fun z => -2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ z : ℂ,(-2*coefficientSectional (hadamardMetricCoefficients g p) z 1 I)*
      metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*(smoothRadialBump (1/4) z)^2)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) :=
  finite_exponential_stable_curvature_mass g p positiveN
    (fun _ hz => framed_exp_domain_of_compact_ball g metricNorm p compact hz)
    nonpositive stable nonnegativeD bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_stable_curvature_mass
#print axioms TwoAxisHelicoid.compact_ball_stable_curvature_mass
