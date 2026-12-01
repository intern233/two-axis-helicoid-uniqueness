import TwoAxisHelicoid.FiniteExponentialJacobi
import TwoAxisHelicoid.CoefficientCurvatureContinuity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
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

theorem finite_exponential_gaussian_nonpositive
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (domain : ∀ z∈Ω,normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {z : ℂ} (inside : z∈Ω) :
    coefficientSectional (hadamardMetricCoefficients g p) z 1 I≤0 := by
  have data := finite_exponential_metric_data g p openΩ domain nonpositive
  have numerator := local_diffeomorph_curvature_numerator g (data.2.2.2.2 ⟨z,inside⟩) 1 I
  have actual : metricRm04StandardAt g (framedExpMap g p z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) z (1:ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) z I)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) z I)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) z (1:ℂ))≤0 := by
    rw [rm04_eq_inner_riem,g.symm]
    exact nonpositive _ _ _
  rw [numerator] at actual
  have determinant : 0<planarMetricDeterminant (hadamardMetricCoefficients g p) z :=
    planarMetricDeterminant_positive
      (b := fun _ => hadamardMetricCoefficients g p z)
      (fun _ => data.2.1 z inside) (fun _ => data.2.2.1 z inside) 0
  exact div_nonpos_of_nonpos_of_nonneg actual determinant.le

/-- Curvature of the actual finite normal-coordinate metric is continuous
inside the finite domain. The smooth extension is only a proof device,
and its curvature agrees on an open neighborhood of every interior point. -/
theorem finite_exponential_gaussian_continuous
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    ContinuousOn (fun z => coefficientSectional (hadamardMetricCoefficients g p) z 1 I)
      (ball (0:ℂ) R) := by
  let b := hadamardMetricCoefficients g p
  let c := radialMetricExtension b R
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have smoothC := radialMetricExtension_smooth positiveR data.1
  have symmetricC := radialMetricExtension_symmetric positiveR data.2.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have continuousC := planar_coefficientSectional_continuous smoothC symmetricC positiveC
  intro z hz
  have metricSame : b=ᶠ[𝓝 z] c := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hw).le).symm
  have curvatureSame : (fun w => coefficientSectional b w 1 I)=ᶠ[𝓝 z]
      (fun w => coefficientSectional c w 1 I) := by
    filter_upwards [metricSame.eventuallyEq_nhds] with w hw
    exact coefficientSectional_germ hw 1 I
  exact (continuousC.continuousAt.congr_of_eventuallyEq curvatureSame).continuousWithinAt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_gaussian_nonpositive
#print axioms TwoAxisHelicoid.finite_exponential_gaussian_continuous
