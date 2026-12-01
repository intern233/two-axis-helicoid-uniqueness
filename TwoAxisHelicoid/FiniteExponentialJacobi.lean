import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.LocalPolarCoordinateCurvature
import TwoAxisHelicoid.RadialExtensionJacobi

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

/-- The actual finite exponential metric satisfies the scalar radial
Jacobi identity throughout its inner disk. Completeness and any behavior
of the exponential outside the specified finite domain are unnecessary. -/
theorem finite_exponential_curvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {z : ℂ} (radius : 0<z.re) (small : z.re<R) :
    let b := hadamardMetricCoefficients g p
    let j := signedPolarDensity b
    coefficientSectional b (polarCartesian z) 1 I*j z=
      -radialPartial (radialPartial j) z := by
  intro b j
  let c := radialMetricExtension b R
  let F := framedExpMap (I := 𝓘(ℝ,ℂ)) g p
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have smallBall : ball (0:ℂ) R⊆ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have smoothC := radialMetricExtension_smooth positiveR data.1
  have symmetricC := radialMetricExtension_symmetric positiveR data.2.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have gaussC := radialMetricExtension_gauss positiveR data.2.2.2.1
  have originC (u v : ℂ) : c 0 u v=inner ℝ u v := by
    unfold c
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le)]
    exact hadamard_metric_at_origin g p u v
  have smoothF : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) R) :=
    fun w hw => (contMDiffAt_framedExpMap g p (domain w (smallBall hw))).contMDiffWithinAt
  have metric : EqOn (pullbackMetricCoefficients g F) c (ball (0:ℂ) R) := by
    intro w hw
    exact (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hw).le).symm
  have localF : ∀ w∈ball (0:ℂ) R,IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F w :=
    fun w hw => data.2.2.2.2 ⟨w,smallBall hw⟩
  have inside : polarCartesian z∈ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,polarCartesian_norm,abs_of_pos radius]
    exact small
  have identity := local_cartesian_curvature_density g smoothC symmetricC positiveC gaussC originC
    isOpen_ball smoothF metric localF radius inside
  have metricSame : c=ᶠ[𝓝 (polarCartesian z)] b := by
    filter_upwards [isOpen_ball.mem_nhds inside] with w hw
    exact radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hw).le
  have same := radialMetricExtension_density_germ b positiveR
    (by rw [abs_of_pos radius]; exact small)
  have derivativeSame := (radialPartial_congr_germ (radialPartial_congr_germ same)).self_of_nhds
  change coefficientSectional c (polarCartesian z) 1 I*signedPolarDensity c z=
    -radialPartial (radialPartial (signedPolarDensity c)) z at identity
  rw [coefficientSectional_germ metricSame,same.self_of_nhds,derivativeSame] at identity
  exact identity

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_curvature_density
