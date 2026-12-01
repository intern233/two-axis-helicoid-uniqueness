import TwoAxisHelicoid.FiniteExponentialDensityComparison
import TwoAxisHelicoid.PolarMetricExpansion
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

/-- The differential of the finite normal exponential does not shrink
length on a nonpositively curved surface. Only finite exponential
existence is required; no global metric or injectivity assumption. -/
theorem finite_exponential_metric_dominates_euclidean
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) (v : ℂ) :
    ‖v‖^2≤hadamardMetricCoefficients g p z v v := by
  let b := hadamardMetricCoefficients g p
  let c := radialMetricExtension b R
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have symmetricC := radialMetricExtension_symmetric positiveR data.2.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have gaussC := radialMetricExtension_gauss positiveR data.2.2.2.1
  have originC (u w : ℂ) : c 0 u w=inner ℝ u w := by
    unfold c
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le)]
    exact hadamard_metric_at_origin g p u w
  have density (w : ℂ) (positiveW : 0<w.re) (smallW : w.re<R) :
      w.re≤signedPolarDensity c w := by
    have same := radialMetricExtension_density_germ b positiveR (by rwa [abs_of_pos positiveW])
    rw [same.self_of_nhds]
    exact finite_exponential_density_ge_radius g p positiveR domain nonpositive positiveW.le smallW
  have lower := planar_metric_lower_of_polar_density symmetricC positiveC gaussC originC
    density (mem_ball_zero_iff.mp inside) v
  change ‖v‖^2≤radialMetricExtension b R z v v at lower
  rwa [radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp inside).le] at lower

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_metric_dominates_euclidean
