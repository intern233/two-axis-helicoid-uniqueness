import TwoAxisHelicoid.PaperActualFiniteJacobiUpper
import TwoAxisHelicoid.PaperPolarMetricUpper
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

/-- Euclidean upper control of the actual finite exponential metric on an inner ball. -/
theorem finite_exponential_metric_upper_of_local_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {κ : ℝ} (hC : 0≤κ)
    (curv : ∀ z∈ball (0:ℂ) R, -κ^2 ≤ coefficientSectional (hadamardMetricCoefficients g p) z 1 Complex.I)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) (v : ℂ) :
    hadamardMetricCoefficients g p z v v ≤ Real.exp (κ*R)^2*‖v‖^2 := by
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
      signedPolarDensity c w ≤ Real.exp (κ*R)*w.re := by
    have same := radialMetricExtension_density_germ b positiveR (by rwa [abs_of_pos positiveW])
    rw [same.self_of_nhds]
    exact finite_exponential_density_upper_of_curvature_bound g p positiveR domain nonpositive hC curv positiveW.le smallW
  have upper := planar_metric_upper_of_polar_density symmetricC positiveC gaussC originC
    (Real.one_le_exp (mul_nonneg hC positiveR.le)) density (mem_ball_zero_iff.mp inside) v
  change radialMetricExtension b R z v v ≤ Real.exp (κ*R)^2*‖v‖^2 at upper
  rwa [radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp inside).le] at upper

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_metric_upper_of_local_curvature
