import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.LocalPolarCoordinateCurvature
import TwoAxisHelicoid.RadialExtensionJacobi
import TwoAxisHelicoid.FiniteExponentialCurvatureData
import TwoAxisHelicoid.RadialDensityComparison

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

/-- Actual finite exponential coordinates have angular Jacobi density
at least the Euclidean radius on a nonpositively curved surface. -/
theorem finite_exponential_density_ge_radius
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {z : ℂ} (radius : 0≤z.re) (small : z.re<R) :
    z.re≤signedPolarDensity (hadamardMetricCoefficients g p) z := by
  let b := hadamardMetricCoefficients g p
  let c := radialMetricExtension b R
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have smoothC := radialMetricExtension_smooth positiveR data.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have originC (u v : ℂ) : c 0 u v=inner ℝ u v := by
    unfold c
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le)]
    exact hadamard_metric_at_origin g p u v
  have convex (w : ℂ) (positiveW : 0<w.re) (smallW : w.re<R) :
      0≤radialPartial (radialPartial (signedPolarDensity c)) w := by
    have same := radialMetricExtension_density_germ b positiveR
      (by rwa [abs_of_pos positiveW])
    have equalSecond := (radialPartial_congr_germ (radialPartial_congr_germ same)).self_of_nhds
    rw [equalSecond]
    have jacobi := finite_exponential_curvature_density g p positiveR domain nonpositive positiveW smallW
    have sign := finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive
      (z := polarCartesian w) (by rw [mem_ball_zero_iff,polarCartesian_norm,abs_of_pos positiveW]; linarith)
    have positiveJ : 0<signedPolarDensity b w := by
      rw [←same.self_of_nhds]
      exact signedPolarDensity_positive positiveC positiveW
    have product := mul_nonpos_of_nonpos_of_nonneg sign positiveJ.le
    rw [jacobi] at product
    linarith
  have bound := radial_density_ge_radius (signedPolarDensity_smooth smoothC positiveC)
    positiveR (signedPolarDensity_axis c)
    (signedPolarDensity_radial_derivative_at_origin smoothC positiveC originC) convex radius small
  have same := radialMetricExtension_density_germ b positiveR (by rwa [abs_of_nonneg radius])
  rwa [same.self_of_nhds] at bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_density_ge_radius
