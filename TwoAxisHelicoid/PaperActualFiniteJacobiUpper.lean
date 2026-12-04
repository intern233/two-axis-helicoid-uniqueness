import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.LocalPolarCoordinateCurvature
import TwoAxisHelicoid.RadialExtensionJacobi
import TwoAxisHelicoid.FiniteExponentialCurvatureData
import TwoAxisHelicoid.PaperRadialJacobiUpper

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

/-- Upper volume density in finite exponential charts under an actual local lower
curvature bound. -/
theorem finite_exponential_density_upper_of_curvature_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {κ : ℝ} (hC : 0≤κ)
    (curv : ∀ z∈ball (0:ℂ) R, -κ^2 ≤ coefficientSectional (hadamardMetricCoefficients g p) z 1 Complex.I)
    {z : ℂ} (radius : 0≤z.re) (small : z.re<R) :
    signedPolarDensity (hadamardMetricCoefficients g p) z ≤ Real.exp (κ*R)*z.re := by
  let b := hadamardMetricCoefficients g p
  let c := radialMetricExtension b R
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have smoothC := radialMetricExtension_smooth positiveR data.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have originC (u v : ℂ) : c 0 u v=inner ℝ u v := by
    unfold c
    rw [radialMetricExtension_eq_on_inner b positiveR (by simpa using positiveR.le)]
    exact hadamard_metric_at_origin g p u v
  have upper (w : ℂ) (positiveW : 0<w.re) (smallW : w.re<R) :
      radialPartial (radialPartial (signedPolarDensity c)) w ≤ κ^2*signedPolarDensity c w := by
    have same := radialMetricExtension_density_germ b positiveR (by rwa [abs_of_pos positiveW])
    have equalSecond := (radialPartial_congr_germ (radialPartial_congr_germ same)).self_of_nhds
    rw [equalSecond,same.self_of_nhds]
    have jacobi := finite_exponential_curvature_density g p positiveR domain nonpositive positiveW smallW
    have lower := curv (polarCartesian w) (by rwa [mem_ball_zero_iff, polarCartesian_norm, abs_of_pos positiveW])
    have positiveJ : 0 < signedPolarDensity b w := by
      rw [←same.self_of_nhds]
      exact signedPolarDensity_positive positiveC positiveW
    have weighted := mul_le_mul_of_nonneg_right lower positiveJ.le
    change coefficientSectional b (polarCartesian w) 1 Complex.I*signedPolarDensity b w =
      -radialPartial (radialPartial (signedPolarDensity b)) w at jacobi
    change -κ^2*signedPolarDensity b w ≤ coefficientSectional b (polarCartesian w) 1 Complex.I*signedPolarDensity b w at weighted
    rw [jacobi] at weighted
    linarith only [weighted]
  have bound := radial_density_upper_of_jacobi_inequality (signedPolarDensity_smooth smoothC positiveC)
    positiveR hC (signedPolarDensity_axis c)
    (signedPolarDensity_radial_derivative_at_origin smoothC positiveC originC)
    (fun _ h _ => (signedPolarDensity_positive positiveC h).le) upper radius small
  have same := radialMetricExtension_density_germ b positiveR (by rwa [abs_of_nonneg radius])
  rwa [same.self_of_nhds] at bound

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.finite_exponential_density_upper_of_curvature_bound
