import TwoAxisHelicoid.HadamardMetricCoefficients
import TwoAxisHelicoid.PolarMetricPullback
import TwoAxisHelicoid.PolarLocalCurvature

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle ℂ (fun x : M ↦ TangentSpace I x)]


/-- The density comes from the derivative of the actual exponential map
and the actual Riemannian metric. Its regularity and polar initial data
are conclusions of complete nonpositive-curvature geometry. -/
theorem hadamard_actual_polar_metric
    (g : SmoothRiemannianMetric I M)
    (metricNorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v ≤ 0) :
    let b := hadamardMetricCoefficients g p
    let j := signedPolarDensity b
    ContDiff ℝ ∞ j ∧
      (∀ z : ℂ,0<z.re → 0<j z) ∧
      (∀ θ : ℝ,j ((θ:ℂ)*Complex.I)=0) ∧
      (∀ θ : ℝ,fderiv ℝ j ((θ:ℂ)*Complex.I) 1=1) ∧
      (∀ z,polarMetricPullback b z=polarDiagonalBilinear j z) ∧
      (∀ z : ℂ,0<z.re →
        DifferentialGeometry.Analysis.coefficientSectional (polarMetricPullback b) z 1 Complex.I*j z=
          -fderiv ℝ (fun w => fderiv ℝ j w 1) z 1) := by
  intro b j
  have smoothB := hadamard_metric_smooth g metricNorm p
  have positiveB := hadamard_metric_positive g metricNorm p nonpositive
  have gauss := hadamard_metric_gauss g metricNorm p
  have origin := hadamard_metric_at_origin g p
  have smoothJ : ContDiff ℝ ∞ j := signedPolarDensity_smooth smoothB positiveB
  have positiveJ : ∀ z : ℂ,0<z.re → 0<j z := fun z hz =>
    signedPolarDensity_positive positiveB hz
  have diagonal : polarMetricPullback b=polarDiagonalBilinear j := by
    funext z
    exact polarMetricPullback_eq_diagonal (hadamard_metric_symmetric g p)
      positiveB gauss origin z
  refine ⟨smoothJ,positiveJ,signedPolarDensity_axis b,
    signedPolarDensity_radial_derivative_at_origin smoothB positiveB origin,
    congrFun diagonal,?_⟩
  intro z hz
  rw [diagonal]
  exact polar_local_curvature_density smoothJ (positiveJ z hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hadamard_actual_polar_metric
