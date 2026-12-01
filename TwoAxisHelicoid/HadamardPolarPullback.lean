import TwoAxisHelicoid.HadamardMetricCoefficients
import TwoAxisHelicoid.PolarMetricPullback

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


/-- The diagonal coefficient field is the pullback by the actual polar
exponential parametrization into the manifold. -/
theorem hadamard_polar_pullback_coefficients
    (g : SmoothRiemannianMetric I M)
    (metricNorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v Y Y) v ≤ 0) (z : ℂ) :
    pullbackMetricCoefficients g (framedExpMap (I := I) g p ∘ polarCartesian) z=
      polarDiagonalBilinear (signedPolarDensity (hadamardMetricCoefficients g p)) z := by
  have domain : normalFrame (I := I) g p (polarCartesian z)∈expDomain (I := I) g p := by
    rw [expDomain_eq_univ_of_completeSpace g metricNorm p]
    exact mem_univ _
  have chain : mfderiv 𝓘(ℝ,ℂ) I (framedExpMap (I := I) g p ∘ polarCartesian) z=
      (mfderiv 𝓘(ℝ,ℂ) I (framedExpMap (I := I) g p) (polarCartesian z)).comp
        (fderiv ℝ polarCartesian z) := by
    rw [mfderiv_comp z ((contMDiffAt_framedExpMap g p domain).mdifferentiableAt (by simp))
      ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  have pullback : pullbackMetricCoefficients g
      (framedExpMap (I := I) g p ∘ polarCartesian) z=
      polarMetricPullback (hadamardMetricCoefficients g p) z := by
    ext u v
    rw [pullbackMetricCoefficients_apply,chain]
    rfl
  rw [pullback]
  exact polarMetricPullback_eq_diagonal (hadamard_metric_symmetric g p)
    (hadamard_metric_positive g metricNorm p nonpositive)
    (hadamard_metric_gauss g metricNorm p) (hadamard_metric_at_origin g p) z

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hadamard_polar_pullback_coefficients
