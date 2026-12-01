import TwoAxisHelicoid.HadamardPolarGeometry
import TwoAxisHelicoid.HadamardPolarPullback
import TwoAxisHelicoid.PolarLocalDiffeomorph
import TwoAxisHelicoid.LocalDiffeomorphCurvature

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ,ℂ) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]

/-- The polar scalar Jacobi equation is bound to the actual Riemann
curvature tensor of the given manifold, via the derivative of its
actual exponential parametrization. -/
theorem hadamard_polar_actual_curvature_numerator
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita (I := 𝓘(ℝ,ℂ)) g) x v Y Y) v ≤ 0)
    {z : ℂ} (radius : 0<z.re) :
    let F := framedExpMap (I := 𝓘(ℝ,ℂ)) g p ∘ polarCartesian
    let j := signedPolarDensity (hadamardMetricCoefficients g p)
    metricRm04StandardAt g (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z (1:ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z I) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z I)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z (1:ℂ))=
      -j z*(fderiv ℝ (fun w => fderiv ℝ j w 1) z 1) := by
  intro F j
  have localF : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z :=
    (polarCartesian_local_diffeomorph radius.ne').comp 𝓘(ℝ,ℂ) M
      (GC.Geometry.framedExpMap_isLocalDiffeomorph_of_nonpos g metricNorm p nonpositive
        (polarCartesian z))
  rw [local_diffeomorph_curvature_numerator g localF]
  have positiveJ : 0<j z :=
    signedPolarDensity_positive (hadamard_metric_positive g metricNorm p nonpositive) radius
  have polar : pullbackMetricCoefficients g F=
      polarDiagonalBilinear j := by
    funext w
    exact hadamard_polar_pullback_coefficients g metricNorm p nonpositive w
  have smoothJ : ContDiff ℝ ∞ j :=
    signedPolarDensity_smooth (hadamard_metric_smooth g metricNorm p)
      (hadamard_metric_positive g metricNorm p nonpositive)
  rw [polar]
  have identity := polar_local_curvature_density smoothJ positiveJ
  rw [coefficientSectional_def,polarDiagonalBilinear_radial,
    polarDiagonalBilinear_angular,polarDiagonalBilinear_cross] at identity
  simp only [one_mul,zero_pow (by decide : 2≠0),sub_zero] at identity
  field_simp [positiveJ.ne'] at identity
  nlinarith [identity]

/-- Nonpositive actual curvature makes the actual angular density convex
along every positive radial ray. -/
theorem hadamard_polar_density_radial_convexity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita (I := 𝓘(ℝ,ℂ)) g) x v Y Y) v ≤ 0)
    {z : ℂ} (radius : 0<z.re) :
    let j := signedPolarDensity (hadamardMetricCoefficients g p)
    0≤fderiv ℝ (fun w => fderiv ℝ j w 1) z 1 := by
  intro j
  let F := framedExpMap (I := 𝓘(ℝ,ℂ)) g p ∘ polarCartesian
  have identity := hadamard_polar_actual_curvature_numerator g metricNorm p nonpositive radius
  have actual : metricRm04StandardAt g (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z (1:ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z I) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z I)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z (1:ℂ))≤0 := by
    rw [rm04_eq_inner_riem,g.symm]
    exact nonpositive _ _ _
  have positiveJ : 0<j z :=
    signedPolarDensity_positive (hadamard_metric_positive g metricNorm p nonpositive) radius
  rw [identity] at actual
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hadamard_polar_actual_curvature_numerator
#print axioms TwoAxisHelicoid.hadamard_polar_density_radial_convexity
