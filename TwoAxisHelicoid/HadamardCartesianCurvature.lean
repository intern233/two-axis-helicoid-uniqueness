import TwoAxisHelicoid.HadamardPolarCurvature
import TwoAxisHelicoid.PlanarCurvatureAlgebra
import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Algebraic.TensorMetric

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

/-- The actual Gaussian curvature in Cartesian exponential coordinates
obeys the radial Jacobi equation for the actual polar density. -/
theorem hadamard_cartesian_curvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (metricNorm : IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g) (p : M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita (I := 𝓘(ℝ,ℂ)) g) x v Y Y) v ≤ 0)
    {z : ℂ} (radius : 0<z.re) :
    let b := hadamardMetricCoefficients g p
    let j := signedPolarDensity b
    coefficientSectional b (polarCartesian z) 1 I*j z=
      -radialPartial (radialPartial j) z := by
  intro b j
  let F := framedExpMap (I := 𝓘(ℝ,ℂ)) g p
  let D : ℂ →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (F (polarCartesian z)) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarCartesian z)
  let B := fun a b c d : ℂ =>
    metricRm04StandardAt g (F (polarCartesian z)) (D a) (D b) (D c) (D d)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g (F (polarCartesian z))) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g (F (polarCartesian z)))
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a₁ a₂ c d e
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r a c d e
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro a c d e
      exact actualForm.anti_first _ _ _ _
    · intro a c d e
      exact actualForm.anti_last _ _ _ _
    · intro a c d e
      exact actualForm.bianchi _ _ _ _
  have cartesian : B 1 I I 1=coefficientRm04 b (polarCartesian z) 1 I I 1 :=
    local_diffeomorph_curvature_numerator g
      (GC.Geometry.framedExpMap_isLocalDiffeomorph_of_nonpos g metricNorm p nonpositive
        (polarCartesian z)) 1 I
  have domain : normalFrame (I := 𝓘(ℝ,ℂ)) g p (polarCartesian z)∈expDomain g p := by
    rw [expDomain_eq_univ_of_completeSpace g metricNorm p]
    exact mem_univ _
  have chain : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z=
      D.comp (fderiv ℝ polarCartesian z) := by
    rw [mfderiv_comp z ((contMDiffAt_framedExpMap g p domain).mdifferentiableAt (by simp))
      ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  have numerator := hadamard_polar_actual_curvature_numerator g metricNorm p nonpositive radius
  change metricRm04StandardAt g (F (polarCartesian z))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z (1:ℂ))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z I)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z I)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z (1:ℂ))=
      -j z*radialPartial (radialPartial j) z at numerator
  rw [chain] at numerator
  change metricRm04StandardAt g (F (polarCartesian z))
    (D (fderiv ℝ polarCartesian z 1)) (D (fderiv ℝ polarCartesian z I))
    (D (fderiv ℝ polarCartesian z I)) (D (fderiv ℝ polarCartesian z 1))=_ at numerator
  rw [polarCartesian_radial,polarCartesian_angular] at numerator
  change B (polarUnitDirection z.im) (z.re • (I*polarUnitDirection z.im))
    (z.re • (I*polarUnitDirection z.im)) (polarUnitDirection z.im)=_ at numerator
  rw [planar_curvature_rotated_radial algebraic (polarUnitDirection_norm z.im),cartesian] at numerator
  have positiveJ : 0<j z :=
    signedPolarDensity_positive (hadamard_metric_positive g metricNorm p nonpositive) radius
  have positiveDet : 0<planarMetricDeterminant b (polarCartesian z) :=
    planarMetricDeterminant_positive (hadamard_metric_symmetric g p)
      (hadamard_metric_positive g metricNorm p nonpositive) _
  have square : (j z)^2=z.re^2*planarMetricDeterminant b (polarCartesian z) := by
    change (signedPolarDensity (hadamardMetricCoefficients g p) z)^2=_
    rw [signedPolarDensity_eq_radial_area (hadamard_metric_symmetric g p)
      (hadamard_metric_gauss g metricNorm p) (hadamard_metric_at_origin g p),mul_pow]
    change z.re^2*(Real.sqrt (planarMetricDeterminant b (polarCartesian z)))^2=_
    rw [Real.sq_sqrt positiveDet.le]
  have multiplied : coefficientRm04 b (polarCartesian z) 1 I I 1*(j z)^2=
      (-j z*radialPartial (radialPartial j) z)*planarMetricDeterminant b (polarCartesian z) := by
    rw [square,←numerator]
    ring
  have cancelled : coefficientRm04 b (polarCartesian z) 1 I I 1*j z=
      -radialPartial (radialPartial j) z*planarMetricDeterminant b (polarCartesian z) := by
    apply (mul_left_cancel₀ positiveJ.ne' : j z*_ = j z*_ → _)
    nlinarith [multiplied]
  change coefficientRm04 b (polarCartesian z) 1 I I 1/
    planarMetricDeterminant b (polarCartesian z)*j z=_
  rw [div_mul_eq_mul_div,cancelled,mul_div_cancel_right₀ _ positiveDet.ne']

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hadamard_cartesian_curvature_density
