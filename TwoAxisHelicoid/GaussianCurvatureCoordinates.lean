import TwoAxisHelicoid.LocalDiffeomorphCurvature
import TwoAxisHelicoid.PlanarCurvatureAlgebra
import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.NormalCoordinates.Frame
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Coordinates.MetricJet.CoefficientSectional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold
open scoped ContDiff Manifold TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis

theorem complex_inner_gram_determinant (a b : ℂ) :
    inner ℝ a a*inner ℝ b b-(inner ℝ a b)^2=(a.re*b.im-a.im*b.re)^2 := by
  have coordinates (u v : ℂ) : inner ℝ u v=u.re*v.re+u.im*v.im := by
    change (v*star u).re=_
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  rw [coordinates,coordinates,coordinates]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- Gaussian curvature in an actual orthonormal frame. -/
def surfaceGaussianCurvature (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) : ℝ :=
  metricRm04StandardAt g p (normalFrame g p 1) (normalFrame g p I)
    (normalFrame g p I) (normalFrame g p 1)

/-- The coefficient Gaussian curvature of a genuine local parametrization
is the intrinsic Gaussian curvature at its image point. -/
theorem local_diffeomorph_gaussian_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {F : ℂ → M} {z : ℂ}
    (isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) :
    coefficientSectional (pullbackMetricCoefficients g F) z 1 I=
      surfaceGaussianCurvature g (F z) := by
  let frame := normalFrame g (F z)
  let D : ℂ →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (F z) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z
  let a := frame.symm (D 1)
  let b := frame.symm (D I)
  let B := fun u v w t : ℂ => metricRm04StandardAt g (F z)
    (frame u) (frame v) (frame w) (frame t)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g (F z)) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g (F z))
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u₁ u₂ v w t
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r u v w t
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro u v w t
      exact actualForm.anti_first _ _ _ _
    · intro u v w t
      exact actualForm.anti_last _ _ _ _
    · intro u v w t
      exact actualForm.bianchi _ _ _ _
  have frameA : frame a=D 1 := frame.apply_symm_apply _
  have frameB : frame b=D I := frame.apply_symm_apply _
  have gram (u v : ℂ) : g.inner (F z) (D u) (D v)=
      inner ℝ (frame.symm (D u)) (frame.symm (D v)) := by
    rw [←normalFrame_inner g (F z)]
    simp only [frame,ContinuousLinearEquiv.apply_symm_apply]
  have denominator : planarMetricDeterminant (pullbackMetricCoefficients g F) z=
      (a.re*b.im-a.im*b.re)^2 := by
    change g.inner (F z) (D 1) (D 1)*g.inner (F z) (D I) (D I)-
      (g.inner (F z) (D 1) (D I))^2=_
    rw [gram,gram,gram]
    exact complex_inner_gram_determinant a b
  have positive (v : ℂ) (nonzero : v≠0) :
      0<pullbackMetricCoefficients g F z v v :=
    pullbackMetricCoefficients_pos g
      (isLocal.mfderivToContinuousLinearEquiv (by simp)).injective nonzero
  have determinantPositive : 0<planarMetricDeterminant (pullbackMetricCoefficients g F) z :=
    planarMetricDeterminant_positive (b := fun _ => pullbackMetricCoefficients g F z)
      (fun _ u v => g.symm _ _ _) (fun _ v h => positive v h) z
  have squareNonzero : (a.re*b.im-a.im*b.re)^2≠0 := by
    rw [←denominator]
    exact determinantPositive.ne'
  have numerator : coefficientRm04 (pullbackMetricCoefficients g F) z 1 I I 1=
      (a.re*b.im-a.im*b.re)^2*surfaceGaussianCurvature g (F z) := by
    rw [←local_diffeomorph_curvature_numerator g isLocal]
    change metricRm04StandardAt g (F z) (D 1) (D I) (D I) (D 1)=_
    rw [←frameA,←frameB]
    exact planar_curvature_numerator_determinant algebraic a b
  rw [coefficientSectional_def,numerator]
  change ((a.re*b.im-a.im*b.re)^2*surfaceGaussianCurvature g (F z))/
    planarMetricDeterminant (pullbackMetricCoefficients g F) z=_
  rw [denominator]
  exact mul_div_cancel_left₀ _ squareNonzero

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_diffeomorph_gaussian_curvature
