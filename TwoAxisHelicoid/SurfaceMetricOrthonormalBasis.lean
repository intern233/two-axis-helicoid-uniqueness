import TwoAxisHelicoid.EuclideanSecondFormPotential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- An actual orthonormal tangent basis, constructed from the metric. -/
def surfaceMetricOrthonormalBasis (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) :
    Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ,ℂ) p) :=
  Complex.orthonormalBasisOneI.toBasis.map (normalFrame g p).toLinearEquiv

theorem surfaceMetricOrthonormalBasis_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (i : Fin 2) :
    surfaceMetricOrthonormalBasis g p i=normalFrame g p (![1,I] i) := by
  simp only [surfaceMetricOrthonormalBasis,Module.Basis.map_apply,
    OrthonormalBasis.coe_toBasis,Complex.coe_orthonormalBasisOneI]
  rfl

theorem surfaceMetricOrthonormalBasis_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (i j : Fin 2) :
    g.inner p (surfaceMetricOrthonormalBasis g p i) (surfaceMetricOrthonormalBasis g p j)=
      if i=j then 1 else 0 := by
  rw [surfaceMetricOrthonormalBasis_apply,surfaceMetricOrthonormalBasis_apply,normalFrame_inner]
  simpa only [Complex.coe_orthonormalBasisOneI] using
    Complex.orthonormalBasisOneI.inner_eq_ite i j

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem euclidean_riemann_pairing_zero (x : E)
    (u v w a : TangentSpace 𝓘(ℝ,E) x) :
    (euclideanMetric (E := E)).inner x
      (riemannOp (LeviCivita (euclideanMetric (E := E))) x u v w) a=0 := by
  rw [(euclideanMetric (E := E)).symm,←rm04_eq_inner_riem,
    metricRm04StandardAt_apply,euclideanMetric_metricRm04At_eq_zero]
  rfl

theorem euclideanSecondFormNormSq_eq_frame_sum
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (f : M → E) (p : M) :
    euclideanSecondFormNormSq g f p=
      ∑ i : Fin 2,∑ j : Fin 2,
        (euclideanMetric (E := E)).inner (f p)
          (secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f p
            (surfaceMetricOrthonormalBasis g p i) (surfaceMetricOrthonormalBasis g p j))
          (secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f p
            (surfaceMetricOrthonormalBasis g p i) (surfaceMetricOrthonormalBasis g p j)) := by
  simp only [surfaceMetricOrthonormalBasis_apply,euclideanMetric_inner,real_inner_self_eq_norm_sq]
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surfaceMetricOrthonormalBasis_inner
#print axioms TwoAxisHelicoid.euclidean_riemann_pairing_zero
