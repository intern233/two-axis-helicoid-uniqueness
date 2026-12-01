import TwoAxisHelicoid.PolarDiagonalMetric
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Surface.DivergenceForm

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex DifferentialGeometry.Analysis
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

theorem polar_diagonal_connection_P (j : ℂ → ℝ) :
    surfaceConnectionP (polarDiagonalBilinear j) 1 I=0 := by
  funext z
  simp [surfaceConnectionP]

theorem polar_diagonal_connection_Q {j : ℂ → ℝ}
    (smooth : Differentiable ℝ j) (positive : ∀ z, 0<j z) :
    surfaceConnectionQ (polarDiagonalBilinear j) 1 I=
      fun z => fderiv ℝ j z 1 := by
  funext z
  have square := ((smooth z).hasFDerivAt.pow 2).fderiv
  have derivative : fderiv ℝ (fun w => (j w)^2) z 1=2*j z*(fderiv ℝ j z 1) := by
    rw [square]
    simp
  simp only [surfaceConnectionQ,polarDiagonalBilinear_radial,
    polarDiagonalBilinear_angular,polarDiagonalBilinear_cross,
    surfaceGramDet,one_mul,zero_pow (by decide : 2≠0),sub_zero,
    zero_mul,Real.sqrt_sq (positive z).le,derivative]
  field_simp [(positive z).ne']

/-- The true curvature coefficient of `dr²+j²dθ²` satisfies the scalar
Jacobi equation. This is proved from the metric curvature definition via
its connection divergence identity, not postulated as a geometric law. -/
theorem polar_diagonal_curvature_density {j : ℂ → ℝ}
    (smooth : ContDiff ℝ 2 j) (positive : ∀ z, 0<j z) (z : ℂ) :
    coefficientSectional (polarDiagonalBilinear j) z 1 I*j z=
      -fderiv ℝ (fun w => fderiv ℝ j w 1) z 1 := by
  have independent : LinearIndependent ℝ ![(1:ℂ),I] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simpa using And.intro re im
  have identity := coefficientSectional_mul_sqrt_eq_fderiv_sub
    Complex.finrank_real_complex (polarDiagonalBilinear_smooth smooth)
    (polarDiagonalBilinear_symmetric j) (fun w v hv =>
      polarDiagonalBilinear_positive w (positive w) v hv) independent z
  rw [polar_diagonal_connection_P,polar_diagonal_connection_Q
    (smooth.differentiable (by norm_num)) positive] at identity
  simpa [surfaceGramDet,Real.sqrt_sq (positive z).le] using identity

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polar_diagonal_curvature_density
