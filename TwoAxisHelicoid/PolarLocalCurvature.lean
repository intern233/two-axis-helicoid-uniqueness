import TwoAxisHelicoid.PolarDiagonalCurvature
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.PositiveSmoothGerm

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Filter
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry.Analysis

/-- The polar Jacobi equation is valid wherever the signed density is
positive; no global positivity assumption is needed. -/
theorem polar_local_curvature_density
    {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j) {z : ℂ} (positive : 0<j z) :
    coefficientSectional (polarDiagonalBilinear j) z 1 I*j z=
      -fderiv ℝ (fun w => fderiv ℝ j w 1) z 1 := by
  obtain ⟨k,smoothK,positiveK,same⟩ := positive_smooth_germ smooth positive
  have metricSame : polarDiagonalBilinear k=ᶠ[𝓝 z] polarDiagonalBilinear j := by
    filter_upwards [same] with y hy
    simp only [polarDiagonalBilinear,hy]
  have derivativeSame : (fun w => fderiv ℝ k w 1)=ᶠ[𝓝 z]
      (fun w => fderiv ℝ j w 1) := by
    filter_upwards [same.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  have identity := polar_diagonal_curvature_density (smoothK.of_le (by simp)) positiveK z
  rw [coefficientSectional_germ metricSame,same.eq_of_nhds,
    derivativeSame.fderiv_eq] at identity
  exact identity

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polar_local_curvature_density
