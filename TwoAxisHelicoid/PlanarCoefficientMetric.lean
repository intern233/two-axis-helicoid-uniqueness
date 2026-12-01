import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import TwoAxisHelicoid.PlateauOperatorInstances
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Bundle Manifold
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

/-- Smooth positive planar coefficients give an actual smooth
Riemannian metric with exactly those scalar products. -/
theorem exists_planar_metric_of_coefficients
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (smooth : ContDiff ℝ ∞ b)
    (symmetric : ∀ z v w,b z v w=b z w v)
    (positive : ∀ z v,v≠0 → 0<b z v v) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,∀ z v w,g.inner z v w=b z v w := by
  apply smoothMetric_of_localCoeff b symmetric positive
  intro z i j
  simp only [frameVec,TangentBundle.symmL_model_space]
  exact ((smooth.clm_apply contDiff_const).clm_apply contDiff_const).contMDiff.contMDiffOn

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_planar_metric_of_coefficients
