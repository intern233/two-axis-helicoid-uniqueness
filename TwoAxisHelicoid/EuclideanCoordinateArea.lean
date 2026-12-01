import TwoAxisHelicoid.NullEuclideanMetric
import TwoAxisHelicoid.WeierstrassNormalVariation
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.Manifold
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Matrix Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold

/-- The coordinate dot product is the actual Euclidean inner product. -/
theorem coordinate_euclidean_inner (v w : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean v) (coordinateToEuclidean w)=v ⬝ᵥ w := by
  simp only [coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,
    star_trivial]
  exact dotProduct_comm _ _

/-- The parameter area used for the explicit immersions equals the
Riemannian area density used by the Plateau minimizer. Both sides are
computed from the actual derivatives, not identified by a new axiom. -/
theorem euclidean_coordinate_area_density {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (differentiable : DifferentiableAt ℝ X z) :
    riemannianAreaDensity euclideanMetric (coordinateToEuclidean ∘ X) z=
      coordinateAreaDensity X z := by
  have derivative : fderiv ℝ (coordinateToEuclidean ∘ X) z=
      coordinateToEuclidean.comp (fderiv ℝ X z) :=
    (coordinateToEuclidean.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
  have first : deriv (fun t : ℝ => X (z+(t:ℂ))) 0=fderiv ℝ X z 1 := by
    simpa only [mul_one] using
      (complex_line_composition_hasDerivAt differentiable.hasFDerivAt (1:ℂ)).deriv
  have second : deriv (fun t : ℝ => X (z+I*(t:ℂ))) 0=fderiv ℝ X z I := by
    simpa only [mul_comm I] using
      (complex_line_composition_hasDerivAt differentiable.hasFDerivAt I).deriv
  simp only [riemannianAreaDensity,tangentTwoJacobian,mfderiv_eq_fderiv,
    derivative,euclideanMetric_inner,coordinateAreaDensity,first,second]
  change Real.sqrt ((inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
    (coordinateToEuclidean (fderiv ℝ X z 1)))*
    (inner ℝ (coordinateToEuclidean (fderiv ℝ X z I))
    (coordinateToEuclidean (fderiv ℝ X z I)))-
    (inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
    (coordinateToEuclidean (fderiv ℝ X z I)))^2)=_
  simp only [coordinate_euclidean_inner]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_coordinate_area_density
