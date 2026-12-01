import TwoAxisHelicoid.IntrinsicSurfaceMetric

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The triangle inequality for the actual metric supplies all ball
inclusions needed to move the center of a stable curvature estimate. -/
theorem intrinsic_surface_ball_subset_of_radius_sum
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p q : M) {d r R : ℝ}
    (nonnegativeD : 0≤d) (nonnegativeR : 0≤r)
    (center : riemannianEDistOf g p q≤ENNReal.ofReal d) (radii : d+r≤R) :
    {x | riemannianEDistOf g q x≤ENNReal.ofReal r} ⊆
      {x | riemannianEDistOf g p x≤ENNReal.ofReal R} := by
  intro x hx
  calc
    riemannianEDistOf g p x≤riemannianEDistOf g p q+riemannianEDistOf g q x :=
      riemannianEDistOf_triangle g p q x
    _ ≤ ENNReal.ofReal d+ENNReal.ofReal r := add_le_add center hx
    _ = ENNReal.ofReal (d+r) := (ENNReal.ofReal_add nonnegativeD nonnegativeR).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal radii

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_surface_ball_subset_of_radius_sum
