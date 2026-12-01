import TwoAxisHelicoid.EuclideanPlateauAmbient
import TwoAxisHelicoid.EuclideanPlateauCompetitor
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.Existence

set_option autoImplicit false
namespace TwoAxisHelicoid
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold

/-- Ordinary Plateau existence in actual Euclidean three-space.
Completeness, uniform ambient regularity and the finite-energy competitor
are supplied by proofs. This theorem makes no assertion that the disk is
embedded or avoids a prescribed surface. -/
theorem euclidean_morrey_disk_exists
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ u : C(closedDisk,EuclideanSpace ℝ (Fin 3)),
      IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u :=
  exists_morrey_disk _ euclideanMetric_complete.complete euclidean_three_homogeneously_regular
    γ smoothEmbedded (euclidean_smooth_loop_has_finite_competitor γ smoothEmbedded.smooth)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_disk_exists
