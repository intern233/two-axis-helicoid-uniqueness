import TwoAxisHelicoid.EuclideanMorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.BoundaryRegularity
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.LocalAreaMinimality

set_option autoImplicit false
namespace TwoAxisHelicoid
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open Set Metric
open scoped Manifold NNReal ENNReal

/-- The ordinary Euclidean Plateau disk has an actual smooth extension
across its parameter boundary. This supplies the boundary regularity,
rather than adding it to the requested disk as an input. -/
theorem euclidean_morrey_smooth_disk_exists
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ (u : C(closedDisk,EuclideanSpace ℝ (Fin 3))) (U : ℂ → EuclideanSpace ℝ (Fin 3)),
      IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u ∧
      SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U := by
  obtain ⟨u,hu⟩ := euclidean_morrey_disk_exists γ smoothEmbedded
  obtain ⟨U,hU⟩ := hu.exists_smooth_extension euclideanMetric (by simp) smoothEmbedded
  exact ⟨u,U,hu,hU⟩

/-- Every Euclidean Morrey disk for a smooth embedded boundary loop
minimizes actual area on an interior parameter ball. The global Lipschitz
bound needed by the replacement argument follows from boundary regularity. -/
theorem euclidean_morrey_local_area_minimal
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {v : ℂ → EuclideanSpace ℝ (Fin 3)} {L : ℝ≥0} {b : ℂ} {r : ℝ}
    (inside : ‖b‖+r<1)
    (lipschitz : ∀ z∈closedBall b r, ∀ w∈closedBall b r,
      riemannianEDistOf euclideanMetric (v z) (v w)≤(L:ℝ≥0∞)*edist z w)
    (boundary : ∀ z∈sphere b r, v z=diskExtension u z) :
    riemannianArea euclideanMetric (diskExtension u) (closedBall b r)≤
      riemannianArea euclideanMetric v (closedBall b r) := by
  obtain ⟨U,hU⟩ := hu.exists_smooth_extension euclideanMetric (by simp) smoothEmbedded
  obtain ⟨K,hK⟩ := hU.lipschitz euclideanMetric
  exact hu.area_closedBall_le_of_eqOn_sphere hK inside lipschitz boundary

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_smooth_disk_exists
#print axioms TwoAxisHelicoid.euclidean_morrey_local_area_minimal
