import TwoAxisHelicoid.TubeDistanceRegular
import TwoAxisHelicoid.GeometricHelicoidHypotheses
import TwoAxisHelicoid.MinimalManifoldComplexStructure

/-!
The distance-function barrier facts for the surfaces of the original
problem: an `OriginalSmoothHelicoid` supplies the closed embedding, the
regular charts and the zero mean curvature used by
`tube_distance_regular_compact` and `tube_signed_normal_coordinate`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- Barrier properties of the distance to an original smooth helicoid, at
small positive distance over a compact set. -/
theorem original_surface_distance_barrier (s : OriginalSmoothHelicoid)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (compact : IsCompact C) :
    ∃ r>0,∀ x∈C,0 < infDist x s.image → infDist x s.image<r →
      TubeDistanceRegularAt s.image x :=
  tube_distance_regular_compact s.closedEmbedding
    (smooth_surface_regular_manifold_chart s.smooth s.immersion) s.minimal compact

/-- A smooth local signed distance near every point of an original smooth
helicoid. -/
theorem original_surface_signed_coordinate (s : OriginalSmoothHelicoid) (m₀ : s.carrier) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (t : EuclideanSpace ℝ (Fin 3) → ℝ),IsOpen W ∧
      coordinateToEuclidean (s.position m₀)∈W ∧ ContDiffOn ℝ ∞ t W ∧
      (∀ y∈W,t y=0 ↔ y∈s.image) ∧ (∀ y∈W,|t y|=infDist y s.image) ∧
      ∀ y∈W,‖fderiv ℝ t y‖=1 :=
  tube_signed_normal_coordinate s.closedEmbedding
    (smooth_surface_regular_manifold_chart s.smooth s.immersion) m₀

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_surface_distance_barrier
#print axioms TwoAxisHelicoid.original_surface_signed_coordinate
