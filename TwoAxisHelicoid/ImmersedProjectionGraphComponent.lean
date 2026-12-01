import TwoAxisHelicoid.CompactProjectionSectionComponent

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped RealInnerProductSpace

/-- A constructed projection graph over a disk contains the whole
original-surface component of a smaller spatial ball about its center.
The spatial map need not be injective; the source surface is Hausdorff. -/
theorem immersed_projection_graph_component {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ}
    {V : SurfaceEuclideanSpace} {f : normalReferencePlane V → M} {p : M}
    {r ρ : ℝ} (positive : 0<ρ) (room : 2*ρ<r) (center : f 0=p)
    (continuous : ContinuousOn f (ball 0 r))
    (openImage : ∀ U : Set (normalReferencePlane V), IsOpen U → U⊆ball 0 r → IsOpen (f '' U))
    (right : ∀ u∈ball 0 r, (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f u))-coordinateToEuclidean (Y p))=u) :
    connectedComponentIn {q | dist (coordinateToEuclidean (Y q))
      (coordinateToEuclidean (Y p))<ρ} p ⊆ f '' ball 0 (r/2) := by
  have rp : 0<r := by linarith
  have closedInside : closedBall (0:normalReferencePlane V) (r/2)⊆ball 0 r :=
    closedBall_subset_ball (by linarith)
  apply compact_projection_section_component positive (by linarith) center
    (continuous.mono closedInside) (openImage (ball 0 (r/2)) isOpen_ball
      (ball_subset_ball (by linarith)))
  intro u hu
  have bound := (normalReferencePlane V).norm_orthogonalProjectionOnto_apply_le
    (coordinateToEuclidean (Y (f u))-coordinateToEuclidean (Y p))
  rw [right u (closedInside hu)] at bound
  exact bound.trans_eq (dist_eq_norm _ _).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.immersed_projection_graph_component
