import TwoAxisHelicoid.RegularMinimalDistanceMaximum
import TwoAxisHelicoid.RegularBallComponentBoundary

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- An actual component cut out of a regular minimal surface by an
open ball is the interior of its closure. A spurious interior point
on the cutting sphere would be a forbidden local distance maximum. -/
theorem minimal_ball_component_interior_closure {M : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (c : SurfaceEuclideanSpace) (r : ℝ) (p : M) :
    let V := connectedComponentIn {q | dist (coordinateToEuclidean (Y q)) c<r} p
    interior (closure V)=V := by
  intro V
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let d := fun q => dist (coordinateToEuclidean (Y q)) c
  have continuousD : Continuous d :=
    (coordinateToEuclidean.continuous.comp continuousY).dist continuous_const
  have openV : IsOpen V := (isOpen_lt continuousD continuous_const).connectedComponentIn
  have bounded : closure V⊆{q | d q≤r} := closure_minimal
    (fun q hq => (show d q<r from connectedComponentIn_subset _ p hq).le)
    (isClosed_le continuousD continuous_const)
  apply Subset.antisymm
  · intro q hq
    by_contra missing
    have boundary : q∈frontier V :=
      ⟨interior_subset hq,by simpa only [openV.interior_eq] using missing⟩
    have value : d q=r := component_frontier_lies_on_level continuousD boundary
    apply minimal_manifold_no_local_distance_max regular minimal q c
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with w hw
    exact (bounded hw).trans_eq value.symm
  · intro q hq
    exact interior_mono subset_closure (openV.interior_eq.symm ▸ hq)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_ball_component_interior_closure
