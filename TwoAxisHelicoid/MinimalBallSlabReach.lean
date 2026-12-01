import TwoAxisHelicoid.CompactMinimalSlabReach
import TwoAxisHelicoid.RegularBallComponentBoundary
import TwoAxisHelicoid.ImmersedTangentProjection

namespace TwoAxisHelicoid
open Complex Matrix Set Metric Filter Topology
open scoped Topology RealInnerProductSpace

private theorem cartesian_inner (A B : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean A,coordinateToEuclidean B⟫=A ⬝ᵥ B := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]

/-- Every actual component of a properly embedded minimal surface in
a thin slab reaches the inner ball if it reaches three quarters of
the outer ball. Its compact closure and sphere boundary are derived,
without curvature or graph assumptions. -/
theorem minimal_ball_slab_component_reaches_inner {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {V c : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (slab : ∀ q, dist (coordinateToEuclidean (Y q)) c≤r →
      |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100)
    {p : M} (near : dist (coordinateToEuclidean (Y p)) c≤3*r/4) :
    ∃ q∈connectedComponentIn {q | dist (coordinateToEuclidean (Y q)) c<r} p,
      dist (coordinateToEuclidean (Y q)) c<r/4 := by
  let : T2Space M := embedded.isEmbedding.t2Space
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let X := coordinateToEuclidean ∘ Y
  let U := {q | dist (X q) c<r}
  let C := connectedComponentIn U p
  let K := closure C
  have proper : IsProperMap X :=
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp embedded).isProperMap
  have continuous : Continuous (fun q => dist (X q) c) := proper.continuous.dist continuous_const
  have openU : IsOpen U := isOpen_lt continuous continuous_const
  have openC : IsOpen C := openU.connectedComponentIn
  have pin : p∈U := near.trans_lt (by linarith)
  have pC : p∈C := mem_connectedComponentIn pin
  have ck := proper.isCompact_preimage (isCompact_closedBall c r)
  have small : K⊆X ⁻¹' closedBall c r := closure_minimal
    ((connectedComponentIn_subset U p).trans (fun q hq => (show dist (X q) c<r from hq).le))
    ck.isClosed
  have compact : IsCompact K := ck.of_isClosed_subset isClosed_closure small
  let v := surfaceCartesianEquiv V
  let a := surfaceCartesianEquiv c
  have height (q : M) : v ⬝ᵥ (Y q-a)=⟪V,X q-c⟫ := by
    rw [←cartesian_inner,map_sub,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian]
    rfl
  have square (q : M) : (Y q-a) ⬝ᵥ (Y q-a)=dist (X q) c^2 := by
    rw [←cartesian_inner,real_inner_self_eq_norm_sq,map_sub,surfaceEuclidean_toCartesian]
    rfl
  have vv : v ⬝ᵥ v=1 := by
    rw [←cartesian_inner,surfaceEuclidean_toCartesian,real_inner_self_eq_norm_sq,unit]
    norm_num
  have thin (q : M) (hq : q∈K) : (v ⬝ᵥ (Y q-a))^2≤r^2/10000 := by
    rw [height]
    have h := slab q (small hq)
    change |⟪V,X q-c⟫|≤r/100 at h
    nlinarith [sq_abs ⟪V,X q-c⟫,abs_nonneg ⟪V,X q-c⟫]
  have boundary (q : M) (hq : q∈K) (outside : q∉interior K) :
      r^2≤(Y q-a) ⬝ᵥ (Y q-a) := by
    have notC : q∉C := fun inside => outside ((interior_mono subset_closure)
      (openC.interior_eq.symm ▸ inside))
    have edge : q∈frontier C := ⟨hq,by simpa only [openC.interior_eq] using notC⟩
    have level := component_frontier_lies_on_level continuous edge
    rw [square,level]
  have seed : (Y p-a) ⬝ᵥ (Y p-a)≤9*r^2/16 := by
    rw [square]
    change dist (X p) c≤3*r/4 at near
    nlinarith [dist_nonneg (x:=X p) (y:=c)]
  obtain ⟨q,hq,inner⟩ := compact_minimal_slab_reaches_inner_ball regular minimal compact
    embedded.continuous.continuousOn positive vv thin boundary (subset_closure pC) seed
  have close : dist (X q) c<r/4 := by
    rw [square] at inner
    nlinarith [dist_nonneg (x:=X q) (y:=c)]
  refine ⟨q,?_,close⟩
  change q∈C
  by_contra notC
  have edge : q∈frontier C := ⟨interior_subset hq,by simpa only [openC.interior_eq] using notC⟩
  have level := component_frontier_lies_on_level continuous edge
  rw [level] at close
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_ball_slab_component_reaches_inner
