import TwoAxisHelicoid.MinimalBallSlabReach
import TwoAxisHelicoid.ConnectedPatchConfinement

namespace TwoAxisHelicoid
open Complex Matrix Set Metric Filter Topology
open scoped Topology RealInnerProductSpace

private theorem compactPatch_cartesian_inner (A B : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean A,coordinateToEuclidean B⟫=A ⬝ᵥ B := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]

/-- A compact actual minimal patch in a thin slab has the same
inner-ball reach property when the outer ball avoids the patch
boundary. The resulting point stays in the original component. -/
theorem compact_patch_slab_component_reaches_inner {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V c : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (edge : ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) c)
    (slab : ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100)
    {p : M} (pK : p∈K) (near : dist (coordinateToEuclidean (Y p)) c≤3*r/4) :
    ∃ q∈connectedComponentIn {q | dist (coordinateToEuclidean (Y q)) c<r} p,
      q∈interior K ∧ dist (coordinateToEuclidean (Y q)) c<r/4 := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let X := coordinateToEuclidean ∘ Y
  let U := {q | dist (X q) c<r}
  let C := connectedComponentIn U p
  let L := closure C
  have continuousX : Continuous X := coordinateToEuclidean.continuous.comp continuousY
  have continuous : Continuous (fun q => dist (X q) c) := continuousX.dist continuous_const
  have openU : IsOpen U := isOpen_lt continuous continuous_const
  have openC : IsOpen C := openU.connectedComponentIn
  have pin : p∈U := near.trans_lt (by linarith)
  have pC : p∈C := mem_connectedComponentIn pin
  have confined : C⊆interior K := connected_patch_confinement
    (isConnected_connectedComponentIn_iff.mpr pin).isPreconnected compactK.isClosed
    ⟨p,pC,pK⟩ (fun q hq boundary =>
      (connectedComponentIn_subset U p hq).not_ge (edge q boundary))
  have inK : L⊆K := closure_minimal (confined.trans interior_subset) compactK.isClosed
  have compact : IsCompact L := compactK.of_isClosed_subset isClosed_closure inK
  have small : L⊆X ⁻¹' closedBall c r := closure_minimal
    ((connectedComponentIn_subset U p).trans (fun q hq => (show dist (X q) c<r from hq).le))
    (isClosed_closedBall.preimage continuousX)
  let v := surfaceCartesianEquiv V
  let a := surfaceCartesianEquiv c
  have height (q : M) : v ⬝ᵥ (Y q-a)=⟪V,X q-c⟫ := by
    rw [←compactPatch_cartesian_inner,map_sub,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian]
    rfl
  have square (q : M) : (Y q-a) ⬝ᵥ (Y q-a)=dist (X q) c^2 := by
    rw [←compactPatch_cartesian_inner,real_inner_self_eq_norm_sq,map_sub,surfaceEuclidean_toCartesian]
    rfl
  have vv : v ⬝ᵥ v=1 := by
    rw [←compactPatch_cartesian_inner,surfaceEuclidean_toCartesian,real_inner_self_eq_norm_sq,unit]
    norm_num
  have thin (q : M) (hq : q∈L) : (v ⬝ᵥ (Y q-a))^2≤r^2/10000 := by
    rw [height]
    have h := slab q (inK hq)
    change |⟪V,X q-c⟫|≤r/100 at h
    nlinarith [sq_abs ⟪V,X q-c⟫,abs_nonneg ⟪V,X q-c⟫]
  have boundary (q : M) (hq : q∈L) (outside : q∉interior L) :
      r^2≤(Y q-a) ⬝ᵥ (Y q-a) := by
    have notC : q∉C := fun inside => outside ((interior_mono subset_closure)
      (openC.interior_eq.symm ▸ inside))
    have frontierC : q∈frontier C := ⟨hq,by simpa only [openC.interior_eq] using notC⟩
    have level := component_frontier_lies_on_level continuous frontierC
    rw [square,level]
  have seed : (Y p-a) ⬝ᵥ (Y p-a)≤9*r^2/16 := by
    rw [square]
    change dist (X p) c≤3*r/4 at near
    nlinarith [dist_nonneg (x:=X p) (y:=c)]
  obtain ⟨q,hq,inner⟩ := compact_minimal_slab_reaches_inner_ball regular minimal compact
    continuousY.continuousOn positive vv thin boundary (subset_closure pC) seed
  have close : dist (X q) c<r/4 := by
    rw [square] at inner
    nlinarith [dist_nonneg (x:=X q) (y:=c)]
  have qC : q∈C := by
    by_contra notC
    have frontierC : q∈frontier C := ⟨interior_subset hq,by simpa only [openC.interior_eq] using notC⟩
    have level := component_frontier_lies_on_level continuous frontierC
    rw [level] at close
    linarith
  exact ⟨q,qC,confined qC,close⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_slab_component_reaches_inner
