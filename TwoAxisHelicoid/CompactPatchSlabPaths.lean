import TwoAxisHelicoid.CompactPatchSlabReach

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology RealInnerProductSpace

theorem compact_patch_slab_path_to_inner {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V c : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (edge : ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) c)
    (slab : ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100)
    {p : M} (pK : p∈K) (near : dist (coordinateToEuclidean (Y p)) c≤3*r/4) :
    ∃ q∈K, dist (coordinateToEuclidean (Y q)) c<r/4 ∧
      JoinedIn {q | q∈K ∧ dist (coordinateToEuclidean (Y q)) c<r} p q := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  let U := {q | dist (coordinateToEuclidean (Y q)) c<r}
  let C := connectedComponentIn U p
  have pin : p∈U := near.trans_lt (by linarith)
  have openU : IsOpen U := isOpen_lt
    ((coordinateToEuclidean.continuous.comp continuousY).dist continuous_const) continuous_const
  have connected : IsConnected C := isConnected_connectedComponentIn_iff.mpr pin
  have confined : C⊆interior K := connected_patch_confinement connected.isPreconnected
    compactK.isClosed ⟨p,mem_connectedComponentIn pin,pK⟩
    (fun q hq boundary => (connectedComponentIn_subset U p hq).not_ge (edge q boundary))
  have pathConnected := openU.connectedComponentIn.isConnected_iff_isPathConnected.mp connected
  obtain ⟨q,qin,qK,close⟩ := compact_patch_slab_component_reaches_inner continuousY regular minimal
    compactK positive unit edge slab pK near
  exact ⟨q,interior_subset qK,close,
    (pathConnected.joinedIn p (mem_connectedComponentIn pin) q qin).mono
      (fun s hs => ⟨interior_subset (confined hs),connectedComponentIn_subset U p hs⟩)⟩

/-- A chain of balls avoiding the boundary of a compact minimal
patch can be followed entirely inside that same patch. -/
theorem compact_patch_slab_path_along_chain {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (c : ℕ → SurfaceEuclideanSpace) {N : ℕ}
    (step : ∀ i<N, dist (c i) (c (i+1))≤r/2)
    (edge : ∀ i≤N, ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) (c i))
    (slab : ∀ i≤N, ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c i⟫|≤r/100)
    {p : M} (pK : p∈K) (near : dist (coordinateToEuclidean (Y p)) (c 0)<r/4) :
    ∃ q∈K, dist (coordinateToEuclidean (Y q)) (c N)<r/4 ∧
      JoinedIn {q | q∈K ∧ ∃ i≤N, dist (coordinateToEuclidean (Y q)) (c i)<r} p q := by
  let U := {q | q∈K ∧ ∃ i≤N, dist (coordinateToEuclidean (Y q)) (c i)<r}
  have initial : p∈U := ⟨pK,0,Nat.zero_le _,near.trans (by linarith)⟩
  have construction (n : ℕ) : n≤N → ∃ q∈K,
      dist (coordinateToEuclidean (Y q)) (c n)<r/4 ∧ JoinedIn U p q := by
    induction n with
    | zero => exact fun _ => ⟨p,pK,near,JoinedIn.refl initial⟩
    | succ n ih =>
      intro leq
      obtain ⟨q,qK,close,path⟩ := ih (Nat.le_trans (Nat.le_succ n) leq)
      have nearNext : dist (coordinateToEuclidean (Y q)) (c (n+1))≤3*r/4 := by
        have triangle := dist_triangle (coordinateToEuclidean (Y q)) (c n) (c (n+1))
        have bound := step n (Nat.lt_of_succ_le leq)
        linarith
      obtain ⟨s,sK,small,joined⟩ := compact_patch_slab_path_to_inner continuousY regular minimal
        compactK positive unit (edge (n+1) leq) (slab (n+1) leq) qK nearNext
      exact ⟨s,sK,small,path.trans (joined.mono (fun x hx => ⟨hx.1,n+1,leq,hx.2⟩))⟩
  exact construction N le_rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_slab_path_along_chain
