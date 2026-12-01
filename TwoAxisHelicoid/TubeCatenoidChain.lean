import TwoAxisHelicoid.CatenoidSublevelInnerReach
import TwoAxisHelicoid.CompactCatenoidSublevelComponent
import Mathlib.Analysis.Normed.Module.Connected

/-!
The catenoid chain: Colding–Minicozzi I, Corollary A.10.

Iterating Corollary A.9 along a chain of centres `c 0, …, c n` with
consecutive distances at most `B - r`, a point of a plane-parametrized minimal
patch within `r` of `c 0` is joined, inside the union of the `4B`-balls about
the centres, to a point within `r` of `c n`. At each step:
* the current point lies in the catenoid sublevel `B` of the next centre
  (`catenoidLeafScale_le_physical_norm`);
* the component of that sublevel has compact closure because the frontier of
  the patch is far (`compact_catenoid_sublevel_component`);
* by Corollary A.9 it reaches the inner ball of the next centre
  (`minimal_plane_catenoid_component_reaches_inner`);
* it is an open connected subset of the plane, hence path-connected, and it
  lies in the `4B`-ball of its centre (`thin_slab_catenoid_sublevel_spatial_bound`).

The "h-almost monotone" refinement of CM is not included.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology

/-- **Catenoid chain** (CM I, Corollary A.10). -/
theorem catenoid_segment_chain_curve {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {χ : Schoenflies.Plane → M}
    (parameter : IsOpenEmbedding χ) (image : range χ=interior K) {c : ℕ → Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : r<B) (n : ℕ)
    (thin : ∀ i≤n,∀ q,|(Y (χ q)-c i) 2|≤r/100)
    (edge : ∀ i≤n,∀ q∈frontier K,4*B<‖coordinateToEuclidean (Y q-c i)‖)
    (step : ∀ i<n,‖coordinateToEuclidean (c (i+1)-c i)‖≤B-r)
    {a : Schoenflies.Plane} (start : ‖coordinateToEuclidean (Y (χ a)-c 0)‖<r) :
    ∃ b : Schoenflies.Plane,‖coordinateToEuclidean (Y (χ b)-c n)‖<r ∧
      JoinedIn {q | ∃ i≤n,‖coordinateToEuclidean (Y (χ q)-c i)‖<4*B} a b := by
  induction n with
  | zero =>
    refine ⟨a,start,JoinedIn.refl ⟨0,le_rfl,start.trans (by linarith)⟩⟩
  | succ n ih =>
    obtain ⟨b,hb,joined⟩ := ih (fun i hi => thin i (hi.trans (Nat.le_succ n)))
      (fun i hi => edge i (hi.trans (Nat.le_succ n))) (fun i hi => step i (hi.trans (Nat.lt_succ_self n)))
    -- the current point lies in the next catenoid sublevel
    have dist : ‖coordinateToEuclidean (Y (χ b)-c (n+1))‖<B := by
      have tri : ‖coordinateToEuclidean (Y (χ b)-c (n+1))‖≤
          ‖coordinateToEuclidean (Y (χ b)-c n)‖+‖coordinateToEuclidean (c (n+1)-c n)‖ := by
        rw [show Y (χ b)-c (n+1)=(Y (χ b)-c n)-(c (n+1)-c n) by abel,map_sub]
        exact norm_sub_le _ _
      have st := step n (Nat.lt_succ_self n)
      linarith
    have inside : catenoidLeafScale (Y (χ b)-c (n+1))<B :=
      (catenoidLeafScale_le_physical_norm _).trans_lt dist
    have thinN := thin (n+1) le_rfl
    have compact := compact_catenoid_sublevel_component continuousY compactK parameter image
      positive gap thinN (edge (n+1) le_rfl) b
    obtain ⟨b',hb'C,hb'⟩ := minimal_plane_catenoid_component_reaches_inner continuousY regular minimal
      parameter positive gap thinN inside compact
    -- the component is open, connected and path-connected
    let C := connectedComponentIn
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c (n+1))<B} b
    have sets : {q : Schoenflies.Plane | truncatedCatenoidLevel r (Y (χ q)-c (n+1))<B}=
        {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c (n+1))<B} := by
      ext q
      exact truncated_catenoid_sublevel gap _
    have continuousL : Continuous (fun q : Schoenflies.Plane =>
        truncatedCatenoidLevel r (Y (χ q)-c (n+1))) :=
      continuous_truncated_catenoid_on_slab
        ((continuousY.comp parameter.continuous).sub continuous_const) positive thinN
    have openC : IsOpen C := by
      have h : IsOpen (connectedComponentIn
          {q : Schoenflies.Plane | truncatedCatenoidLevel r (Y (χ q)-c (n+1))<B} b) :=
        (isOpen_lt continuousL continuous_const).connectedComponentIn
      rwa [sets] at h
    have connectedC : IsConnected C := isConnected_connectedComponentIn_iff.mpr inside
    have pathC : IsPathConnected C := (openC.isConnected_iff_isPathConnected).mp connectedC
    have joinedC : JoinedIn C b b' := pathC.joinedIn b (mem_connectedComponentIn inside) b' hb'C
    have spatial : C⊆{q | ∃ i≤n+1,‖coordinateToEuclidean (Y (χ q)-c i)‖<4*B} := by
      intro q hq
      have level : catenoidLeafScale (Y (χ q)-c (n+1))≤B :=
        (connectedComponentIn_subset _ _ hq).le
      exact ⟨n+1,le_rfl,thin_slab_catenoid_sublevel_spatial_bound positive gap (thinN q) level⟩
    have mono : {q | ∃ i≤n,‖coordinateToEuclidean (Y (χ q)-c i)‖<4*B}⊆
        {q | ∃ i≤n+1,‖coordinateToEuclidean (Y (χ q)-c i)‖<4*B} :=
      fun q ⟨i,hi,h⟩ => ⟨i,hi.trans (Nat.le_succ n),h⟩
    exact ⟨b',hb',(joined.mono mono).trans (joinedC.mono spatial)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_segment_chain_curve
