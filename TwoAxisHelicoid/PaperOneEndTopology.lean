import TwoAxisHelicoid.ExteriorHeightEscape
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.LocallyConnected

/-!
# One end in Proposition 4.4 of the final paper

The topology here has no genus restriction.  We use the usual compact-exhaustion
description of exactly one end: an exhaustion by compact cores whose complements
are nonempty and connected.  The exhaustion condition includes containment in
the interior of the next core.  In a locally connected Hausdorff space admitting
a compact exhaustion, the last theorem proves equivalence with the cofinal
connected-tail formulation consumed by the geometric end theorem.

Nonemptiness is essential: a compact space must not count as one-ended.
No elliptic data, straight line, asymptotic hypothesis, or torus model occurs in
these definitions.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology

/-- A compact exhaustion with nonempty connected complements. -/
def HasExactlyOneEnd (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ K : CompactExhaustion M, ∀ n : ℕ, IsConnected (K n)ᶜ

/-- The cofinal nonempty connected-tail formulation of one-endedness. -/
def HasNonemptyConnectedCompactTails (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ K : Set M, IsCompact K →
    ∃ U : Set M, IsConnected U ∧ IsCompact Uᶜ ∧ Disjoint U K

theorem HasExactlyOneEnd.connected_compact_tails {M : Type*} [TopologicalSpace M]
    (one : HasExactlyOneEnd M) : HasNonemptyConnectedCompactTails M := by
  obtain ⟨E, hE⟩ := one
  intro K hK
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hK
  refine ⟨(E n)ᶜ, hE n, ?_, ?_⟩
  · simpa only [compl_compl] using E.isCompact n
  · exact disjoint_left.mpr fun x hx hk => hx (hn hk)

theorem HasExactlyOneEnd.preconnected_compact_tails {M : Type*} [TopologicalSpace M]
    (one : HasExactlyOneEnd M) : HasConnectedCompactTails M := by
  intro K hK
  obtain ⟨U, hU, hUc, hd⟩ := one.connected_compact_tails K hK
  exact ⟨U, hU.2, hUc, hd⟩

/-- The connected tail can be chosen open, without changing the cofinal
compact-complement condition. -/
theorem HasNonemptyConnectedCompactTails.open_tail {M : Type*} [TopologicalSpace M]
    [T2Space M] [LocallyConnectedSpace M]
    (tails : HasNonemptyConnectedCompactTails M) (K : Set M) (hK : IsCompact K) :
    ∃ U : Set M, IsOpen U ∧ IsConnected U ∧ IsCompact Uᶜ ∧ Disjoint U K := by
  obtain ⟨V, hV, hVc, hd⟩ := tails K hK
  obtain ⟨x, hx⟩ := hV.1
  have hVK : V ⊆ Kᶜ := fun y hy hk => disjoint_left.mp hd hy hk
  let U := connectedComponentIn Kᶜ x
  have hVU : V ⊆ U := hV.2.subset_connectedComponentIn hx hVK
  have hop : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  refine ⟨U, hop, isConnected_connectedComponentIn_iff.mpr (hVK hx), ?_, ?_⟩
  · exact hVc.of_isClosed_subset hop.isClosed_compl (compl_subset_compl.mpr hVU)
  · exact disjoint_left.mpr fun y hy hk => (connectedComponentIn_subset Kᶜ x hy) hk

/-- Cofinal connected tails give a genuine compact exhaustion with connected
complements.  `base` supplies only sigma-compactness/local compactness data; it
contains no geometric or end assumption. -/
theorem HasNonemptyConnectedCompactTails.exhaustion {M : Type*} [TopologicalSpace M]
    [T2Space M] [LocallyConnectedSpace M] (base : CompactExhaustion M)
    (tails : HasNonemptyConnectedCompactTails M) : HasExactlyOneEnd M := by
  classical
  have enlarge (K : Set M) (hK : IsCompact K) :
      ∃ L : Set M, IsCompact L ∧ IsConnected Lᶜ ∧ K ⊆ interior L := by
    obtain ⟨n, hn⟩ := base.exists_superset_of_isCompact hK
    obtain ⟨U, hUo, hUc, hUcomp, hd⟩ := tails.open_tail (base (n + 1)) (base.isCompact _)
    have hb : base (n + 1) ⊆ Uᶜ :=
      fun x hx hxu => disjoint_left.mp hd hxu hx
    refine ⟨Uᶜ, hUcomp, by simpa only [compl_compl] using hUc, ?_⟩
    exact hn.trans ((base.subset_interior_succ n).trans (interior_mono hb))
  choose grow hcompact hconnected hin using enlarge
  let cores : ℕ → {K : Set M // IsCompact K} :=
    Nat.rec ⟨grow (base 0) (base.isCompact 0), hcompact _ _⟩
      (fun n K => ⟨grow (K.1 ∪ base (n + 1)) (K.2.union (base.isCompact _)), hcompact _ _⟩)
  have hconn (n : ℕ) : IsConnected (cores n).1ᶜ := by
    cases n with
    | zero => exact hconnected _ _
    | succ n => exact hconnected _ _
  have hbase (n : ℕ) : base n ⊆ (cores n).1 := by
    cases n with
    | zero => exact (hin _ _).trans interior_subset
    | succ n => exact subset_union_right.trans ((hin _ _).trans interior_subset)
  have hstep (n : ℕ) : (cores n).1 ⊆ interior (cores (n + 1)).1 :=
    subset_union_left.trans (hin _ _)
  let E : CompactExhaustion M :=
    { toFun := fun n => (cores n).1
      isCompact' := fun n => (cores n).2
      subset_interior_succ' := hstep
      iUnion_eq' := by
        apply eq_univ_of_forall
        intro x
        obtain ⟨n, hn⟩ := base.exists_mem x
        exact mem_iUnion.mpr ⟨n, hbase n hn⟩ }
  exact ⟨E, hconn⟩

theorem exactly_one_end_iff_connected_compact_tails {M : Type*} [TopologicalSpace M]
    [T2Space M] [LocallyConnectedSpace M] (base : CompactExhaustion M) :
    HasExactlyOneEnd M ↔ HasNonemptyConnectedCompactTails M :=
  ⟨HasExactlyOneEnd.connected_compact_tails, fun h => h.exhaustion base⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.exactly_one_end_iff_connected_compact_tails
