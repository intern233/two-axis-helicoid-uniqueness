import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- On a compact window, genuine local exclusion outside the closed limit
gives uniform eventual exclusion on a compact set missing that limit. -/
theorem eventual_compact_avoidance_of_local_exclusion
    {I X P:Type*} [TopologicalSpace X] {l:Filter I} {L K:Set X} (ck:IsCompact K)
    (miss:Disjoint K L) (F:I→P→X)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ i in l,∀ p,F i p∉V):
    ∀ᶠ i in l,∀ p,F i p∉K := by
  choose V near avoid using (fun z:K=>outside z (fun h=>Set.disjoint_left.mp miss z.2 h))
  obtain ⟨t,sub⟩:=ck.elim_nhds_subcover' (fun z hz=>V ⟨z,hz⟩) (fun z hz=>near ⟨z,hz⟩)
  filter_upwards [(eventually_all_finset t).mpr (fun z _=>avoid z)] with i discard
  intro p hp
  obtain ⟨z,hz⟩:=mem_iUnion.mp (sub hp)
  obtain ⟨mem,pin⟩:=mem_iUnion.mp hz
  exact discard z mem p pin

/-- A connected piece of an approximating surface, confined to a compact
window and meeting an isolated part of the limit, stays in any prescribed
neighborhood of that part. This includes whole disks filling loops. -/
theorem captured_connected_pieces_in_compact_window
    {I X P:Type*} [TopologicalSpace X] [NormalSpace X] {l:Filter I}
    {K C D L O:Set X} (ck:IsCompact K) (cc:IsClosed C) (cd:IsClosed D)
    (split:K∩L⊆C∪D) (dis:Disjoint C D) (op:IsOpen O) (inside:C⊆O)
    (F:I→P→X) (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ i in l,∀ p,F i p∉V):
    ∃ U:Set X,IsOpen U ∧ C⊆U ∧ U⊆O ∧ ∀ᶠ i in l,∀ A:Set X,IsPreconnected A →
      A⊆K → A⊆range (F i) → (A∩U).Nonempty → A⊆O := by
  obtain ⟨U,uOpen,includes,buffer⟩:=normal_exists_closure_subset cc (op.inter cd.isOpen_compl)
    (fun v h=>⟨inside h,fun hd=>Set.disjoint_left.mp dis h hd⟩)
  have small:U⊆O:=subset_closure.trans (buffer.trans inter_subset_left)
  let B:=K\(U∪(closure U)ᶜ)
  have Bc:IsCompact B:=ck.inter_right (uOpen.union isClosed_closure.isOpen_compl).isClosed_compl
  have away:Disjoint B L:=Set.disjoint_left.mpr (fun w wb wl=>by
    rcases split ⟨wb.1,wl⟩ with h|h
    · exact wb.2 (Or.inl (includes h))
    · exact wb.2 (Or.inr (fun hc=>(buffer hc).2 h)))
  refine ⟨U,uOpen,includes,small,?_⟩
  filter_upwards [eventual_compact_avoidance_of_local_exclusion Bc away F outside] with i exclude
  intro A conn ak ar touched
  apply Subset.trans _ small
  apply conn.subset_left_of_subset_union uOpen isClosed_closure.isOpen_compl (Set.disjoint_left.mpr (fun z hz h=>h (subset_closure hz))) _ touched
  intro z hz
  by_contra missing
  obtain ⟨p,hp⟩:=ar hz
  exact exclude p (hp ▸ (show z∈B from ⟨ak hz,missing⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.captured_connected_pieces_in_compact_window
