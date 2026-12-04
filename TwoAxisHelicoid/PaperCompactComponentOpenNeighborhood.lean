import TwoAxisHelicoid.CircleLiftNeighborhood
import Mathlib.Topology.Compactness.LocallyCompact

namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- In a locally compact Hausdorff space a compact component can be isolated
in a compact open subset of any given open neighborhood of the component. -/
theorem compact_clopen_neighborhood_of_compact_component {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (x : X) (cc : IsCompact (connectedComponent x))
    {O : Set X} (op : IsOpen O) (sub : connectedComponent x ⊆ O) :
    ∃ V : Set X, IsCompact V ∧ IsClopen V ∧ x ∈ V ∧ V ⊆ O := by
  obtain ⟨B,bo,cb,bc⟩ := exists_isOpen_superset_and_isCompact_closure cc
  let W := closure B
  let : CompactSpace W := isCompact_iff_compactSpace.mp bc
  let z : W := ⟨x,subset_closure (cb mem_connectedComponent)⟩
  have ct : Continuous (Subtype.val : W → X) := continuous_subtype_val
  have maps : connectedComponent z ⊆ Subtype.val ⁻¹' (B ∩ O) := by
    intro p hp
    have h : (p:X) ∈ connectedComponent x := ct.mapsTo_connectedComponent z hp
    exact ⟨cb h,sub h⟩
  obtain ⟨T,cl,zt,inside⟩ := clopen_inside_component_neighborhood z ((bo.inter op).preimage ct) maps
  let V : Set X := Subtype.val '' T
  have vc : IsCompact V := cl.isClosed.isCompact.image ct
  obtain ⟨U,uo,eq⟩ := isOpen_induced_iff.mp cl.isOpen
  have desc : V = B ∩ U := by
    ext y
    constructor
    · rintro ⟨v,vt,rfl⟩
      exact ⟨(inside vt).1,show v ∈ Subtype.val ⁻¹' U from eq.symm ▸ vt⟩
    · intro ⟨yb,yu⟩
      let p : W := ⟨y,subset_closure yb⟩
      exact ⟨p,eq ▸ (show p ∈ Subtype.val ⁻¹' U from yu),rfl⟩
  refine ⟨V,vc,⟨vc.isClosed,desc ▸ bo.inter uo⟩,⟨z,zt,rfl⟩,?_⟩
  rintro _ ⟨v,vt,rfl⟩
  exact (inside vt).2

/-- A noncompact locally compact Hausdorff space in which every compact
component meets a fixed compact core has a noncompact component. -/
theorem exists_noncompact_component_of_compact_core {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (nc : ¬ IsCompact (univ : Set X))
    {C : Set X} (cc : IsCompact C)
    (core : ∀ p : X, IsCompact (connectedComponent p) → ∃ q ∈ connectedComponent p, q ∈ C) :
    ∃ p : X, ¬ IsCompact (connectedComponent p) := by
  classical
  by_contra! all
  choose V vc cl mem _ using fun x : X =>
    compact_clopen_neighborhood_of_compact_component x (all x) isOpen_univ (subset_univ _)
  have cover : C ⊆ ⋃ x : X, V x := fun x _ => mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨t,sub⟩ := cc.elim_finite_subcover V (fun x => (cl x).isOpen) cover
  have entire : univ = ⋃ x ∈ t, V x := by
    apply eq_comm.mp
    apply eq_univ_of_forall
    intro p
    obtain ⟨q,hq,qc⟩ := core p (all p)
    obtain ⟨i,it,qi⟩ := mem_iUnion₂.mp (sub qc)
    have pq : p ∈ connectedComponent q := connectedComponent_eq hq ▸ mem_connectedComponent
    exact mem_iUnion₂.mpr ⟨i,it,(cl i).connectedComponent_subset qi pq⟩
  apply nc
  rw [entire]
  exact t.finite_toSet.isCompact_biUnion (fun i _ => vc i)
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_noncompact_component_of_compact_core

