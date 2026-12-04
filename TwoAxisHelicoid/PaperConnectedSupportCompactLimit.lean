import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function

/-- Pointwise exclusion outside a limit support is uniform on
every disjoint compact set. -/
theorem eventual_surface_samples_avoid_compact {E M:Type*}[TopologicalSpace E]
    (X:ℕ→M→E)(L:Set E)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ n in atTop,∀p:M,X n p∉V)
    {K:Set E}(compact:IsCompact K)(off:Disjoint K L):
    ∀ᶠ n in atTop,∀p:M,X n p∉K:=by
  apply compact.induction_on (p:=fun U=>∀ᶠ n in atTop,∀p:M,X n p∉U)
  · exact .of_forall fun _ _ h=>h
  · intro U V sub ev
    exact ev.mono fun _ avoid p h=>avoid p (sub h)
  · intro U V eu ev
    filter_upwards [eu,ev] with n hu hv
    exact fun p h=>h.elim (hu p) (hv p)
  · intro x ind
    obtain ⟨V,nb,avoid⟩:=outside x (fun hx=>Set.disjoint_left.mp off ind hx)
    exact ⟨V,mem_nhdsWithin_of_mem_nhds nb,avoid⟩

/-- Connected compactly confined bridges in the original samples
imply membership in the same connected component of the true limit
support, without a length assumption on those bridges. -/
theorem connected_component_of_confined_surface_bridges {E M:Type*}[TopologicalSpace E][T4Space E]
    (X:ℕ→M→E)(L:Set E)(cL:IsClosed L)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ n in atTop,∀p:M,X n p∉V)
    {K:Set E}(compact:IsCompact K){x y:E}(hx:x∈K∩L)(hy:y∈K∩L)
    (bridge:∀U∈𝓝 x,∀V∈𝓝 y,∃ᶠ n in atTop,∃Q:Set E,IsPreconnected Q ∧
      Q⊆K ∩ range (X n) ∧ (Q∩U).Nonempty ∧ (Q∩V).Nonempty):
    y∈connectedComponentIn (K∩L) x:=by
  classical
  let W:=K∩L
  let _ : CompactSpace W:=isCompact_iff_compactSpace.mp (compact.inter_right cL)
  rw [connectedComponentIn_eq_image hx]
  refine ⟨⟨y,hy⟩,?_,rfl⟩
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter]
  intro C
  by_contra miss
  let D:Set E:=Subtype.val '' (C.val:Set W)
  let T:Set E:=Subtype.val '' ((C.val:Set W)ᶜ)
  have cd:IsClosed D:=(C.property.1.1.isCompact.image continuous_subtype_val).isClosed
  have ct:IsClosed T:=(C.property.1.compl.1.isCompact.image continuous_subtype_val).isClosed
  have dis:Disjoint D T:=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,pc,eq⟩ ⟨q,qc,eq'⟩
    exact qc ((Subtype.ext (eq.trans eq'.symm):p=q) ▸ pc)
  obtain ⟨U,V,ou,ov,du,tv,sep⟩:=normal_separation cd ct dis
  have xU:x∈U:=du ⟨⟨x,hx⟩,C.property.2,rfl⟩
  have yV:y∈V:=tv ⟨⟨y,hy⟩,miss,rfl⟩
  have cover:W⊆U∪V:=by
    intro z hz
    by_cases h:(⟨z,hz⟩:W)∈C.val
    · exact Or.inl (du ⟨_,h,rfl⟩)
    · exact Or.inr (tv ⟨_,h,rfl⟩)
  have gap:Disjoint (K \ (U∪V)) L:=by
    apply Set.disjoint_left.mpr
    intro z hz inL
    exact hz.2 (cover ⟨hz.1,inL⟩)
  have avoid:=eventual_surface_samples_avoid_compact X L outside (compact.diff (ou.union ov)) gap
  obtain ⟨n,⟨Q,cQ,sub,left,right⟩,skip⟩:=((bridge U (ou.mem_nhds xU) V (ov.mem_nhds yV)).and_eventually avoid).exists
  have whole:Q⊆U∪V:=by
    intro z iz
    obtain ⟨zk,⟨p,eq⟩⟩:=sub iz
    by_contra h
    exact skip p (eq ▸ ⟨zk,h⟩)
  obtain ⟨z,zq,zv⟩:=right
  exact Set.disjoint_left.mp sep (cQ.subset_left_of_subset_union ou ov sep whole left zq) zv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_component_of_confined_surface_bridges
