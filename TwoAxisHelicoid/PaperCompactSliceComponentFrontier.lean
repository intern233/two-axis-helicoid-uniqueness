import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
noncomputable section

private theorem compact_component_has_clopen_neighborhood_avoiding {K:Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (x:K) {T:Set K} (compact:IsCompact T)
    (disjoint:∀ y∈T,y∉connectedComponent x):
    ∃ W:Set K,IsClopen W ∧ x∈W ∧ ∀ y∈T,y∉W := by
  classical
  let J:={W:Set K // IsClopen W ∧ x∈W}
  have covers:T⊆⋃ w:J,(w.val)ᶜ:=by
    intro y hy
    by_contra miss
    apply disjoint y hy
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter]
    intro w
    by_contra missing
    exact miss (mem_iUnion.mpr ⟨w,missing⟩)
  obtain ⟨t,sub⟩:=compact.elim_finite_subcover (fun w:J=>w.valᶜ) (fun w=>w.property.1.isClosed.isOpen_compl) covers
  let W:=(⋃ w∈t,w.valᶜ)ᶜ
  refine ⟨W,(isClopen_biUnion_finset (fun w _=>w.property.1.compl)).compl,?_,?_⟩
  · intro bad
    obtain ⟨w,_,hw⟩:=mem_iUnion₂.mp bad
    exact hw w.property.2
  · exact fun y hy hw=>hw (sub hy)

/-- If an actual slice reaches the frontier of every smaller compact
neighborhood of x, its OWN connected component in any fixed compact
shell meets the shell's boundary. No other component can supply these
frontier points instead. -/
theorem compact_slice_component_reaches_frontier {E:Type*} [MetricSpace E] {S V:Set E}
    (sc:IsClosed S) (vc:IsCompact V) {x:E} (xs:x∈S) (xv:x∈V)
    (cross:∀ W:Set E,IsCompact W → W⊆V → W∈𝓝 x → ∃ y∈frontier W,y∈S) :
    ∃ y∈connectedComponent (⟨x,xs,xv⟩:↥(S∩V)),(y:E)∈frontier V := by
  classical
  let K:=S∩V
  have kc:IsCompact K:=vc.inter_left sc
  let : CompactSpace K:=isCompact_iff_compactSpace.mp kc
  let p:K:=⟨x,xs,xv⟩
  let T:Set K:=Subtype.val ⁻¹' frontier V
  have tc:IsCompact T:=(isClosed_frontier.preimage continuous_subtype_val).isCompact
  by_contra! absent
  obtain ⟨W,wc,pw,avoid⟩:=compact_component_has_clopen_neighborhood_avoiding p tc (fun y hy h=>absent y h hy)
  let A:Set E:=Subtype.val '' W
  let B:Set E:=Subtype.val '' Wᶜ
  have ac:IsCompact A:=wc.isClosed.isCompact.image continuous_subtype_val
  have bc:IsClosed B:=(wc.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  let O:=interior V ∩ Bᶜ
  have op:IsOpen O:=isOpen_interior.inter bc.isOpen_compl
  have ao:A⊆O:=by
    rintro y ⟨q,qw,rfl⟩
    refine ⟨?_,?_⟩
    · by_contra out
      exact avoid q ⟨subset_closure q.property.2,out⟩ qw
    · rintro ⟨z,zw,eq⟩
      exact zw ((Subtype.ext eq: z=q) ▸ qw)
  obtain ⟨U,uo,au,clo⟩:=ac.exists_isOpen_closure_subset (op.mem_nhdsSet.mpr ao)
  have csub:closure U⊆V:=fun _ hy=>interior_subset (clo hy).1
  have xU:x∈U:=au ⟨p,pw,rfl⟩
  have near:closure U∈𝓝 x:=mem_of_superset (uo.mem_nhds xU) subset_closure
  obtain ⟨y,hy,ys⟩:=cross (closure U) (vc.of_isClosed_subset isClosed_closure csub) csub near
  have yc:y∈closure U:=isClosed_closure.frontier_subset hy
  let q:K:=⟨y,ys,csub yc⟩
  have qw:q∈W:=by
    by_contra no
    exact (clo yc).2 ⟨q,no,rfl⟩
  have yu:y∈U:=au ⟨q,qw,rfl⟩
  exact hy.2 ((interior_mono subset_closure) (uo.interior_eq.symm ▸ yu))
end
end TwoAxisHelicoid.Paper
