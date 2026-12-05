import TwoAxisHelicoid.ProperLineComplementSimplyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- A plane chart cannot cut off a hole from a connected closed obstacle
that reaches outside the chart. In an end chart the obstacle will be the
compactified physical axis itself, including the ideal point. -/
theorem components_of_a_plane_chart_cut_by_a_connected_obstacle_reaching_its_exterior_are_simply_connected
    {P:Type*}[TopologicalSpace P][T2Space P](e:ℂ→P)(emb:IsOpenEmbedding e)
    {C:Set P}(closed:IsClosed C)(conn:IsPreconnected C)(outside:∃q∈C,q∉range e)
    {b:ℂ}(base:e b∉C):IsSimplyConnected (connectedComponentIn (e ⁻¹' Cᶜ) b):=by
  let U:=e ⁻¹' Cᶜ
  let D:=connectedComponentIn U b
  have op:IsOpen U:=closed.isOpen_compl.preimage emb.continuous
  have connected:IsConnected D:=⟨⟨b,mem_connectedComponentIn base⟩,isPreconnected_connectedComponentIn⟩
  apply isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
  refine ⟨op.connectedComponentIn.isConnected_iff_isPathConnected.mp connected,?_⟩
  intro x γ inside
  obtain ⟨F,fo,fc,compact,contains,boundary,simplyF⟩:=compact_connected_filled_plane_neighborhood
    (isCompact_range γ.continuous) (isConnected_range γ.continuous) op.connectedComponentIn (by rintro _ ⟨t,rfl⟩;exact inside t)
  let H:=e '' F
  have ho:IsOpen H:=emb.isOpenMap F fo
  have co:closure H⊆e '' closure F:=closure_minimal (image_mono subset_closure) (compact.image emb.continuous).isClosed
  have sep:Disjoint C (frontier H):=by
    apply disjoint_left.mpr
    intro y yc yf
    obtain ⟨z,zc,rfl⟩:=co (frontier_subset_closure yf)
    have zf:z∈frontier F:=by
      rw [frontier,fo.interior_eq]
      exact ⟨zc,fun zF=>yf.2 (by rw [ho.interior_eq];exact mem_image_of_mem e zF)⟩
    exact (connectedComponentIn_subset U b (boundary zf)) yc
  have dis:Disjoint H (closure H)ᶜ:=disjoint_left.mpr (fun _ h k=>k (subset_closure h))
  have cov:C⊆H∪(closure H)ᶜ:=by
    intro y yc
    by_cases h:y∈H
    · exact Or.inl h
    · exact Or.inr (fun yc'=>disjoint_left.mp sep yc ⟨yc',by rwa [ho.interior_eq]⟩)
  have free:F⊆U:=by
    intro z zf present
    rcases conn.subset_or_subset ho isClosed_closure.isOpen_compl dis cov with all|all
    · obtain ⟨w,wc,wo⟩:=outside
      exact wo (image_subset_range e F (all wc))
    · exact all present (subset_closure (mem_image_of_mem e zf))
  have root:x∈F:=contains (by exact ⟨0,γ.source⟩)
  have Dx:connectedComponentIn U x=D:= (connectedComponentIn_eq (show x∈D by have h:=inside 0;rw [γ.source] at h;exact h)).symm
  have fd:F⊆D:=Dx ▸ fc.isPreconnected.subset_connectedComponentIn root free
  obtain ⟨h,hh⟩:=(isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp simplyF).2 x γ (fun t=>contains (mem_range_self t))
  exact ⟨h,fun t=>fd (hh t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.components_of_a_plane_chart_cut_by_a_connected_obstacle_reaching_its_exterior_are_simply_connected
