import TwoAxisHelicoid.PaperOrderedTransportBand

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- Pulling the transverse sheet projection back to an arbitrary continuous
parameter family preserves all of its local inverse charts. -/
theorem sheet_projection_pullback_local_homeomorph {E B I:Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace I]
    {f:E→B} (loc:IsLocalHomeomorph f) {γ:I→B} (cg:Continuous γ) :
    let D:Set (I×E):={z|γ z.1=f z.2}
    IsLocalHomeomorph (fun z:D=>z.1.1) := by
  intro D
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  obtain ⟨e,ze,fe⟩:=loc z.1.2
  let V:Set D:={q|q.1.2∈e.source}
  let U:=γ ⁻¹' e.target
  have ov:IsOpen V:=e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  have ou:IsOpen U:=e.open_target.preimage cg
  have xu (w:V) : w.1.1.1∈U := by
    change γ w.1.1.1∈e.target
    rw [w.1.2,fe]
    exact e.map_source w.2
  have inc (v:U) : (v.1,e.symm (γ v.1))∈D := by
    change γ v.1=f (e.symm (γ v.1))
    rw [fe,e.right_inv v.2]
  have inside (v:U) : (⟨(v.1,e.symm (γ v.1)),inc v⟩:D)∈V:=e.map_target v.2
  have smooth : Continuous (fun v:U=>e.symm (γ v.1)) :=
    e.continuousOn_symm.comp_continuous (cg.comp continuous_subtype_val) (fun v=>v.2)
  let H:V ≃ₜ U := {
    toFun:=fun w=>⟨w.1.1.1,xu w⟩
    invFun:=fun v=>⟨⟨(v.1,e.symm (γ v.1)),inc v⟩,inside v⟩
    left_inv:=by
      intro w
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      · change e.symm (γ w.1.1.1)=w.1.1.2
        rw [w.1.2,fe,e.left_inv w.2]
    right_inv:=fun _=>rfl
    continuous_toFun:=(continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk xu
    continuous_invFun:=(((continuous_subtype_val.prodMk smooth).subtype_mk inc).subtype_mk inside) }
  exact ⟨V,ov.mem_nhds ze,ou.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sheet_projection_pullback_local_homeomorph
