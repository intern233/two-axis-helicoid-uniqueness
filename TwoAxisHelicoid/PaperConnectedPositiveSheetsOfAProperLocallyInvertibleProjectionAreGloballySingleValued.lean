import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology
/-- The component above a constant boundary height is a single sheet.
A proper projection makes each fiber compact. At a branch of greatest
height, competing branches cannot arrive from infinity; any strictly
higher competitor at an interior point persists by local invertibility. -/
theorem a_connected_positive_height_region_of_an_embedded_proper_projection_is_a_single_ordered_sheet
    {V P:Type*}[TopologicalSpace V][TopologicalSpace P]
    (π:V→P)(h:V→ℝ){B:ℝ}(proper:IsProperMap π)(height:Continuous h)
    (embed:Injective (fun q:V=>(π q,h q)))
    (loc:IsLocalHomeomorphOn π {q:V|B<h q})
    (connected:IsPreconnected {q:V|B<h q}):
    InjOn π {q:V|B<h q}:=by
  let U:Set V:={q|B<h q}
  let top:Set U:={p|∀q:V,π q=π p.val→h q≤h p.val}
  let _ : PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp connected
  have openTop:IsOpen top:=by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    obtain ⟨e,ps,ag⟩:=loc p.val p.property
    have uniq:InjOn π e.source:=ag ▸ e.injOn
    let C:Set (V×V):={v|v.2∉e.source ∧ h v.1≤h v.2}
    have closedC:IsClosed C:=
      (e.open_source.isClosed_compl.preimage continuous_snd).inter (isClosed_le (height.comp continuous_fst) (height.comp continuous_snd))
    let f:V×V→V×P:=Prod.map id π
    have cf:IsClosed (f '' C):=(isProperMap_id.prodMap proper).isClosedMap C closedC
    let g:U→V×P:=fun t=>(t.val,π t.val)
    have gc:Continuous g:=continuous_subtype_val.prodMk (proper.continuous.comp continuous_subtype_val)
    have missing:g p∉f '' C:=by
      rintro ⟨⟨u,v⟩,⟨vo,le⟩,eq⟩
      have ueq:u=p.val:=congrArg Prod.fst eq
      have peq:π v=π p.val:=congrArg Prod.snd eq
      have vEq:v=p.val:=embed (Prod.ext peq (le_antisymm (hp v peq) (ueq ▸ le)))
      exact vo (vEq ▸ ps)
    have safe:∀ᶠ t:U in 𝓝 p,g t∉f '' C:=(cf.isOpen_compl.preimage gc).mem_nhds missing
    have src:∀ᶠ t:U in 𝓝 p,t.val∈e.source:=(e.open_source.preimage continuous_subtype_val).mem_nhds ps
    filter_upwards [safe,src] with t good here
    intro q same
    by_cases inside:q∈e.source
    · exact (congrArg h (uniq inside here same)).le
    by_contra! higher
    exact good ⟨(t.val,q),⟨inside,higher.le⟩,Prod.ext rfl same⟩
  have closedTop:IsClosed top:=by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr ?_
    intro p hp
    change ¬∀q:V,π q=π p.val→h q≤h p.val at hp
    push Not at hp
    obtain ⟨q,same,higher⟩:=hp
    obtain ⟨b,left,right⟩:=exists_between higher
    have qu:q∈U:=p.property.trans higher
    have nb:π '' {v:V|b<h v}∈𝓝 (π q):=by
      rw [←loc.map_nhds_eq qu]
      exact Filter.image_mem_map (isOpen_lt continuous_const height |>.mem_nhds right)
    rw [same] at nb
    have values:∀ᶠ t:U in 𝓝 p,π t.val∈π '' {v:V|b<h v}:=(proper.continuous.comp continuous_subtype_val).continuousAt nb
    have heights:∀ᶠ t:U in 𝓝 p,h t.val<b:=(isOpen_lt (height.comp continuous_subtype_val) continuous_const).mem_nhds left
    filter_upwards [values,heights] with t witnesses low
    obtain ⟨v,high,eq⟩:=witnesses
    exact fun maximal=>not_lt_of_ge (maximal v eq) (low.trans high)
  intro x hx y hy same
  have compact:=proper.isCompact_preimage (isCompact_singleton (x:=π x))
  obtain ⟨w,ww,maximal⟩:=compact.exists_isMaxOn (show (π ⁻¹' {π x}).Nonempty from ⟨x,rfl⟩) height.continuousOn
  have wu:w∈U:=by
    change B<h w
    exact (show B<h x from hx).trans_le (maximal (show x∈π ⁻¹' {π x} from rfl))
  have wt:(⟨w,wu⟩:U)∈top:=by
    intro q qeq
    exact maximal (qeq.trans (show π w=π x from ww))
  have all:top=univ:=(show IsClopen top from ⟨closedTop,openTop⟩).eq_univ ⟨_,wt⟩
  have topX:(⟨x,hx⟩:U)∈top:=all ▸ mem_univ _
  have topY:(⟨y,hy⟩:U)∈top:=all ▸ mem_univ _
  exact embed (Prod.ext same (le_antisymm (topY x same) (topX y same.symm)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_connected_positive_height_region_of_an_embedded_proper_projection_is_a_single_ordered_sheet
