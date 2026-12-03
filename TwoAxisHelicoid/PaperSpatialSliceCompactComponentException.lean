import TwoAxisHelicoid.PaperCompactSliceComponentFrontier
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- A compact connected component of a closed spatial slice with the
frontier-crossing property must contain the exceptional point. -/
theorem compact_component_of_off_point_frontier_test_contains_exception {E:Type*}
    [MetricSpace E] [ProperSpace E] {S:Set E} (sc:IsClosed S) {o:E} (p:S)
    (test:∀ V:Set E,IsCompact V → V∈𝓝 (p:E) → o∉V → ∃ y∈frontier V,y∈S)
    (compact:IsCompact (connectedComponent p)) :
    ∃ q∈connectedComponent p,(q:E)=o := by
  classical
  by_contra! absent
  let C:Set E:=Subtype.val '' connectedComponent p
  have cC:IsCompact C:=compact.image continuous_subtype_val
  have oc:o∉C:=by rintro ⟨q,hq,eq⟩;exact absent q hq eq
  obtain ⟨B,bo,cb,bc⟩:=exists_isOpen_superset_and_isCompact_closure cC
  let O:=B∩({o}:Set E)ᶜ
  have op:IsOpen O:=bo.inter isClosed_singleton.isOpen_compl
  have incl:C⊆O:=fun y hy=>⟨cb hy,fun eq=>oc ((show y=o from eq) ▸ hy)⟩
  obtain ⟨U,uo,cu,cl⟩:=cC.exists_isOpen_closure_subset (op.mem_nhdsSet.mpr incl)
  let V:=closure U
  have cv:IsCompact V:=bc.of_isClosed_subset isClosed_closure (fun y hy=>subset_closure (cl hy).1)
  have avoid:o∉V:=fun h=>(cl h).2 rfl
  have pC:(p:E)∈C:=⟨p,mem_connectedComponent,rfl⟩
  have pv:(p:E)∈V:=subset_closure (cu pC)
  obtain ⟨q,belongs,boundary⟩:=compact_slice_component_reaches_frontier sc cv p.property pv (fun W cw sub near=>test W cw near (fun ow=>avoid (sub ow)))
  let toFull:↥(S∩V)→S:=fun v=>⟨v.val,v.property.1⟩
  have ct:Continuous toFull:=continuous_subtype_val.subtype_mk _
  have full:toFull q∈connectedComponent p:=ct.mapsTo_connectedComponent (⟨p.val,p.property,pv⟩:↥(S∩V)) belongs
  have yu:(q:E)∈U:=cu ⟨toFull q,full,rfl⟩
  have yi:(q:E)∈interior V:=interior_mono subset_closure (uo.interior_eq.symm ▸ yu)
  exact boundary.2 yi
end
end TwoAxisHelicoid.Paper
