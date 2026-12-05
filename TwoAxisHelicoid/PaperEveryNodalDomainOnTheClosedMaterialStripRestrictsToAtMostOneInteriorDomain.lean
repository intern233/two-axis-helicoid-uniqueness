import TwoAxisHelicoid.PaperInwardDeformationPreservesEachOpenNodalComponentOnTheInterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology unitInterval

def openMaterialPolarStrip (B:ℝ):Set (unitInterval×Ici B):=
  {z|0<(z.1:ℝ) ∧ (z.1:ℝ)<1 ∧ B<(z.2:ℝ)}

/-- The angular edges and compact inner arc cannot join two different
interior nodal domains of a continuous height. -/
theorem restricting_a_material_strip_to_its_interior_preserves_each_open_component
    {B:ℝ}{O:Set (unitInterval×Ici B)}(op:IsOpen O){x:unitInterval×Ici B}(hx:x∈O∩openMaterialPolarStrip B):
    connectedComponentIn (O∩openMaterialPolarStrip B) x=connectedComponentIn O x∩openMaterialPolarStrip B:=by
  let _ : LocallyPathConnectedSpace unitInterval:=(isQuotientMap_projIcc (a:=(0:ℝ)) (b:=1) (h:=zero_le_one)).locallyPathConnectedSpace
  let project:=fun r:ℝ=>(⟨max B r,le_max_left B r⟩:Ici B)
  have pr:Continuous project:=(continuous_const.max continuous_id).subtype_mk _
  have pid:project ∘ (Subtype.val:Ici B→ℝ)=id:=funext (fun i=>Subtype.ext (max_eq_right i.2))
  have co:Topology.IsCoinducing project:=.of_isOpen_preimage_iff_isOpen (fun W=>⟨fun hw=>by
    have hc:=hw.preimage (continuous_subtype_val (p:=fun x:ℝ=>x∈Ici B))
    rwa [←preimage_comp,pid,preimage_id] at hc,fun hw=>hw.preimage pr⟩)
  have quot:Topology.IsQuotientMap project:=⟨co,fun i=>⟨i.val,congrFun pid i⟩⟩
  let _ :LocallyPathConnectedSpace (Ici B):=quot.locallyPathConnectedSpace
  let mid:unitInterval:=⟨1/2,by constructor <;> norm_num⟩
  let g:=fun z:unitInterval×(unitInterval×Ici B)=>
    (Icc.convexComb z.2.1 mid z.1,(⟨(z.2.2:ℝ)+(z.1:ℝ),le_add_of_le_of_nonneg z.2.2.2 z.1.2.1⟩:Ici B))
  have cg:Continuous g:=by dsimp only [g];fun_prop
  have gz(z:unitInterval×Ici B):g (0,z)=z:=by
    apply Prod.ext
    · exact Icc.convexComb_zero _ _
    · apply Subtype.ext;change (z.2:ℝ)+0=(z.2:ℝ);ring
  apply inward_deformation_preserves_open_components_on_the_interior (openMaterialPolarStrip B) g cg gz _ op hx
  rintro t tp ⟨a,r⟩
  change 0<(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(1/2) ∧ (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(1/2)<1 ∧ B<(r:ℝ)+(t:ℝ)
  refine ⟨?_,?_,(show B≤(r:ℝ) from r.property).trans_lt (lt_add_of_pos_right _ tp)⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1,tp]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr a.property.2),tp]

/-- Finiteness on the closed parameterizes all actual interior domains. -/
theorem finitely_many_nodal_domains_on_the_closed_material_strip_give_finitely_many_interior_domains
    {B:ℝ}{O:Set (unitInterval×Ici B)}(op:IsOpen O)
    (fin:((fun p=>connectedComponentIn O p) '' O).Finite):
    ((fun p=>connectedComponentIn (O∩openMaterialPolarStrip B) p) '' (O∩openMaterialPolarStrip B)).Finite:=by
  apply (fin.image (fun C=>C∩openMaterialPolarStrip B)).subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,⟨p,hp.1,rfl⟩,(restricting_a_material_strip_to_its_interior_preserves_each_open_component op hp).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.restricting_a_material_strip_to_its_interior_preserves_each_open_component
#print axioms TwoAxisHelicoid.Paper.finitely_many_nodal_domains_on_the_closed_material_strip_give_finitely_many_interior_domains
