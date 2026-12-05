import TwoAxisHelicoid.PaperEveryPositiveNodalDomainOnAnActualExteriorHalfPlaneSheetMeetsAnEdgeOrTheCompactInnerArc
import TwoAxisHelicoid.PaperASingleCompactMaterialBoundaryArcWithFinitelyManyZerosMeetsOnlyFinitelyManyNodalDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology unitInterval
/-- The finite list counts actual connected domains, including a possible
identically zero inner arc and either sign on either unbounded edge. -/
theorem finitely_many_positive_material_domains_on_the_closed_exterior_parameter_strip
    {B:ℝ}(h:unitInterval×Ici B→ℝ)(ch:Continuous h)
    (touch:∀p,0<h p→∃z∈connectedComponentIn {x|0<h x} p,(z.2:ℝ)=B ∨ z.1=0 ∨ z.1=1)
    (left:(∀r,0<h (0,r)) ∨ (∀r,h (0,r)≤0))
    (right:(∀r,0<h (1,r)) ∨ (∀r,h (1,r)≤0))
    (innerZeros:({t:unitInterval|h (t,⟨B,show B≤B from le_rfl⟩)=0}.Finite) ∨ (∀t:unitInterval,h (t,⟨B,show B≤B from le_rfl⟩)≤0)):
    ((fun p=>connectedComponentIn {x|0<h x} p) '' {x|0<h x}).Finite:=by
  let _ :PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let f:=fun t:unitInterval=>(t,(⟨B,show B≤B from le_rfl⟩:Ici B))
  let l:=fun r:Ici B=>((0:unitInterval),r)
  let d:=fun r:Ici B=>((1:unitInterval),r)
  have cf:Continuous f:=continuous_id.prodMk continuous_const
  let U:={x|0<h x}
  let components:=fun p=>connectedComponentIn U p
  have fi:((components ∘ f) '' {t|0<h (f t)}).Finite:=by
    rcases innerZeros with z|s
    · exact a_material_boundary_arc_with_finitely_many_zeros_meets_only_finitely_many_positive_components h f cf (ch.comp cf) z
    · exact a_connected_material_edge_with_one_sign_meets_at_most_one_positive_component h f cf (.inr s)
  have fl:=a_connected_material_edge_with_one_sign_meets_at_most_one_positive_component h l (continuous_const.prodMk continuous_id) left
  have fr:=a_connected_material_edge_with_one_sign_meets_at_most_one_positive_component h d (continuous_const.prodMk continuous_id) right
  apply ((fi.union fl).union fr).subset
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨⟨t,r⟩,zc,edge⟩:=touch p hp
  have pos:0<h (t,r):=connectedComponentIn_subset U p zc
  have eq:=connectedComponentIn_eq zc
  rcases edge with e|e|e
  · have er:r=(⟨B,show B≤B from le_rfl⟩:Ici B):=Subtype.ext e
    subst r
    exact Or.inl (Or.inl ⟨t,pos,eq.symm⟩)
  · change t=0 at e;subst t
    exact Or.inl (Or.inr ⟨r,pos,eq.symm⟩)
  · change t=1 at e;subst t
    exact Or.inr ⟨r,pos,eq.symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finitely_many_positive_material_domains_on_the_closed_exterior_parameter_strip
