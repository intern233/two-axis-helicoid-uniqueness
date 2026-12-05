import TwoAxisHelicoid.RectangleIntermediateValue
import TwoAxisHelicoid.CircleLiftNeighborhood
import Mathlib.Topology.UrysohnsLemma
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Topology unitInterval

/-- A continuous level separating the two radial sides of a rectangle
has a single compact connected piece meeting both angular edges. -/
theorem a_single_compact_connected_level_set_crosses_both_angular_edges_of_a_rectangle
    (h:unitInterval × unitInterval→ℝ) (ch:Continuous h)
    (left:∀y,h (0,y)≤0) (right:∀y,0≤h (1,y)) :
    ∃K:Set (unitInterval × unitInterval),IsCompact K ∧ IsConnected K ∧
      (∀q∈K,h q=0) ∧ (∃q∈K,q.2=0) ∧ ∃q∈K,q.2=1 := by
  classical
  let C := {q:unitInterval × unitInterval|h q=0}
  have cc : IsClosed C := isClosed_eq ch continuous_const
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp cc.isCompact
  let bot := {q:unitInterval × unitInterval|q.2=0}
  let top := {q:unitInterval × unitInterval|q.2=1}
  have cb : IsClosed bot := isClosed_eq continuous_snd continuous_const
  have ct : IsClosed top := isClosed_eq continuous_snd continuous_const
  let A := (Subtype.val:C→_) ⁻¹' bot
  let B := (Subtype.val:C→_) ⁻¹' top
  have ca : IsCompact A := (cb.preimage continuous_subtype_val).isCompact
  have co : IsOpen Bᶜ := (ct.preimage continuous_subtype_val).isOpen_compl
  by_contra none
  have dis (q:A) : connectedComponent (q.val:C) ⊆ Bᶜ := by
    intro v hv vb
    let K := (Subtype.val:C→_) '' connectedComponent (q.val:C)
    have cq : IsCompact K := isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have cn : IsConnected K := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    exact none ⟨K,cq,cn,by rintro _ ⟨z,_,rfl⟩;exact z.property,
      ⟨q.val.val,⟨q.val,mem_connectedComponent,rfl⟩,q.property⟩,v.val,⟨v,hv,rfl⟩,vb⟩
  choose G cl own inside using fun q:A=>clopen_inside_component_neighborhood q.val co (dis q)
  obtain ⟨t,cover⟩ := ca.elim_finite_subcover G (fun q=>(cl q).isOpen)
    (fun q hq=>mem_iUnion.mpr ⟨⟨q,hq⟩,own ⟨q,hq⟩⟩)
  let W := ⋃q∈t,G q
  have wc : IsClopen W := ⟨isClosed_biUnion_finset (fun q _=>(cl q).isClosed),
    isOpen_iUnion (fun q=>isOpen_iUnion (fun _=>(cl q).isOpen))⟩
  have noTop {q:C} (inW:q∈W) : q∉B := by
    obtain ⟨v,_,g⟩:=mem_iUnion₂.mp inW
    exact inside v g
  let low := bot ∪ (Subtype.val:C→_) '' W
  let high := top ∪ (Subtype.val:C→_) '' Wᶜ
  have lcl : IsClosed low := cb.union (wc.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hcl : IsClosed high := ct.union (wc.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have sep : Disjoint low high := by
    apply disjoint_left.mpr
    intro q l u
    rcases l with b | ⟨v,vw,rfl⟩
    · rcases u with t | ⟨v,vw,rfl⟩
      · exact zero_ne_one ((show q.2=0 from b).symm.trans t)
      · exact vw (cover b)
    · rcases u with tp | ⟨v',v'w,eq⟩
      · exact noTop vw tp
      · exact v'w ((Subtype.ext eq : v'=v) ▸ vw)
  obtain ⟨g,gl,gh,_⟩ := exists_continuous_zero_one_of_isClosed lcl hcl sep
  let F := fun q=>Complex.equivRealProd.symm (h q,2*g q-1)
  have cf : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp
    (ch.prodMk ((continuous_const.mul g.continuous).sub continuous_const))
  obtain ⟨q,zero⟩ := rectangle_intermediate_value_two_coordinates F cf left right
    (fun x=>by change 2*g (x,0)-1<0;rw [gl (Or.inl rfl : (x,(0:unitInterval))∈low)];norm_num)
    (fun x=>by change 0<2*g (x,1)-1;rw [gh (Or.inl rfl : (x,(1:unitInterval))∈high)];norm_num)
  have qC : q∈C := congrArg Complex.re zero
  have half : 2*g q-1=0 := congrArg Complex.im zero
  by_cases w : (⟨q,qC⟩:C)∈W
  · have v := gl (Or.inr ⟨⟨q,qC⟩,w,rfl⟩ : q∈low)
    change g q=0 at v;linarith
  · have v := gh (Or.inr ⟨⟨q,qC⟩,w,rfl⟩ : q∈high)
    change g q=1 at v;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_compact_connected_level_set_crosses_both_angular_edges_of_a_rectangle
