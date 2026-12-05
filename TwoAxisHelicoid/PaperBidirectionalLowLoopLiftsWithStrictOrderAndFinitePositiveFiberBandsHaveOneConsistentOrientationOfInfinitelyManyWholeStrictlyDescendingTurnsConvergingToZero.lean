import TwoAxisHelicoid.PaperInALocallyInjectivelyProjectedOrderedSurfaceFiniteUpperTailsOfTheFiberForbidAnyUpwardMonodromyForALoopLiftedFromEveryPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
universe u
private theorem iterate_strictly_descending_ordered_edges {M:Type u}(h:M→ℝ)(S:Set M)(E:M→M→Prop){p:M}
    (member:p∈S)(next:∀x∈S,h x≤h p→∃y∈S,E x y)
    (order:∀{u v u' v'},E u v→E u' v'→h u<h u'→h v<h v')
    (initial:∃v∈S,E p v ∧ h v<h p):
    ∃z:ℕ→M,z 0=p ∧ (∀i,z i∈S) ∧ StrictAnti (h ∘ z) ∧ ∀i,E (z i) (z (i+1)):=by
  classical
  let Z:={x:M|x∈S ∧ h x≤h p ∧ ∃y∈S,E x y ∧ h y<h x}
  let start:Z:=⟨p,member,le_rfl,initial⟩
  have succ(x:Z):∃v:Z,E x.val v.val ∧ h v.val<h x.val:=by
    obtain ⟨v,vs,edge,lower⟩:=x.property.2.2
    have vp:h v≤h p:=lower.le.trans x.property.2.1
    obtain ⟨j,jS,vj⟩:=next v vs vp
    exact ⟨⟨v,vs,vp,j,jS,vj,order vj edge lower⟩,edge,lower⟩
  choose f edge lower using succ
  let z(k:ℕ):=(f^[k] start).val
  refine ⟨z,rfl,fun k=>(f^[k] start).property.1,strictAnti_nat_of_succ_lt ?_,?_⟩
  · intro k; simpa only [Function.comp_apply,z,Function.iterate_succ_apply'] using lower (f^[k] start)
  · intro k; simpa only [z,Function.iterate_succ_apply'] using edge (f^[k] start)

/-- An actual path property may specify the entire projected loop and the height controls on its whole trace. All turns below are paths having that very property, with one orientation fixed for the entire descending sequence. -/
theorem sufficiently_low_bidirectional_ordered_nonclosed_loop_lifts_with_finite_positive_fiber_bands_have_an_infinite_coherent_sequence_of_whole_turns_descending_to_zero
    {M:Type u}[TopologicalSpace M](h:M→ℝ)(S:Set M)(good:C(unitInterval,M)→Prop)
    (positive:∀x∈S,0<h x){p:M}(member:p∈S)
    (outbound:∀x∈S,h x≤h p→∃γ:C(unitInterval,M),good γ ∧ γ 0=x ∧ γ 1∈S)
    (inbound:∀x∈S,h x≤h p→∃γ:C(unitInterval,M),good γ ∧ γ 1=x ∧ γ 0∈S)
    (move:∀γ:C(unitInterval,M),good γ→h (γ 0)≠h (γ 1))
    (order:∀γ:C(unitInterval,M),good γ→∀η:C(unitInterval,M),good η→(h (γ 0)<h (η 0) ↔ h (γ 1)<h (η 1)))
    (finiteBands:∀a>0,∃N:ℕ,∀k:ℕ,∀f:Fin k→M,Injective f→(∀i,f i∈S ∧ a≤h (f i) ∧ h (f i)≤h p)→k≤N):
    ∃z:ℕ→M,∃γ:ℕ→C(unitInterval,M),z 0=p ∧ (∀i,z i∈S ∧ good (γ i)) ∧
      StrictAnti (h ∘ z) ∧ Tendsto (h ∘ z) atTop (𝓝 0) ∧
      ((∀i,γ i 0=z i ∧ γ i 1=z (i+1)) ∨ (∀i,γ i 1=z i ∧ γ i 0=z (i+1))):=by
  classical
  let E(u v:M):=∃γ:C(unitInterval,M),good γ ∧ γ 0=u ∧ γ 1=v
  have out(x:M)(xs:x∈S)(le:h x≤h p):∃v∈S,E x v:=by
    obtain ⟨γ,g,b,e⟩:=outbound x xs le
    exact ⟨γ 1,e,γ,g,b,rfl⟩
  have back(x:M)(xs:x∈S)(le:h x≤h p):∃v∈S,E v x:=by
    obtain ⟨γ,g,b,e⟩:=inbound x xs le
    exact ⟨γ 0,e,γ,g,rfl,b⟩
  have law {u v u' v':M}(e:E u v)(e':E u' v'):h u<h u' ↔ h v<h v':=by
    obtain ⟨γ,g,rfl,rfl⟩:=e
    obtain ⟨η,j,rfl,rfl⟩:=e'
    exact order γ g η j
  obtain ⟨v,vs,e⟩:=out p member le_rfl
  have ne:h p≠h v:=by obtain ⟨γ,g,b,t⟩:=e;rw [←b,←t];exact move γ g
  have sequence:∃z:ℕ→M,z 0=p ∧ (∀i,z i∈S) ∧ StrictAnti (h ∘ z) ∧
      ((∀i,E (z i) (z (i+1))) ∨ (∀i,E (z (i+1)) (z i))):=by
    rcases lt_or_gt_of_ne ne with up|down
    · obtain ⟨w,ws,we⟩:=back p member le_rfl
      obtain ⟨z,start,all,dec,edges⟩:=iterate_strictly_descending_ordered_edges h S (fun u v=>E v u) member back (fun e f=>(law e f).mpr) ⟨w,ws,we,(law we e).mpr up⟩
      exact ⟨z,start,all,dec,Or.inr edges⟩
    · obtain ⟨z,start,all,dec,edges⟩:=iterate_strictly_descending_ordered_edges h S E member out (fun e f=>(law e f).mp) ⟨v,vs,e,down⟩
      exact ⟨z,start,all,dec,Or.inl edges⟩
  obtain ⟨z,start,zin,dec,side⟩:=sequence
  have top(i:ℕ):h (z i)≤h p:=start ▸ dec.antitone (Nat.zero_le i)
  have small(a:ℝ)(ap:0<a):∃i,h (z i)<a:=by
    by_contra! all
    obtain ⟨N,bound⟩:=finiteBands a ap
    let f(i:Fin (N+1)):=z i.val
    have fi:Injective f:=fun i j eq=>Fin.ext (dec.injective (congrArg h eq))
    have impossible:=bound (N+1) f fi (fun i=>⟨zin _,all _,top _⟩)
    omega
  have limit:Tendsto (h ∘ z) atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.mpr
    intro a ap
    obtain ⟨k,hk⟩:=small a ap
    refine ⟨k,fun j hj=>?_⟩
    change dist (h (z j)) 0<a
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (positive _ (zin j))]
    exact (dec.antitone hj).trans_lt hk
  rcases side with fwd|rev
  · choose γ goodγ left right using fwd
    exact ⟨z,γ,start,fun i=>⟨zin i,goodγ i⟩,dec,limit,Or.inl (fun i=>⟨left i,right i⟩)⟩
  · choose γ goodγ left right using rev
    exact ⟨z,γ,start,fun i=>⟨zin i,goodγ i⟩,dec,limit,Or.inr (fun i=>⟨right i,left i⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sufficiently_low_bidirectional_ordered_nonclosed_loop_lifts_with_finite_positive_fiber_bands_have_an_infinite_coherent_sequence_of_whole_turns_descending_to_zero

