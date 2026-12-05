import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
private theorem fiber_prefix_count (F:Finset ℝ){x y:ℝ}(hx:x∈F)(hy:y∈F)(h:x≤y):
    let R:=fun z:ℝ=>(F.filter fun v=>v≤z).card
    R y+1=R x+(F.filter fun v=>x≤v ∧ v≤y).card ∧
    (x<y → R y=R x+1+(F.filter fun v=>x<v ∧ v<y).card):=by
  classical
  intro R
  let L:=F.filter (fun v=>v<x)
  let M:=F.filter (fun v=>x≤v ∧ v≤y)
  have lnot:x∉L:=by simp [L]
  have left:insert x L=F.filter fun v=>v≤x:=by
    ext v
    simp only [Finset.mem_insert,Finset.mem_filter,L]
    constructor
    · rintro (rfl|⟨mem,less⟩)
      · exact ⟨hx,le_rfl⟩
      · exact ⟨mem,less.le⟩
    · rintro ⟨mem,le⟩
      exact le.eq_or_lt.imp_right (fun lt=>⟨mem,lt⟩)
  have rleft:R x=L.card+1:=by change (F.filter _).card=_;rw [←left,Finset.card_insert_of_notMem lnot]
  have split:L∪M=F.filter fun v=>v≤y:=by
    ext v
    simp only [Finset.mem_union,Finset.mem_filter,L,M]
    constructor
    · rintro (⟨mem,lo⟩|⟨mem,_,lo⟩)
      · exact ⟨mem,lo.le.trans h⟩
      · exact ⟨mem,lo⟩
    · rintro ⟨mem,endPt⟩
      by_cases before:v<x
      · exact Or.inl ⟨mem,before⟩
      · exact Or.inr ⟨mem,le_of_not_gt before,endPt⟩
  have dis:Disjoint L M:=Finset.disjoint_left.mpr (by intro v lo hi;exact (Finset.mem_filter.mp lo).2.not_ge (Finset.mem_filter.mp hi).2.1)
  have total:R y=L.card+M.card:=by change (F.filter _).card=_;rw [←split,Finset.card_union_of_disjoint dis]
  refine ⟨by change R y+1=R x+M.card;omega,?_⟩
  intro strict
  let O:=F.filter fun v=>x<v ∧ v<y
  have sides:insert x (insert y O)=M:=by
    ext v
    simp only [O,M,Finset.mem_insert,Finset.mem_filter]
    constructor
    · rintro (rfl|rfl|⟨mem,gt,lt⟩)
      · exact ⟨hx,le_rfl,h⟩
      · exact ⟨hy,h,le_rfl⟩
      · exact ⟨mem,gt.le,lt.le⟩
    · rintro ⟨mem,lo,hi⟩
      rcases eq_or_lt_of_le lo with e|e
      · exact Or.inl e.symm
      rcases eq_or_lt_of_le hi with f|f
      · exact Or.inr (Or.inl f)
      · exact Or.inr (Or.inr ⟨mem,e,f⟩)
  have na:x∉insert y O:=by simp [O,strict.ne]
  have nb:y∉O:=by simp [O]
  have middle:M.card=O.card+1+1:=by rw [←sides,Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb]
  change R y=R x+1+O.card
  omega
theorem in_a_finite_physical_fiber_preserving_the_closed_strip_count_between_two_pairs_of_ordered_endpoints_transfers_one_positive_return_and_its_entire_open_rank_to_the_other_pair
    (F:Finset ℝ){a b c d:ℝ}(ha:a∈F)(hb:b∈F)(hc:c∈F)(hd:d∈F)(up:a<b)
    (transport:(a≤c ∧ b≤d ∧ (F.filter fun v=>a≤v ∧ v≤c).card=(F.filter fun v=>b≤v ∧ v≤d).card) ∨
      (c≤a ∧ d≤b ∧ (F.filter fun v=>c≤v ∧ v≤a).card=(F.filter fun v=>d≤v ∧ v≤b).card)):
    c<d ∧ (F.filter fun v=>a<v ∧ v<b).card=(F.filter fun v=>c<v ∧ v<d).card:=by
  classical
  let R:=fun z:ℝ=>(F.filter fun v=>v≤z).card
  have ab:R b=R a+1+(F.filter fun v=>a<v ∧ v<b).card:=(fiber_prefix_count F ha hb up.le).2 up
  have sum:R d+R a=R b+R c:=by
    rcases transport with ⟨ac,bd,eq⟩|⟨ca,db,eq⟩
    · have one:= (fiber_prefix_count F ha hc ac).1
      have two:= (fiber_prefix_count F hb hd bd).1
      change R c+1=R a+_ at one
      change R d+1=R b+_ at two
      omega
    · have one:= (fiber_prefix_count F hc ha ca).1
      have two:= (fiber_prefix_count F hd hb db).1
      change R a+1=R c+_ at one
      change R b+1=R d+_ at two
      omega
  have cd:c<d:=by
    by_contra! le
    have mon:R d≤R c:=Finset.card_le_card (by
      intro v hv
      obtain ⟨mem,small⟩:=Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨mem,small.trans le⟩)
    omega
  have dc:R d=R c+1+(F.filter fun v=>c<v ∧ v<d).card:=(fiber_prefix_count F hc hd cd.le).2 cd
  exact ⟨cd,by omega⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_a_finite_physical_fiber_preserving_the_closed_strip_count_between_two_pairs_of_ordered_endpoints_transfers_one_positive_return_and_its_entire_open_rank_to_the_other_pair
