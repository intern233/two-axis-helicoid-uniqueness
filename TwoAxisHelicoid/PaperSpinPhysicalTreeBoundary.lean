import TwoAxisHelicoid.PaperSpinPhysicalSpanningSeams

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
variable {V P:Type*} {owner:P→V} {flip:P→P} {K:Set V} {L:Set P}

theorem SpinPortGrowth.endpoints (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip):
    ∀p∈L,owner p∈K ∧ owner (flip p)∈K:=by
  induction tr with
  | root=>exact fun _ h=>h.elim
  | attach tr p old _ ih=>
    intro q h
    rcases h with eq|eq|rest
    · subst q;exact ⟨mem_insert_of_mem _ old,mem_insert _ _⟩
    · subst q;rw [inv];exact ⟨mem_insert _ _,mem_insert_of_mem _ old⟩
    · exact ⟨mem_insert_of_mem _ (ih q rest).1,mem_insert_of_mem _ (ih q rest).2⟩

theorem SpinPortGrowth.closed_partner (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip):
    ∀p∈L,flip p∈L:=by
  induction tr with
  | root=>exact fun _ h=>h.elim
  | attach tr p old fresh ih=>
    intro q h
    rcases h with eq|eq|rest
    · subst q;exact Or.inr (Or.inl rfl)
    · subst q;exact Or.inl (inv p)
    · exact Or.inr (Or.inr (ih q rest))

theorem SpinPortGrowth.only_join (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) {p:P} (fresh:owner (flip p)∉K)
    {q:P} (used:q∈insert p (insert (flip p) L)) (old:owner q∈K) (next:owner (flip q)=owner (flip p)):q=p:=by
  rcases used with eq|eq|used
  · exact eq
  · exact False.elim (fresh (eq ▸ old))
  · exact False.elim (fresh (next ▸ (tr.endpoints inv q used).2))

theorem SpinPortGrowth.earlier_edges (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) {p:P} (fresh:owner (flip p)∉K):
    {q∈insert p (insert (flip p) L) | owner q∈K ∧ owner (flip q)∈K}=L:=by
  ext q;constructor
  · rintro ⟨(eq|eq|h),a,b⟩
    · exact False.elim (fresh (eq ▸ b))
    · exact False.elim (fresh (eq ▸ a))
    · exact h
  · intro h;exact ⟨Or.inr (Or.inr h),tr.endpoints inv q h⟩

theorem SpinPortGrowth.count [Finite V] [Finite P] (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip):L.ncard+2=2*K.ncard:=by
  induction tr with
  | root=>simp
  | @attach K L tr p old fresh ih=>
    have np:p∉L:=fun h=>fresh (tr.endpoints inv p h).2
    have nf:flip p∉L:=fun h=>fresh (tr.endpoints inv (flip p) h).1
    have diff:p≠flip p:=fun e=>fresh (e ▸ old)
    rw [ncard_insert_of_notMem (show p∉insert (flip p) L from fun h=>h.elim diff np),ncard_insert_of_notMem nf,ncard_insert_of_notMem fresh]
    omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPortGrowth.count
#print axioms TwoAxisHelicoid.Paper.SpinPortGrowth.only_join
