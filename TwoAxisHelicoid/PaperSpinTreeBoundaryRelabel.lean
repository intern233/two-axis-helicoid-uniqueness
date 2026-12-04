import TwoAxisHelicoid.PaperSpinPhysicalTreeBoundary

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
variable {V P:Type*} {owner:P→V} {flip:P→P} {K:Set V} {L:Set P}

def spinTreeBoundary (owner:P→V) (K:Set V) (L:Set P):Set P:={p | owner p∈K ∧ p∉L}

def spinTreeVertexPort (owner:P→V) (v:V):Set P:={p | owner p=v}

theorem spinTreeRootBoundary (v:V):spinTreeBoundary owner {v} ∅=spinTreeVertexPort owner v:=by ext p;simp [spinTreeBoundary,spinTreeVertexPort]

def spinTreeJoinLeft (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) (p:P) (old:owner p∈K) (fresh:owner (flip p)∉K):↥(spinTreeBoundary owner K L):=
  ⟨p,old,fun h=>fresh (tr.endpoints inv p h).2⟩

def spinTreeJoinRight (p:P):↥(spinTreeVertexPort owner (owner (flip p))):=⟨flip p,rfl⟩

def spinUnmergedEdges (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) (p:P) (old:owner p∈K) (fresh:owner (flip p)∉K):=
  {z:↥(spinTreeBoundary owner K L) // z≠spinTreeJoinLeft tr inv p old fresh} ⊕
  {z:↥(spinTreeVertexPort owner (owner (flip p))) // z≠spinTreeJoinRight p}

def spinUnmergedVal (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) (p:P) (old:owner p∈K) (fresh:owner (flip p)∉K):
    spinUnmergedEdges tr inv p old fresh→P:=Sum.elim (fun z=>z.1.1) (fun z=>z.1.1)

theorem spinTreeBoundary_step (tr:SpinPortGrowth owner flip K L) (inv:Involutive flip) (p:P) (old:owner p∈K) (fresh:owner (flip p)∉K):
    ∃e:spinUnmergedEdges tr inv p old fresh≃↥(spinTreeBoundary owner (insert (owner (flip p)) K) (insert p (insert (flip p) L))),
      ∀a,(e a).1=spinUnmergedVal tr inv p old fresh a:=by
  let W:=owner (flip p)
  let N:=spinTreeBoundary owner (insert W K) (insert p (insert (flip p) L))
  let T:=spinUnmergedEdges tr inv p old fresh
  let f:=spinUnmergedVal tr inv p old fresh
  have domain (z:T):f z∈N:=by
    rcases z with z|z
    · have a:=z.1.2
      refine ⟨mem_insert_of_mem _ a.1,?_⟩
      rintro (eq|eq|bad)
      · exact z.2 (Subtype.ext eq)
      · exact fresh (eq ▸ a.1)
      · exact a.2 bad
    · have a:owner z.1.1=W:=z.1.2
      refine ⟨Or.inl a,?_⟩
      rintro (eq|eq|bad)
      · have zp:z.1.1=p:=eq
        have ww:owner p=W:=(congrArg owner zp.symm).trans a
        exact fresh (show W∈K from ww ▸ old)
      · exact z.2 (Subtype.ext eq)
      · exact fresh (show W∈K from a ▸ (tr.endpoints inv _ bad).1)
  let g:T→N:=fun z=>⟨f z,domain z⟩
  have inj:Injective g:=by
    rintro (a|a) (b|b) eq
    · have e:a.1.1=b.1.1:=congrArg (fun z:↥N=>z.1) eq
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext e))
    · have e:a.1.1=b.1.1:=congrArg Subtype.val eq
      exact False.elim (fresh (b.1.2 ▸ (e ▸ a.1.2.1)))
    · have e:b.1.1=a.1.1:=(congrArg Subtype.val eq).symm
      exact False.elim (fresh (a.1.2 ▸ (e ▸ b.1.2.1)))
    · have e:a.1.1=b.1.1:=congrArg (fun z:↥N=>z.1) eq
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext e))
  have sur:Surjective g:=by
    rintro ⟨q,hq⟩
    have lq:q∉L:=fun h=>hq.2 (Or.inr (Or.inr h))
    rcases hq.1 with h|h
    · exact ⟨.inr ⟨⟨q,h⟩,fun e=>hq.2 (Or.inr (Or.inl (congrArg Subtype.val e)))⟩,Subtype.ext rfl⟩
    · exact ⟨.inl ⟨⟨q,h,lq⟩,fun e=>hq.2 (Or.inl (congrArg Subtype.val e))⟩,Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun _=>rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTreeBoundary_step
