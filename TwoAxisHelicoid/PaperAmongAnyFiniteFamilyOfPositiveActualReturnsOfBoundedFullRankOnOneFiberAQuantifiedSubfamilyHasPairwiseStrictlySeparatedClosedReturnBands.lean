import TwoAxisHelicoid.PaperBoundedOpenFiberRankLetsArbitrarilyManyLabelledStartingHeightsYieldPairwiseStrictlySeparatedClosedPositiveReturnIntervals
import Mathlib.Data.Set.Card
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
/-- Select actual given returns without replacing their witnesses by
interpolants. The counted heights are those of the full underlying fiber. -/
theorem a_finite_family_of_returns_with_a_common_bound_on_true_open_fiber_cardinalities_contains_many_strictly_separated_closed_return_bands
    {n M:ℕ}(lo hi:Fin (n*(M+2))→ℝ)(inj:Injective lo)(fiber:Set ℝ)
    (onFiber:∀i,lo i∈fiber)(pos:∀i,lo i<hi i)
    (rank:∀i,let E:={h:ℝ|h∈Ioo (lo i) (hi i) ∧ h∈fiber}
      E.Finite ∧ Nat.card E≤M):
    ∃f:Fin n↪Fin (n*(M+2)),∀i j,i≠j→hi (f i)<lo (f j) ∨ hi (f j)<lo (f i):=by
  classical
  let F:=Finset.univ.image lo
  let ind:ℝ→Option (Fin (n*(M+2))):=fun b=>if p:∃i,lo i=b then some p.choose else none
  let finish:=fun b:ℝ=>(ind b).elim b hi
  have back(i:Fin (n*(M+2))):finish (lo i)=hi i:=by
    have ex:∃j,lo j=lo i:=⟨i,rfl⟩
    have pick:ex.choose=i:=inj ex.choose_spec
    simp [finish,ind,ex,pick]
  have member(b:ℝ)(m:b∈F):∃i,lo i=b:=by
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp m
    exact ⟨i,eq⟩
  have bound(b:ℝ)(bm:b∈F):(F.filter fun c=>b<c ∧ c<finish b).card≤M:=by
    obtain ⟨i,rfl⟩:=member b bm
    rw [back]
    let E:={c:ℝ|c∈Ioo (lo i) (hi i) ∧ c∈fiber}
    let T:=F.filter fun c=>lo i<c ∧ c<hi i
    have sub:(T:Set ℝ)⊆E:=by
      intro c hc
      obtain ⟨inF,inter⟩:=Finset.mem_filter.mp hc
      obtain ⟨j,rfl⟩:=member _ inF
      exact ⟨inter,onFiber j⟩
    have cb: T.card≤E.ncard:=by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard sub (rank i).1
    exact cb.trans (rank i).2
  obtain ⟨S,sub,card,sep⟩:=bounded_open_fiber_rank_extracts_strictly_separated_positive_closed_returns finish M n F (by
    intro b hb;obtain ⟨i,rfl⟩:=member _ hb;rw [back];exact pos i) bound (by
    rw [show F.card=n*(M+2) by simp [F,Finset.card_image_of_injective _ inj]])
  let e:Fin n≃S:=(Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using card)).symm
  choose g eq using fun b:S=>member _ (sub b.property)
  have gi:Injective g:=by intro u v h;apply Subtype.ext;exact (eq u).symm.trans ((congrArg lo h).trans (eq v))
  let f:Fin n↪Fin (n*(M+2)):=e.toEmbedding.trans ⟨g,gi⟩
  have same(i:Fin n):lo (f i)=(e i).val:=eq _
  have old(i:Fin n):lo (f i)∈S:=same i ▸ (e i).property
  refine ⟨f,?_⟩
  intro i j ne
  have neq:lo (f i)≠lo (f j):=fun h=>ne (f.injective (inj h))
  rcases lt_or_gt_of_ne neq with less|more
  · have h:=sep _ (old i) _ (old j) less
    exact Or.inl ((back (f i)) ▸ h)
  · have h:=sep _ (old j) _ (old i) more
    exact Or.inr ((back (f j)) ▸ h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_family_of_returns_with_a_common_bound_on_true_open_fiber_cardinalities_contains_many_strictly_separated_closed_return_bands
