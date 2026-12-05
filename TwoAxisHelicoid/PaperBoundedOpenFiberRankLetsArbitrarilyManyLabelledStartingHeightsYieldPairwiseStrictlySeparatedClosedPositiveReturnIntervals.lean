import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
/-- If each positive return crosses at most M other starting heights, then
n(M+2) distinct starts contain n returns with even their closed intervals
pairwise strictly separated. -/
theorem bounded_open_fiber_rank_extracts_strictly_separated_positive_closed_returns
    (f:ℝ→ℝ)(M n:ℕ)(F:Finset ℝ)(pos:∀a∈F,a<f a)
    (rank:∀a∈F,(F.filter fun b=>a<b ∧ b<f a).card≤M)
    (room:n*(M+2)≤F.card):
    ∃S:Finset ℝ,S⊆F ∧ S.card=n ∧ ∀a∈S,∀b∈S,a<b→f a<b:=by
  classical
  induction n generalizing F with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at room
    have nonempty:F.Nonempty:=Finset.card_pos.mp (by omega)
    let a:=F.min' nonempty
    have ha:a∈F:=F.min'_mem nonempty
    have below(b:ℝ)(hb:b∈F):a≤b:=F.min'_le b hb
    let keep:=F.filter fun b=>f a<b
    let middle:=F.filter fun b=>a<b ∧ b<f a
    have cover:F⊆insert a (insert (f a) (middle∪keep)):=by
      intro b hb
      by_cases e:b=a
      · simp [e]
      by_cases e':b=f a
      · simp [e']
      have ab:a<b:=lt_of_le_of_ne (below b hb) (Ne.symm e)
      rcases lt_or_gt_of_ne e' with bm|bk
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,ab,bm⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,bk⟩)))
    have enough:n*(M+2)≤keep.card:=by
      have h₁:=Finset.card_le_card cover
      have h₂:=Finset.card_insert_le a (insert (f a) (middle∪keep))
      have h₃:=Finset.card_insert_le (f a) (middle∪keep)
      have h₄:=Finset.card_union_le middle keep
      have h₅:middle.card≤M:=rank a ha
      omega
    have inc:keep⊆F:=Finset.filter_subset _ _
    have smaller(b:ℝ)(hb:b∈keep):(keep.filter fun c=>b<c ∧ c<f b).card≤M:=by
      apply (Finset.card_le_card _).trans (rank b (inc hb))
      intro z hz
      obtain ⟨zk,ineq⟩:=Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨inc zk,ineq⟩
    obtain ⟨S,sub,num,separated⟩:=ih keep (fun b hb=>pos b (inc hb)) smaller enough
    have high(b:ℝ)(hb:b∈S):f a<b:=(Finset.mem_filter.mp (sub hb)).2
    have skip:a∉S:=fun m=>(pos a ha).asymm (high a m)
    refine ⟨insert a S,Finset.insert_subset ha (sub.trans inc),?_,?_⟩
    · rw [Finset.card_insert_of_notMem skip,num]
    · intro b hb c hc lt
      rcases Finset.mem_insert.mp hb with rfl|bs
      · rcases Finset.mem_insert.mp hc with rfl|cs
        · exact (lt_irrefl _ lt).elim
        · exact high c cs
      · rcases Finset.mem_insert.mp hc with rfl|cs
        · exact (lt_asymm lt ((pos a ha).trans (high b bs))).elim
        · exact separated b bs c cs lt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_open_fiber_rank_extracts_strictly_separated_positive_closed_returns
