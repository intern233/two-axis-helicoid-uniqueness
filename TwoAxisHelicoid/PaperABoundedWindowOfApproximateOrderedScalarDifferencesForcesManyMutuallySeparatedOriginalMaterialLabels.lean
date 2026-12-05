import Mathlib
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

/-- An interval of observed differences cannot be covered by the
ordered differences of a small number of bounded clusters of labels. -/
theorem a_finite_window_of_approximated_scalar_differences_forces_arbitrarily_many_pairwise_separated_material_labels
    {M:Type*}(A:Set M)(f:M→ℝ)(k:ℕ){B:ℝ}(bp:0<B)
    (samples:∀j:Fin (k*k+1),∃p∈A,∃q∈A,|f p-f q-(j.val:ℝ)*(10*B)|<B):
    ∃s:Finset M,s.card=k ∧ (∀p∈s,p∈A) ∧ ∀p∈s,∀q∈s,p≠q → B< |f p-f q|:=by
  classical
  choose p live q seen matched using samples
  have extend(s:Finset M)(small:s.card<k):∃y∈A,∀z∈s,B< |f y-f z|:=by
    by_contra h
    push Not at h
    choose center cm bound using fun x:A=>h x.val x.property
    let idx(j:Fin (k*k+1)):s×s:=(⟨center ⟨p j,live j⟩,cm _⟩,⟨center ⟨q j,seen j⟩,cm _⟩)
    have unique(i j:Fin (k*k+1))(eq:idx i=idx j):i.val≤j.val:=by
      by_contra! gt
      have first:center ⟨p i,live i⟩=center ⟨p j,live j⟩:=congrArg (fun v:s×s=>(v.1:M)) eq
      have second:center ⟨q i,seen i⟩=center ⟨q j,seen j⟩:=congrArg (fun v:s×s=>(v.2:M)) eq
      have pi:=abs_le.mp (bound ⟨p i,live i⟩)
      have pj:=abs_le.mp (bound ⟨p j,live j⟩)
      have qi:=abs_le.mp (bound ⟨q i,seen i⟩)
      have qj:=abs_le.mp (bound ⟨q j,seen j⟩)
      rw [first] at pi
      rw [second] at qi
      have mi:=abs_lt.mp (matched i)
      have mj:=abs_lt.mp (matched j)
      have gap:(j.val:ℝ)+1≤(i.val:ℝ):=by exact_mod_cast gt
      have sep:=mul_le_mul_of_nonneg_right gap (show 0≤10*B by positivity)
      linarith only [pi.1,pi.2,pj.1,pj.2,qi.1,qi.2,qj.1,qj.2,mi.1,mi.2,mj.1,mj.2,sep,bp]
    have inject:Injective idx:=fun i j eq=>Fin.ext (le_antisymm (unique i j eq) (unique j i eq.symm))
    have card:=Fintype.card_le_of_injective idx inject
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at card
    nlinarith only [card,small,Nat.mul_self_le_mul_self small.le]
  have build(j:ℕ)(below:j≤k):∃s:Finset M,s.card=j ∧ (∀p∈s,p∈A) ∧ ∀p∈s,∀q∈s,p≠q → B< |f p-f q|:=by
    induction j with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨s,num,all,sep⟩:=ih (Nat.le_of_succ_le below)
      obtain ⟨y,ya,far⟩:=extend s (by omega)
      have fresh:y∉s:=by intro hy;have b:=far y hy;rw [sub_self,abs_zero] at b;linarith
      refine ⟨insert y s,by rw [Finset.card_insert_of_notMem fresh,num],?_,?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl|old
        · exact ya
        · exact all _ old
      · intro p hp q hq ne
        rcases Finset.mem_insert.mp hp with rfl|old <;> rcases Finset.mem_insert.mp hq with rfl|other
        · exact (ne rfl).elim
        · exact far _ other
        · rw [abs_sub_comm];exact far _ old
        · exact sep _ old _ other ne
  exact build k le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_window_of_approximated_scalar_differences_forces_arbitrarily_many_pairwise_separated_material_labels
