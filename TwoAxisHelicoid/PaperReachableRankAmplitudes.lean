import TwoAxisHelicoid.PaperIntegerRankBox
import TwoAxisHelicoid.PaperMaterialWordSplitting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology

/-- A box parameter describes a word of bounded length independently of the
integer displacements later detected on a particular surface. -/
theorem exists_box_word {ι:Type*} [Fintype ι] (n:ℕ) (k:ι→Fin (n+1)) :
    ∃ w:List ι,w.length≤Fintype.card ι*n ∧ ∀d:ι→ℤ,(w.map d).sum=physicalWordRank d k := by
  classical
  have finite (T:Finset ι):∃ w:List ι,w.length=(∑ i∈T,(k i).val) ∧
      ∀d:ι→ℤ,(w.map d).sum=∑ i∈T,(k i:ℕ)*d i := by
    induction T using Finset.induction_on with
    | empty =>exact ⟨[],by simp,by simp⟩
    | @insert i T fresh ih =>
      obtain ⟨w,len,score⟩:=ih
      refine ⟨List.replicate (k i).val i++w,by simp [fresh,len],?_⟩
      intro d
      simp [fresh,score]
  obtain ⟨w,len,full⟩:=finite Finset.univ
  refine ⟨w,?_,full⟩
  rw [len]
  calc
    _ ≤ ∑ _i:ι,n :=Finset.sum_le_sum fun i _=>Nat.le_of_lt_succ (k i).isLt
    _ = _ :=by simp

theorem physicalRankAmplitude_supported_on_words {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) (D:ι→ℤ) (s:ℤ)
    (active:physicalRankAmplitude (physicalWordRank (n:=n) D) s≠0):
    s∈integerWordWindow D (Fintype.card ι*n) := by
  classical
  let f:(ι→Fin (n+1))→ℤ:=physicalWordRank D
  change physicalRankAmplitude f s≠0 at active
  have mem:s∈Finset.univ.image f:=by
    by_contra off
    exact active (by simp [physicalRankAmplitude,show rankMass Finset.univ f s=0 from rankMass_off _ _ off])
  obtain ⟨k,_,value⟩:=Finset.mem_image.mp mem
  obtain ⟨w,len,score⟩:=exists_box_word n k
  exact ⟨w,len,(score D).trans value⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_box_word
#print axioms TwoAxisHelicoid.Paper.physicalRankAmplitude_supported_on_words
