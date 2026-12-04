import TwoAxisHelicoid.PaperNormalizedRankAmplitudes
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology

def physicalWordRank {ι:Type*} [Fintype ι] {n:ℕ} (d:ι→ℤ) (k:ι→Fin (n+1)):ℤ:=∑ i,(k i:ℕ)*d i

def rotateWordCoordinate {ι:Type*} [DecidableEq ι] (n:ℕ) (i:ι) : Equiv.Perm (ι→Fin (n+1)) :=
  Equiv.piCongrRight fun j=>if j=i then finRotate (n+1) else Equiv.refl _

theorem physicalWordRank_rotate {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) (d:ι→ℤ)
    (k:ι→Fin (n+1)) (i:ι) (notLast:k i≠Fin.last n) :
    physicalWordRank d (rotateWordCoordinate n i k)=physicalWordRank d k+d i := by
  have lt:(k i).val<n:=by
    have hk: (k i).val≠n:=fun e=>notLast (Fin.ext e)
    have ub: (k i).val<n+1:=(k i).isLt
    omega
  have one:((rotateWordCoordinate n i k i):ℕ)=(k i).val+1:=by
    change ((if i=i then finRotate (n+1) else Equiv.refl _) (k i)).val=_
    simp [finRotate_of_lt lt]
  have other (j:ι) (h:j≠i):rotateWordCoordinate n i k j=k j:=by simp [rotateWordCoordinate,h]
  rw [add_comm (physicalWordRank d k) (d i)]
  apply eq_add_of_sub_eq
  unfold physicalWordRank
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · push_cast [one]
    ring
  · intro j _ hi;simp [other j hi]
  · simp

theorem wordBox_face_card {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) (i:ι) :
    Fintype.card (ι→Fin (n+1))=(n+1)*(Finset.univ.filter (fun k:ι→Fin (n+1)=>k i=Fin.last n)).card := by
  let R:Type _:=({j:ι // j≠i}→Fin (n+1))
  let E:(ι→Fin (n+1))≃Fin (n+1)×R:=Equiv.funSplitAt i _
  have cardface:(Finset.univ.filter (fun k:ι→Fin (n+1)=>k i=Fin.last n)).card=(Finset.univ:Finset R).card:=by
    apply Finset.card_bij (fun k _=>(E k).2)
    · intro _ _;apply Finset.mem_univ
    · intro k hk l hl same
      apply E.injective
      apply Prod.ext _ same
      exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
    · intro v _
      refine ⟨E.symm (Fin.last n,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · exact congrArg Prod.fst (E.apply_symm_apply (Fin.last n,v))
      · exact congrArg Prod.snd (E.apply_symm_apply (Fin.last n,v))
  rw [Fintype.card_congr E,Fintype.card_prod,Fintype.card_fin,cardface,Finset.card_univ]

/-- Uniform finite integer-rank amplitudes work for every number and size of
monodromy translations; no bound on those translations is required. -/
theorem physicalWordRank_folner {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) (d:ι→ℤ) (i:ι) :
    ∑' s:ℤ,(physicalRankAmplitude (physicalWordRank (n:=n) d) s-
       physicalRankAmplitude (physicalWordRank (n:=n) d) (s+d i))^2≤2/((n:ℝ)+1) := by
  let X:=ι→Fin (n+1)
  let f:X→ℤ:=physicalWordRank d
  let e:=rotateWordCoordinate n i
  let bad:=Finset.univ.filter fun x:X=>f (e x)≠f x+d i
  let face:=Finset.univ.filter fun x:X=>x i=Fin.last n
  have incl:bad⊆face:=by
    intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra off
    exact (Finset.mem_filter.mp hk).2 (physicalWordRank_rotate n d k i off)
  have q:(bad.card:ℝ)≤face.card:=by exact_mod_cast Finset.card_le_card incl
  have eq:(Fintype.card X:ℝ)=((n:ℝ)+1)*(face.card:ℝ):=by exact_mod_cast wordBox_face_card n i
  have xp:0<(Fintype.card X:ℝ):=by exact_mod_cast Fintype.card_pos
  apply (physicalRankAmplitude_shift_bound f e (d i)).trans
  change 2*(bad.card:ℝ)/(Fintype.card X:ℝ)≤2/((n:ℝ)+1)
  apply (div_le_div_iff₀ xp (by positivity)).mpr
  nlinarith only [eq,mul_nonneg (sub_nonneg.mpr q) (show 0≤(n:ℝ)+1 by positivity)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.wordBox_face_card
#print axioms TwoAxisHelicoid.Paper.physicalWordRank_folner
