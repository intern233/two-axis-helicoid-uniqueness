import TwoAxisHelicoid.PaperDeckPartitionBump
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

theorem compact_real_translate_summable {f:ℝ→ℝ} (compact:HasCompactSupport f) (x:ℝ) :
    Summable (fun k:ℤ=>f (x+k)) := by
  classical
  obtain ⟨B,bound⟩:=compact.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨N,large⟩:=exists_nat_gt (B+|x|+1)
  let F:=Finset.Icc (-(N:ℤ)) (N:ℤ)
  apply summable_of_ne_finset_zero (s:=F)
  intro k off
  by_contra nz
  have h:=mem_closedBall_zero_iff.mp (bound (subset_tsupport _ nz))
  rw [Real.norm_eq_abs] at h
  have hd:=abs_le.mp h
  have low:-(N:ℝ)≤(k:ℝ):=by linarith only [hd.1,large,le_abs_self x]
  have high:(k:ℝ)≤N:=by linarith only [hd.2,large,neg_le_abs x]
  apply off
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast low,by exact_mod_cast high⟩

/-- Finite residue decomposition of a widened deck sum, with the original
log coordinate still varying continuously. -/
theorem rescaled_integer_deck_sum {f:ℝ→ℝ} (nonneg:∀ x,0≤f x)
    (summ:∀ x:ℝ,Summable (fun k:ℤ=>f (x+k))) (n:ℕ) [NeZero n] (x:ℝ) :
    ∑' k:ℤ,f ((x+k)/n)=∑ i:Fin n,∑' k:ℤ,f ((x+i)/n+k) := by
  let E:ℤ≃Fin n×ℤ:=(Int.divModEquiv n).trans (Equiv.prodComm _ _)
  let G:=fun p:Fin n×ℤ=>f ((x+p.1)/n+p.2)
  have good:Summable G:=(summable_prod_of_nonneg (fun (p:Fin n×ℤ)=>nonneg ((x+(p.1:ℕ))/n+(p.2:ℤ)))).mpr
    ⟨fun i=>summ ((x+i)/n),Summable.of_finite⟩
  have n0:(n:ℝ)≠0:=by exact_mod_cast (NeZero.ne n)
  have eq (p:Fin n×ℤ):f ((x+(E.symm p:ℤ))/n)=G p := by
    change f ((x+((p.2*(n:ℤ)+(p.1:ℕ):ℤ):ℝ))/n)=f ((x+(p.1:ℕ))/n+p.2)
    congr 1
    push_cast
    field_simp
    ring
  rw [←E.symm.tsum_eq (fun k:ℤ=>f ((x+k)/n))]
  simp_rw [eq]
  rw [good.tsum_prod,tsum_fintype]

/-- Every positive window size gives compact smooth weights with
an exact squared partition on every deck fiber. -/
def deckWindowWeight (n:ℕ) (x:ℝ):ℝ:=deckSquareBump (x/n)/Real.sqrt n

theorem deckWindowWeight_integer_partition (n:ℕ) [NeZero n] (x:ℝ) :
    ∑' k:ℤ,(deckWindowWeight n (x+k))^2=1 := by
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsq : HasCompactSupport (fun x:ℝ=>deckSquareBump x ^2):=
    by
      apply HasCompactSupport.intro (isCompact_Icc (α:=ℝ) (a:= -1) (b:=1))
      intro t ht
      have h:t≤ -1 ∨ 1≤t:=by
        by_contra! bad
        exact ht ⟨bad.1.le,bad.2.le⟩
      simp [deckSquareBump_outside h]
  have sq (k:ℤ) : deckWindowWeight n (x+k)^2=(1/(n:ℝ))*(deckSquareBump ((x+k)/n))^2 := by
    rw [deckWindowWeight,div_pow,Real.sq_sqrt np.le];ring
  simp_rw [sq]
  rw [tsum_mul_left,rescaled_integer_deck_sum (fun t=>sq_nonneg (deckSquareBump t)) (compact_real_translate_summable hsq)]
  simp only [deckSquareBump_integer_partition,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rescaled_integer_deck_sum
#print axioms TwoAxisHelicoid.Paper.deckWindowWeight_integer_partition
