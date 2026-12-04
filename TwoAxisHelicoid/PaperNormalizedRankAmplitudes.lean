import TwoAxisHelicoid.PaperIntegerRankCoupling
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology

def physicalRankAmplitude {X:Type*} [Fintype X] (f:X→ℤ) (s:ℤ):ℝ:=
  Real.sqrt (rankMass Finset.univ f s)/Real.sqrt (Fintype.card X)

theorem physicalRankAmplitude_unit {X:Type*} [Fintype X] [Nonempty X] (f:X→ℤ) :
    ∑' s:ℤ,physicalRankAmplitude f s^2=1:=by
  classical
  let T:=Finset.univ.image f
  have h (s:ℤ):physicalRankAmplitude f s^2=rankMass Finset.univ f s/(Fintype.card X:ℝ):=by
    rw [physicalRankAmplitude,div_pow,Real.sq_sqrt (rankMass_nonneg _ _ _),Real.sq_sqrt (by positivity)]
  simp_rw [h]
  rw [tsum_eq_sum (s:=T) (fun k off=>by simp [rankMass_off Finset.univ f off]),←Finset.sum_div]
  rw [rankMass_sum Finset.univ f T (fun k _=>Finset.mem_image_of_mem _ (Finset.mem_univ k))]
  simp [Fintype.card_ne_zero]

theorem rankMass_relabel {X:Type*} [Fintype X] (f:X→ℤ) (e:Equiv.Perm X) (d y:ℤ):
    rankMass Finset.univ (fun x=>f (e x)-d) y=rankMass Finset.univ f (y+d):=by
  classical
  unfold rankMass
  apply Nat.cast_inj.mpr
  apply Finset.card_bij (fun x _=>e x)
  · intro x hx
    have hy: f (e x)-d=y:=(Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  · intro x _ u _ equal
    exact e.injective equal
  · intro x hx
    have hy:f x=y+d:=(Finset.mem_filter.mp hx).2
    refine ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply _⟩
    change f (e (e.symm x))-d=y
    rw [e.apply_symm_apply,hy];omega

/-- Translation in the physical rank labels can identify many different
words. The energy bound depends only on the fraction on which a permutation
of the word parameters fails to implement that translation. -/
theorem physicalRankAmplitude_shift_bound {X:Type*} [Fintype X] [Nonempty X] (f:X→ℤ) (e:Equiv.Perm X) (d:ℤ) :
    ∑' s:ℤ,(physicalRankAmplitude f s-physicalRankAmplitude f (s+d))^2≤
      2*((Finset.univ.filter (fun x=>f (e x)≠f x+d)).card:ℝ)/(Fintype.card X:ℝ) := by
  classical
  let g:=fun x=>f (e x)-d
  let A:Finset X:=Finset.univ
  have W (s:ℤ):(physicalRankAmplitude f s-physicalRankAmplitude f (s+d))^2=
      (√(rankMass A f s)-√(rankMass A g s))^2/(Fintype.card X:ℝ):=by
    rw [physicalRankAmplitude,physicalRankAmplitude,←sub_div,div_pow,Real.sq_sqrt (by positivity)]
    rw [show rankMass A g s=rankMass A f (s+d) from rankMass_relabel f e d s]
  simp_rw [W]
  rw [tsum_div_const]
  have equal:A.filter (fun x=>f x≠g x)=Finset.univ.filter (fun x=>f (e x)≠f x+d):=by
    ext x
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,g]
    omega
  rw [←equal]
  exact div_le_div_of_nonneg_right (rankMass_sqrt_coupling A f g) (by positivity)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physicalRankAmplitude_unit
#print axioms TwoAxisHelicoid.Paper.physicalRankAmplitude_shift_bound
