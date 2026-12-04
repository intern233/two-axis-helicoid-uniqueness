import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology

def rankMass {ι:Type*} (A:Finset ι) (f:ι→ℤ) (y:ℤ):ℝ:=((A.filter (fun x=>f x=y)).card:ℝ)

theorem rankMass_nonneg {ι:Type*} (A:Finset ι) (f:ι→ℤ) (y:ℤ) : 0≤rankMass A f y:=by unfold rankMass;positivity

theorem rankMass_off {ι:Type*} (A:Finset ι) (f:ι→ℤ) {y:ℤ} (off:y∉A.image f):rankMass A f y=0:=by
  apply Nat.cast_eq_zero.mpr
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x mem eq
  exact off (Finset.mem_image.mpr ⟨x,mem,eq⟩)

theorem rankMass_sum {ι:Type*} (A:Finset ι) (f:ι→ℤ) (T:Finset ℤ) (inside:∀ x∈A,f x∈T) :
    ∑ y∈T,rankMass A f y=A.card := by
  unfold rankMass
  rw [←Nat.cast_sum]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise inside).symm

theorem rankMass_sqrt_coupling {ι:Type*} (A:Finset ι) (f g:ι→ℤ) :
    ∑' y:ℤ,(Real.sqrt (rankMass A f y)-Real.sqrt (rankMass A g y))^2≤
      2*((A.filter (fun x=>f x≠g x)).card:ℝ) := by
  classical
  let B:=A.filter fun x=>f x=g x
  let T:=A.image f∪A.image g
  have mf:∀ x∈A,f x∈T:=fun x hx=>Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have mg:∀ x∈A,g x∈T:=fun x hx=>Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have mb:∀ x∈B,f x∈T:=fun x hx=>mf x (Finset.mem_filter.mp hx).1
  have subF (y:ℤ):rankMass B f y≤rankMass A f y:=by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have subG (y:ℤ):rankMass B f y≤rankMass A g y:=by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨xb,hf⟩:=Finset.mem_filter.mp hx
    obtain ⟨xa,same⟩:=Finset.mem_filter.mp xb
    exact Finset.mem_filter.mpr ⟨xa,same.symm.trans hf⟩
  have estimate (y:ℤ):(Real.sqrt (rankMass A f y)-Real.sqrt (rankMass A g y))^2≤
        rankMass A f y+rankMass A g y-2*rankMass B f y:=by
    have p:=mul_le_mul (Real.sqrt_le_sqrt (subF y)) (Real.sqrt_le_sqrt (subG y))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [p,Real.sq_sqrt (rankMass_nonneg A f y),Real.sq_sqrt (rankMass_nonneg A g y),Real.sq_sqrt (rankMass_nonneg B f y)]
  rw [tsum_eq_sum (s:=T) (fun y off=>by
    have of:y∉A.image f:=fun h=>off (Finset.mem_union_left _ h)
    have og:y∉A.image g:=fun h=>off (Finset.mem_union_right _ h)
    simp [rankMass_off A f of,rankMass_off A g og])]
  calc
    _ ≤ ∑ y∈T,(rankMass A f y+rankMass A g y-2*rankMass B f y):=Finset.sum_le_sum (fun y _=>estimate y)
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,rankMass_sum A f T mf,rankMass_sum A g T mg,rankMass_sum B f T mb]
      have counts:=Finset.card_filter_add_card_filter_not (s:=A) (p:=fun x=>f x=g x)
      dsimp [B]
      have H:((A.filter (fun x=>f x=g x)).card:ℝ)+((A.filter (fun x=>f x≠g x)).card:ℝ)=A.card:=by exact_mod_cast counts
      linarith only [H]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rankMass_sqrt_coupling
