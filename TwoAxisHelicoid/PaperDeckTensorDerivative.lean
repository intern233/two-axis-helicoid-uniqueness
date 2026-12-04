import TwoAxisHelicoid.PaperAbelianDeckTensor
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

def deckTensorPartial {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) (x:ι→ℝ) (k:ι→ℤ) (i:ι) : ℝ :=
  (∏ j∈Finset.univ.erase i,deckWindowWeight n (x j+k j))*deriv (deckWindowWeight n) (x i+k i)

/-- Partial derivatives in different puncture coordinates use the same
one-dimensional energy constant, independently of the number of punctures. -/
theorem deckTensorPartial_dirichlet : ∃ C:ℝ,0≤C ∧
    ∀ {ι:Type} [Fintype ι] [DecidableEq ι] (n:ℕ) [NeZero n] (x:ι→ℝ) (i:ι),
      ∑' k:ι→ℤ,(deckTensorPartial n x k i)^2 ≤ C/(n:ℝ)^2 := by
  obtain ⟨C,C0,energy⟩:=deckWindowWeight_integer_dirichlet
  refine ⟨C,C0,?_⟩
  intro ι fi de n nn x i
  let f:=fun (j:ι) (t:ℝ)=>if j=i then deriv (deckWindowWeight n) t else deckWindowWeight n t
  have cmp (j:ι) : HasCompactSupport (f j) := by
    by_cases h:j=i
    · simpa [f,h] using (deckWindowWeight_compact n).deriv
    · simpa [f,h] using deckWindowWeight_compact n
  have eq (k:ι→ℤ) : (deckTensorPartial n x k i)^2=∏ j,(f j (x j+k j))^2 := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i) |>.symm]
    have erase : (∏ j∈Finset.univ.erase i,(f j (x j+k j))^2)=
      ∏ j∈Finset.univ.erase i,(deckWindowWeight n (x j+k j))^2 := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [f,(Finset.mem_erase.mp hj).1]
    rw [erase,Finset.prod_pow]
    simp [deckTensorPartial,f,mul_pow]
  simp_rw [eq]
  rw [finite_deck_tensor_tsum (fun j k=>(f j (x j+k))^2) (fun j=>
    finite_support_on_integer_fiber ((cmp j).comp_left (g:=fun t:ℝ=>t^2) (by norm_num)) (x j))]
  rw [Finset.prod_eq_single i]
  · simpa [f] using energy n (x i)
  · intro j _ h
    simp [f,h,deckWindowWeight_integer_partition]
  · simp

/-- The derivative here is that of the actual product weight along the path,
including zero factors and changes of logarithm chart. -/
theorem deckTensorWeight_hasDerivAt {ι:Type*} [Fintype ι] [DecidableEq ι]
    (n:ℕ) (q:ℝ→ι→ℝ) (v:ι→ℝ) (t:ℝ) (h:∀ i,HasDerivAt (fun s=>q s i) (v i) t) (k:ι→ℤ) :
    HasDerivAt (fun s=>deckTensorWeight n (q s) k) (∑ i,deckTensorPartial n (q t) k i*v i) t := by
  have each (i:ι):HasDerivAt (fun s=>deckWindowWeight n (q s i+k i))
      (deriv (deckWindowWeight n) (q t i+k i)*v i) t := by
    have hw:HasDerivAt (deckWindowWeight n) (deriv (deckWindowWeight n) (q t i+k i)) (q t i+k i):=
      (deckWindowWeight_hasDerivAt n _).differentiableAt.hasDerivAt
    exact hw.comp t ((h i).add_const (k i:ℝ))
  simpa only [deckTensorWeight,deckTensorPartial,smul_eq_mul,mul_assoc] using
    (HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _=>each i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckTensorPartial_dirichlet
#print axioms TwoAxisHelicoid.Paper.deckTensorWeight_hasDerivAt
