import TwoAxisHelicoid.PaperOriginalSpinFamilyDeformation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Finset
open scoped BigOperators

variable {T : Type*} [DecidableEq T]

/-- Character on even subsets of the finite branch values of a double
cover. The last branch value is the marked point over infinity. -/
def spinBranchCharacter (D A : Finset T) : ℝ := (-1:ℝ)^(A.card/2+(A∩D).card)

theorem spinBranchCharacter_sum (S D : Finset T) (sub : D⊆S) :
    ∑ A ∈ S.powerset.filter (fun A=>Even A.card),spinBranchCharacter D A =
      (((1-I:ℂ)^D.card)*((1+I:ℂ)^(S.card-D.card))).re := by
  classical
  let v := fun i : T=>if i∈D then (-I) else I
  have filters (A : Finset T) : A.filter (fun i=>i∈D)=A∩D := by ext i; simp
  have negs (A : Finset T) : (∏ i∈A,v i)=I^A.card*(-1:ℂ)^(A∩D).card := by
    have vals (i : T) : v i=I*(if i∈D then (-1:ℂ) else 1) := by by_cases h : i∈D <;> simp [v,h]
    simp only [vals,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_ite,filters,one_pow,mul_one]
  have mono (A : Finset T) : (∏ i∈A,v i).re = if Even A.card then spinBranchCharacter D A else 0 := by
    rw [negs]
    by_cases ev : Even A.card
    · obtain ⟨k,hk⟩ := ev
      have eq : A.card=2*k := by omega
      have real : I^A.card=((-1:ℝ)^k:ℝ) := by rw [eq,pow_mul,I_sq]; norm_cast
      rw [real,show (-1:ℂ)^(A∩D).card=(((-1:ℝ)^(A∩D).card:ℝ):ℂ) by norm_cast,←Complex.ofReal_mul,Complex.ofReal_re,ite_eq_left ⟨k,hk⟩]
      rw [spinBranchCharacter,pow_add,show A.card/2=k by omega]
    · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp ev
      have eq : A.card=2*k+1 := by omega
      rw [eq,pow_succ,pow_mul,I_sq]
      rw [show (-1:ℂ)^k=(((-1:ℝ)^k:ℝ):ℂ) by norm_cast,
        show (-1:ℂ)^(A∩D).card=(((-1:ℝ)^(A∩D).card:ℝ):ℂ) by norm_cast]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero]
      rw [←eq,ite_eq_right ev]
  have sum : (∏ i∈S,(1+v i)).re=∑ A∈S.powerset.filter (fun A=>Even A.card),spinBranchCharacter D A := by
    rw [Finset.prod_one_add,Complex.re_sum,Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _=>mono A
  have same (i : T) : 1+v i=if i∈D then (1-I:ℂ) else 1+I := by by_cases h : i∈D <;> simp [v,h,sub_eq_add_neg]
  have outside : S.filter (fun i=>i∉D)=S\D := by ext; simp
  have inside : S∩D=D := Finset.inter_eq_right.mpr sub
  rw [←sum]
  simp only [same,Finset.prod_ite,filters,outside,inside,Finset.prod_const,Finset.card_sdiff_of_subset sub]

private theorem branch_odd_power (n : ℕ) :
    ((1+I:ℂ)^(2*n+1)).re=(2:ℝ)^n*(-1:ℝ)^((n+1)/2) := by
  have four : (1+I:ℂ)^4=(-4:ℂ) := by apply Complex.ext <;> norm_num [pow_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [pow_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  | more n ih _ =>
    rw [show 2*(n+2)+1=2*n+1+4 by omega,pow_add,four]
    have real : (-4:ℂ)=((-4:ℝ):ℂ) := by norm_num
    rw [real,Complex.re_mul_ofReal,ih,show (n+2+1)/2=(n+1)/2+1 by omega,pow_add,pow_succ]
    ring

/-- Exact normalized Gauss-sum sign in every genus. The exponent on the
right is the number of polynomial sections in the corresponding branch
divisor model. -/
theorem spinBranchModel_normalized_gauss_sum (S D : Finset T) (g : ℕ)
    (branches : S.card=2*g+1) (sub : D⊆S) (size : D.card≤g) :
    ∑ A ∈ S.powerset.filter (fun A=>Even A.card),spinBranchCharacter D A =
      (2:ℝ)^g*(-1:ℝ)^((g+1-D.card)/2) := by
  rw [spinBranchCharacter_sum S D sub]
  let k := g-D.card
  have decomp : g=D.card+k := by dsimp [k]; omega
  have exponent : S.card-D.card=D.card+(2*k+1) := by omega
  have pair : (1-I:ℂ)*(1+I)=2 := by apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  rw [exponent,pow_add,←mul_assoc,←mul_pow,pair]
  have scalar : (2:ℂ)^D.card=(((2:ℝ)^D.card:ℝ):ℂ) := by norm_cast
  rw [scalar,Complex.re_ofReal_mul,branch_odd_power,show (g+1-D.card)/2=(k+1)/2 by omega]
  rw [decomp,pow_add]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchCharacter_sum
#print axioms TwoAxisHelicoid.Paper.spinBranchModel_normalized_gauss_sum

