import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite algebra behind Definition 8.1(5), in arbitrary dimension.
The geometric construction of the spin quadratic refinement and its
identification with the intersection form remain separate obligations. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped BigOperators
set_option maxHeartbeats 1600000

def quadraticModTwoSign (a : ZMod 2) : ℝ := (-1:ℝ)^a.val

theorem quadraticModTwoSign_add (a b : ZMod 2) :
    quadraticModTwoSign (a+b)=quadraticModTwoSign a*quadraticModTwoSign b := by
  fin_cases a <;> fin_cases b
  · change (-1 : ℝ) ^ (0 : ℕ) = (-1 : ℝ) ^ (0 : ℕ) * (-1 : ℝ) ^ (0 : ℕ); norm_num
  · change (-1 : ℝ) ^ (1 : ℕ) = (-1 : ℝ) ^ (0 : ℕ) * (-1 : ℝ) ^ (1 : ℕ); norm_num
  · change (-1 : ℝ) ^ (1 : ℕ) = (-1 : ℝ) ^ (1 : ℕ) * (-1 : ℝ) ^ (0 : ℕ); norm_num
  · change (-1 : ℝ) ^ (0 : ℕ) = (-1 : ℝ) ^ (1 : ℕ) * (-1 : ℝ) ^ (1 : ℕ); norm_num

theorem quadraticModTwoSign_sq (a : ZMod 2) : quadraticModTwoSign a^2=1 := by
  fin_cases a
  · change ((-1 : ℝ) ^ (0 : ℕ)) ^ 2 = 1; norm_num
  · change ((-1 : ℝ) ^ (1 : ℕ)) ^ 2 = 1; norm_num

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem nonzero_modTwo_character_sum (χ : V →+ ZMod 2) (hne : χ≠0) :
    ∑ x : V,quadraticModTwoSign (χ x)=0 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a,χ a≠0 := by
    by_contra h
    apply hne
    ext a
    exact not_ne_iff.mp (fun ha=>h ⟨a,ha⟩)
  have sign:quadraticModTwoSign (χ a)= -1 := by
    generalize h:χ a=b at *
    fin_cases b
    · exact absurd rfl ha
    · change (-1 : ℝ) ^ (1 : ℕ) = -1; norm_num
  have eq:(∑ x : V,quadraticModTwoSign (χ x))=
      quadraticModTwoSign (χ a)*(∑ x : V,quadraticModTwoSign (χ x)) := by
    calc
      _=∑ x : V,quadraticModTwoSign (χ (a+x)):=
        (Equiv.sum_comp (Equiv.addLeft a) (fun x=>quadraticModTwoSign (χ x))).symm
      _=_:=by simp_rw [map_add,quadraticModTwoSign_add];rw [Finset.mul_sum]
  rw [sign] at eq
  linarith

/-- Orthogonality of finite characters gives the full Gauss-sum square,
without choosing a basis or restricting the dimension to two. -/
theorem finite_quadratic_gauss_sum_square
    (q : V → ZMod 2) (B : V →+ V →+ ZMod 2) (q0 : q 0=0)
    (polar : ∀ x y,q (x+y)=q x+q y+B x y)
    (nondegenerate : ∀ x : V,x≠0 → B x≠0) :
    (∑ x : V,quadraticModTwoSign (q x))^2=Fintype.card V := by
  classical
  calc
    _=∑ y : V,∑ x : V,quadraticModTwoSign (q x)*quadraticModTwoSign (q y):=by
      rw [pow_two,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
    _=∑ y : V,∑ x : V,quadraticModTwoSign (q (x+y))*quadraticModTwoSign (q y):=by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y)
        (fun x=>quadraticModTwoSign (q x)*quadraticModTwoSign (q y))).symm
    _=∑ x : V,∑ y : V,quadraticModTwoSign (q x)*quadraticModTwoSign (B x y):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [polar,quadraticModTwoSign_add,quadraticModTwoSign_add]
      have h:=quadraticModTwoSign_sq (q y)
      calc
        _=quadraticModTwoSign (q x)*quadraticModTwoSign (B x y)*quadraticModTwoSign (q y)^2:=by ring
        _=_:=by rw [h,mul_one]
    _=∑ x : V,quadraticModTwoSign (q x)*(∑ y : V,quadraticModTwoSign (B x y)):=by
      simp_rw [Finset.mul_sum]
    _=quadraticModTwoSign (q 0)*(∑ y : V,quadraticModTwoSign (B 0 y)):=by
      apply Finset.sum_eq_single 0
      · intro x _ hx
        rw [nonzero_modTwo_character_sum (B x) (nondegenerate x hx),mul_zero]
      · simp
    _=Fintype.card V:=by simp [q0,quadraticModTwoSign]

/-- The literal normalized sum in Definition 8.1(5) is a sign for every
finite nondegenerate quadratic refinement, in any dimension. -/
theorem finite_quadratic_normalized_gauss_sum_sign
    (q : V → ZMod 2) (B : V →+ V →+ ZMod 2) (q0 : q 0=0)
    (polar : ∀ x y,q (x+y)=q x+q y+B x y)
    (nondegenerate : ∀ x : V,x≠0 → B x≠0) :
    (Real.sqrt (Fintype.card V))⁻¹*(∑ x : V,(-1:ℝ)^(q x).val)=1 ∨
    (Real.sqrt (Fintype.card V))⁻¹*(∑ x : V,(-1:ℝ)^(q x).val)= -1 := by
  have pos:(0:ℝ)<Fintype.card V:=by exact_mod_cast Fintype.card_pos
  have nz:Real.sqrt (Fintype.card V)≠0:=ne_of_gt (Real.sqrt_pos.mpr pos)
  have eq:(∑ x : V,(-1:ℝ)^(q x).val)^2=(Real.sqrt (Fintype.card V))^2:=
    (finite_quadratic_gauss_sum_square q B q0 polar nondegenerate).trans (Real.sq_sqrt pos.le).symm
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp eq with h | h
  · left
    rw [h,inv_mul_cancel₀ nz]
  · right
    rw [h,mul_neg,inv_mul_cancel₀ nz]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_quadratic_gauss_sum_square
#print axioms TwoAxisHelicoid.Paper.finite_quadratic_normalized_gauss_sum_sign
