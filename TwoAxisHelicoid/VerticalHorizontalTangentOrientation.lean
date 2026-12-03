module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace TwoAxisHelicoid
open Complex
open scoped ComplexConjugate RealInnerProductSpace

/-- In a true height coordinate the increasing imaginary direction
is a negative multiple of the horizontal quarter-rotated normal.
The two outward radial derivatives therefore give opposite signs for
that same physical tangent direction. -/
theorem vertical_horizontal_tangent_orientation {g : ℂ} (gn : g≠0) :
    let V := (conj (I/g)-I*g)/2
    let T := I*((2/(1+normSq g):ℝ):ℂ)*g
    ∃ k : ℝ, 0<k ∧ V= -(k • T) ∧ (conj ((-I)/g)-(-I)*g)/2=k • T := by
  intro V T
  let k := (1+normSq g)^2/(4*normSq g)
  have pos := Complex.normSq_pos.mpr gn
  have hn : (normSq g:ℂ)≠0 := ofReal_ne_zero.mpr pos.ne'
  have one : 1+(normSq g:ℂ)≠0 := by exact_mod_cast (show (1+normSq g:ℝ)≠0 by positivity)
  have recip : (conj g)⁻¹=g/(normSq g:ℂ) := by
    rw [←one_div]
    apply (div_eq_div_iff ((map_ne_zero conj).mpr gn) hn).mpr
    rw [one_mul,Complex.mul_conj]
  have plus : V= -(k • T) := by
    change (conj (I/g)-I*g)/2= -(k • (I*((2/(1+normSq g):ℝ):ℂ)*g))
    rw [map_div₀,conj_I,div_eq_mul_inv (-I),recip,Complex.real_smul]
    dsimp only [k]
    push_cast
    field_simp [hn,one]
    ring
  refine ⟨k,by dsimp [k]; positivity,plus,?_⟩
  have minus : (conj ((-I)/g)-(-I)*g)/2= -V := by
    simp only [V,neg_div,map_neg,neg_mul]
    ring
  rw [minus,plus,neg_neg]

theorem outward_radial_tangent_signs {P Q V W T S : ℂ} {k l : ℝ} (kp : 0<k) (lp : 0<l)
    (plus : V= -(k • T)) (minus : W=l • S)
    (p : 0 < inner ℝ P V) (q : 0 < inner ℝ Q W) :
    0 < inner ℝ (-P) T ∧ 0 < inner ℝ Q S := by
  rw [plus,inner_neg_right,real_inner_smul_right] at p
  rw [minus,real_inner_smul_right] at q
  rw [inner_neg_left]
  exact ⟨neg_pos.mpr (neg_of_mul_neg_right (neg_pos.mp p) kp.le),
    pos_of_mul_pos_right q lp.le⟩

end TwoAxisHelicoid
