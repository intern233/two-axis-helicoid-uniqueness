import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace TwoAxisHelicoid

noncomputable def catenoidImplicit (a : ℝ) (P : Fin 3 → ℝ) : ℝ :=
  (P 0)^2+(P 1)^2-a^2*Real.cosh (P 2/a)^2

/-- Four parameter values already rule out a quadratic squared radius
equal to the squared catenoid profile along a line of changing height. -/
theorem affine_squared_radius_not_cosh_squared (u v p q : ℝ) :
    ¬∀ t : ℝ, (u+t*p)^2+(v+t*q)^2=Real.cosh t^2 := by
  intro all
  have h0 := all 0
  have h1 := all 1
  have hm := all (-1)
  have h2 := all 2
  simp only [zero_mul,add_zero,Real.cosh_zero,one_pow] at h0
  simp only [one_mul] at h1
  simp only [neg_one_mul,Real.cosh_neg] at hm
  have identity : Real.cosh 2^2-4*Real.cosh 1^2+3=0 := by
    linear_combination 3*h1+hm-3*h0-h2
  have double : Real.cosh 2=2*Real.cosh 1^2-1 := by
    have h := Real.cosh_two_mul (1:ℝ)
    have s := Real.cosh_sq_sub_sinh_sq (1:ℝ)
    norm_num only [mul_one] at h
    linarith
  rw [double] at identity
  have flat : (Real.cosh 1^2-1)^2=0 := by nlinarith [identity]
  have square : Real.cosh 1^2=1 := sub_eq_zero.mp (sq_eq_zero_iff.mp flat)
  have strict : 0<Real.sinh 1 := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
  nlinarith [Real.cosh_sq_sub_sinh_sq (1:ℝ),sq_pos_of_pos strict]

/-- The actual implicit catenoid of nonzero scale contains no complete
nonconstant affine line in any direction. -/
theorem catenoid_affine_line_direction_eq_zero {a : ℝ} (nonzero : a≠0)
    {P V : Fin 3 → ℝ} (line : ∀ t : ℝ, catenoidImplicit a (P+t • V)=0) : V=0 := by
  have equation (t : ℝ) : (P 0+t*V 0)^2+(P 1+t*V 1)^2=
      a^2*Real.cosh ((P 2+t*V 2)/a)^2 := by
    exact sub_eq_zero.mp (line t)
  by_cases vertical : V 2=0
  · have h0 := equation 0
    have h1 := equation 1
    have hm := equation (-1)
    simp only [vertical,mul_zero,add_zero,zero_mul] at h0 h1 hm
    have square : (V 0)^2+(V 1)^2=0 := by
      nlinarith [h0,h1,hm]
    have first : V 0=0 := by nlinarith [sq_nonneg (V 1)]
    have second : V 1=0 := by nlinarith [sq_nonneg (V 0)]
    funext j
    fin_cases j
    · exact first
    · exact second
    · exact vertical
  · exfalso
    let u := (P 0-(P 2/V 2)*V 0)/a
    let v := (P 1-(P 2/V 2)*V 1)/a
    let p := V 0/V 2
    let q := V 1/V 2
    apply affine_squared_radius_not_cosh_squared u v p q
    intro t
    have h := equation ((a*t-P 2)/V 2)
    have height : (P 2+((a*t-P 2)/V 2)*V 2)/a=t := by
      field_simp [vertical,nonzero]
      ring
    have first : P 0+((a*t-P 2)/V 2)*V 0=a*(u+t*p) := by
      dsimp [u,p]
      field_simp [vertical,nonzero]
      ring
    have second : P 1+((a*t-P 2)/V 2)*V 1=a*(v+t*q) := by
      dsimp [v,q]
      field_simp [vertical,nonzero]
      ring
    rw [height,first,second,mul_pow,mul_pow,←mul_add] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 nonzero) h

end TwoAxisHelicoid

-- Transitive axiom dependencies are checked in the unified progress audit.
