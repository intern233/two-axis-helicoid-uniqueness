import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Real Complex Set Metric

def circleChordHeight (a b θ : ℝ) : ℝ :=
  Real.cos (θ-(a+b)/2)-Real.cos ((b-a)/2)

theorem circle_chord_height_factor (a b θ : ℝ) :
    circleChordHeight a b θ=
      -2*Real.sin ((θ-a)/2)*Real.sin ((θ-b)/2) := by
  unfold circleChordHeight
  rw [Real.cos_sub_cos]
  congr 2 <;> congr 1 <;> ring

theorem circle_chord_height_nonnegative {a b θ : ℝ}
    (width : b<a+2*Real.pi) (inside : θ∈Icc a b) :
    0≤circleChordHeight a b θ := by
  rw [circle_chord_height_factor]
  have first : 0≤Real.sin ((θ-a)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [inside.1]) (by linarith [inside.2])
  have second : Real.sin ((θ-b)/2)≤0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [inside.2]) (by linarith [inside.1])
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) first) second

theorem circle_chord_height_positive {a b θ : ℝ}
    (width : b<a+2*Real.pi) (inside : θ∈Ioo a b) :
    0<circleChordHeight a b θ := by
  rw [circle_chord_height_factor]
  have first : 0<Real.sin ((θ-a)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [inside.1]) (by linarith [inside.2])
  have second : Real.sin ((θ-b)/2)<0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [inside.2]) (by linarith [inside.1])
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) first) second

theorem circle_chord_height_nonpositive {a b θ : ℝ}
    (ordered : a<b) (inside : θ∈Icc b (a+2*Real.pi)) :
    circleChordHeight a b θ≤0 := by
  rw [circle_chord_height_factor]
  have first : 0≤Real.sin ((θ-a)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [inside.1]) (by linarith [inside.2])
  have second : 0≤Real.sin ((θ-b)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [inside.1]) (by linarith [inside.2])
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) first) second

theorem circle_chord_height_negative {a b θ : ℝ}
    (ordered : a<b) (inside : θ∈Ioo b (a+2*Real.pi)) :
    circleChordHeight a b θ<0 := by
  rw [circle_chord_height_factor]
  have first : 0<Real.sin ((θ-a)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [inside.1]) (by linarith [inside.2])
  have second : 0<Real.sin ((θ-b)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [inside.1]) (by linarith [inside.2])
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) first) second

def circleChordLinear (a b : ℝ) : ℂ →L[ℝ] ℝ :=
  Real.cos ((a+b)/2) • Complex.reCLM+Real.sin ((a+b)/2) • Complex.imCLM

theorem circle_chord_linear_circle (a b θ : ℝ) :
    circleChordLinear a b (circleMap 0 1 θ)-Real.cos ((b-a)/2)=
      circleChordHeight a b θ := by
  simp only [circleChordLinear,circleChordHeight,_root_.add_apply,
    _root_.smul_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  simp [circleMap,Complex.exp_re,Complex.exp_im,Real.cos_sub,mul_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.circle_chord_height_positive
#print axioms TwoAxisHelicoid.circle_chord_linear_circle
