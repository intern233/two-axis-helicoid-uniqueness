import TwoAxisHelicoid.PaperStereographicGauss
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set

/-- Avoiding a fixed cap about either pole bounds the log stereographic
radius in the corresponding direction. Horizontal normal points are allowed. -/
theorem log_gauss_bound_off_single_cap {τ : ℝ} (tau : τ<1) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : E3, ‖n‖=1 → stereoGauss n≠0 →
      (-τ≤n 2 → -B≤Real.log ‖stereoGauss n‖) ∧
      (n 2≤τ → -B≤ -Real.log ‖stereoGauss n‖) := by
  let a := min 1 ((1-τ)/(2+|τ|))
  have den : 0<2+|τ| := by positivity
  have ap : 0<a := lt_min zero_lt_one (div_pos (sub_pos.mpr tau) den)
  have small (x : ℝ) (xp : 0<x) (cap : -τ≤(x^2-1)/(1+x^2)) : a≤x := by
    have c := (le_div_iff₀ (by positivity : 0<1+x^2)).mp cap
    have r : (1-τ)/(2+|τ|)≤x^2 := by
      apply (div_le_iff₀ den).mpr
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self τ) (sq_nonneg x),sq_nonneg x]
    have m : a≤x^2 := (min_le_right _ _).trans r
    by_contra! lo
    have u : x≤1 := lo.le.trans (min_le_left _ _)
    have sq : x^2≤x := by nlinarith [mul_nonneg xp.le (sub_nonneg.mpr u)]
    exact lo.not_ge (m.trans sq)
  refine ⟨|Real.log a|,abs_nonneg _,?_⟩
  intro n unit nz
  let x := ‖stereoGauss n‖
  have xp : 0<x := norm_pos_iff.mpr nz
  have np : n≠e3 := by intro e; apply nz; simp [e,stereoGauss,e3]
  have eqn := congrArg (fun z:E3 => z 2) (inverseStereoGauss_stereoGauss unit np)
  change (x^2+1)⁻¹*(x^2-1)=n 2 at eqn
  have val : (x^2-1)/(1+x^2)=n 2 := by simpa only [div_eq_mul_inv,mul_comm,add_comm] using eqn
  have sign (y : ℝ) (yp : 0<y) (s : -τ≤(y^2-1)/(1+y^2)) : -|Real.log a|≤Real.log y :=
    (neg_abs_le _).trans (Real.log_le_log ap (small y yp s))
  constructor
  · intro inc
    exact sign x xp (val ▸ inc)
  · intro inc
    have inv : (x⁻¹^2-1)/(1+x⁻¹^2) = -((x^2-1)/(1+x^2)) := by
      field_simp [xp.ne']
      ring
    have lo := sign x⁻¹ (inv_pos.mpr xp) (by rw [inv,val]; exact neg_le_neg inc)
    simpa only [Real.log_inv] using lo

end TwoAxisHelicoid.Paper
