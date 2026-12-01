import TwoAxisHelicoid.LeftComparisonChord
import TwoAxisHelicoid.LeftRootParameters

/-!
# Definition-Proposition 10.13 for an independent abscissa

The final paper permits every `t > 0` and `0 < a < 1`, before imposing the
vertical equation.  The previous comparison period specialized `a` to
`verticalA t`.  This file carries out the primitive and contour calculation
with `a` free; no vertical-root hypothesis is used.
-/

namespace TwoAxisHelicoid
open Complex Set Metric MeasureTheory
open scoped Interval
set_option maxHeartbeats 800000

noncomputable def paperComparisonFunction (t a : ℝ) (w : ℂ) : ℂ :=
  I*t*dualProductMainTerm t a w

noncomputable def paperComparisonPeriod (t a : ℝ) : ℝ :=
  -(∫ y : ℝ in (-(1/(2*t)))..(1/(2*t)), I*paperComparisonFunction t a (leftPathW y)).re

private theorem chord_hyperbolic (t : ℝ) :
    leftChordH (leftNome t) = (Real.cosh (leftKappa0 t))⁻¹ ∧
      leftChordK (leftNome t) = Real.tanh (leftKappa0 t) := by
  have hq := leftNome_pos t
  have heq : leftNome t = Real.exp (-leftKappa0 t) := by
    unfold leftNome leftKappa0
    congr 1
    ring
  have hi : Real.exp (leftKappa0 t) = (leftNome t)⁻¹ := by
    rw [heq, Real.exp_neg, inv_inv]
  have hs : (leftNome t)⁻¹ + leftNome t ≠ 0 := (add_pos (inv_pos.mpr hq) hq).ne'
  have hd : 1 + (leftNome t)^2 ≠ 0 := by positivity
  rw [Real.cosh_eq, Real.tanh_eq, hi, ← heq,
    leftChordH, leftChordK]
  constructor <;> field_simp [hq.ne', hs, hd]

theorem paper_dual_beta_eq {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Real.exp (-dualProductKappa t a) = (leftNome t)^2/dualProductR t a := by
  unfold dualProductKappa leftNome dualProductR
  rw [← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  field_simp [ht.ne']
  ring

/-- Identification with the literal comparison integrand `A₀` in the final
paper. Here `beta = q²/rho`, exactly as in Definition-Proposition 10.1. -/
theorem paperComparisonFunction_literal {t : ℝ} (ht : 0 < t) (a : ℝ) {w : ℂ}
    (hx : jacobiExp w ≠ 1) :
    paperComparisonFunction t a w =
      (I*(Real.pi : ℂ)^2/((t : ℂ)*(((leftNome t)^2/dualProductR t a : ℝ) : ℂ)))*
        ((jacobiExp w)^2/(1-jacobiExp w)^2)*
        Complex.exp (2*(dualProductKappa t a : ℂ)*jacobiExp w/(1-jacobiExp w)) := by
  have he : (dualProductKappa t a : ℂ)*(-1+2/(1-jacobiExp w)) =
      (dualProductKappa t a : ℂ)+
        2*(dualProductKappa t a : ℂ)*jacobiExp w/(1-jacobiExp w) := by
    field_simp [sub_ne_zero.mpr hx.symm]
    ring
  have hExp : Complex.exp (dualProductKappa t a : ℂ) =
      ((Real.exp (-dualProductKappa t a) : ℝ) : ℂ)⁻¹ := by
    rw [Real.exp_neg, Complex.ofReal_inv, inv_inv, Complex.ofReal_exp]
  rw [← paper_dual_beta_eq ht a]
  unfold paperComparisonFunction dualProductMainTerm
  rw [he, Complex.exp_add, hExp]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _), sub_ne_zero.mpr hx.symm]

theorem paperComparisonFunction_path_continuous (t a : ℝ) :
    Continuous (fun y : ℝ => paperComparisonFunction t a (leftPathW y)) := by
  have hx : Continuous (fun y : ℝ => jacobiExp (leftPathW y)) := by
    rw [show (fun y => jacobiExp (leftPathW y)) =
        (fun y => I*(Real.exp (-Real.pi*y) : ℂ)) by
      funext y
      exact jacobiExp_half_midline y]
    fun_prop
  unfold paperComparisonFunction dualProductMainTerm
  fun_prop (disch := intro y; exact sub_ne_zero.mpr (leftPathX_ne_one y).symm)

/-- The free-abscissa version of the Möbius pullback identity. -/
theorem paperComparisonFunction_mobius {t : ℝ} (ht : 0 < t) (a : ℝ) {w : ℂ}
    (hx : jacobiExp w ≠ 1) :
    paperComparisonFunction t a w =
      leftChordDifferential t (dualProductKappa t a) (leftMobius (jacobiExp w))*
        ((-2*I/(jacobiExp w-1)^2)*(I*(Real.pi : ℂ)*jacobiExp w)) := by
  have he : I*(dualProductKappa t a : ℂ)*leftMobius (jacobiExp w) =
      (dualProductKappa t a : ℂ)*(-1+2/(1-jacobiExp w)) := by
    rw [mul_right_comm, I_mul_leftMobius hx]
    ring
  unfold leftChordDifferential
  rw [leftMobius_ratio hx, he]
  unfold paperComparisonFunction dualProductMainTerm
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',
    sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
  simp only [I_sq]
  ring

theorem paperComparison_primitive_difference {t : ℝ} (ht : 0 < t) (a : ℝ)
    {g : ℂ → ℂ}
    (hg : ∀ u ∈ ball ((1/leftChordH (leftNome t) : ℝ) : ℂ) (1/leftChordH (leftNome t)),
      HasDerivAt g (leftChordDifferential t (dualProductKappa t a) u) u) :
    (∫ y : ℝ in (-(1/(2*t)))..(1/(2*t)), I*paperComparisonFunction t a (leftPathW y)) =
      g ((leftChordH (leftNome t) : ℂ)-I*(leftChordK (leftNome t) : ℂ))-
      g ((leftChordH (leftNome t) : ℂ)+I*(leftChordK (leftNome t) : ℂ)) := by
  have hab : -(1/(2*t)) ≤ (1/(2*t)) := by
    have hp : 0 ≤ (1/(2*t)) := by positivity
    linarith
  have hd (y : ℝ) (hy : y ∈ Icc (-(1/(2*t))) (1/(2*t))) :
      HasDerivAt (fun s : ℝ => g (leftPathU s))
        (I*paperComparisonFunction t a (leftPathW y)) y := by
    have h := (hg _ (leftPathU_mem_ball ht hy)).comp y (leftPathU_hasDerivAt y)
    convert h using 1
    · rfl
    · rw [paperComparisonFunction_mobius ht a (leftPathX_ne_one y)]
      unfold leftPathU
      ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -(1/(2*t))) (b := 1/(2*t))
    (fun y hy => hd y (by simpa only [uIcc_of_le hab] using hy))
    ((continuous_const.mul (paperComparisonFunction_path_continuous t a)).intervalIntegrable _ _)
  rw [(leftPathU_endpoints t).1, (leftPathU_endpoints t).2] at hf
  exact hf

/-- The contour-to-chord identity for all abscissae, without `a = a(t)`. -/
theorem paperComparisonPeriod_eq_chord {t : ℝ} (ht : 0 < t) (a : ℝ) :
    paperComparisonPeriod t a = (Real.pi/(2*t))*
      ∫ v : ℝ in (-leftChordK (leftNome t))..(leftChordK (leftNome t)),
        leftChordRealKernel (dualProductKappa t a) (leftChordH (leftNome t)) v := by
  have hq0 := leftNome_pos t
  have hq1 := leftNome_lt_one ht
  have hh := leftChordH_pos hq0
  have hk : 0 ≤ leftChordK (leftNome t) := by
    unfold leftChordK
    apply div_nonneg _ (by positivity)
    nlinarith
  obtain ⟨g, hg⟩ := leftChordDifferential_exact_ball t (dualProductKappa t a)
    (one_div_pos.mpr hh)
  have hA := paperComparison_primitive_difference ht a hg
  have hB := leftChord_primitive_difference hh hk (leftChordH_sq_add_K_sq (leftNome t)) hg
  have he : (∫ y : ℝ in (-(1/(2*t)))..(1/(2*t)), I*paperComparisonFunction t a (leftPathW y)) =
      -(∫ v : ℝ in (-leftChordK (leftNome t))..(leftChordK (leftNome t)),
        I*leftChordDifferential t (dualProductKappa t a)
          ((leftChordH (leftNome t) : ℂ)+I*(v : ℂ))) := by
    rw [hA, hB]
    abel
  unfold paperComparisonPeriod
  rw [he, Complex.neg_re, neg_neg]
  have hre := intervalIntegral.intervalIntegral_re (μ := volume)
    (a := -leftChordK (leftNome t)) (b := leftChordK (leftNome t))
    ((leftChordDifferential_line_continuous t (dualProductKappa t a) hh.ne').intervalIntegrable _ _)
  change (∫ v : ℝ in (-leftChordK (leftNome t))..(leftChordK (leftNome t)),
      (I*leftChordDifferential t (dualProductKappa t a)
        ((leftChordH (leftNome t) : ℂ)+I*(v : ℂ))).re) =
      (∫ v : ℝ in (-leftChordK (leftNome t))..(leftChordK (leftNome t)),
        I*leftChordDifferential t (dualProductKappa t a)
          ((leftChordH (leftNome t) : ℂ)+I*(v : ℂ))).re at hre
  rw [← hre]
  simp_rw [leftChordDifferential_re ht.ne' hh.ne']
  rw [intervalIntegral.integral_const_mul]

/-- Definition-Proposition 10.13's literal hyperbolic formula, now on the
whole stated parameter range. In fact the proof works for every real `a`. -/
theorem paper_proposition_10_13 {t : ℝ} (ht : 0 < t) (a : ℝ) :
    paperComparisonPeriod t a = (Real.pi/(2*t))*
      ∫ u : ℝ in (-Real.tanh (leftKappa0 t))..(Real.tanh (leftKappa0 t)),
        Real.exp (-dualProductKappa t a*u)*
          (((Real.tanh (leftKappa0 t))^2-u^2)*
              Real.cos (dualProductKappa t a*(Real.cosh (leftKappa0 t))⁻¹)+
            2*(Real.cosh (leftKappa0 t))⁻¹*
              Real.sin (dualProductKappa t a*(Real.cosh (leftKappa0 t))⁻¹))/
          ((Real.cosh (leftKappa0 t))⁻¹^2+(u-1)^2) := by
  have hsq := leftChordH_sq_add_K_sq (leftNome t)
  have hHK := chord_hyperbolic t
  rw [paperComparisonPeriod_eq_chord ht a]
  simp_rw [leftChordRealKernel,
    show 1-(leftChordH (leftNome t))^2 = (leftChordK (leftNome t))^2 by linarith,
    hHK.1, hHK.2]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  ring

theorem paperComparisonPeriod_on_root (t : ℝ) :
    paperComparisonPeriod t (verticalA t) = leftComparisonPeriod t := rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_proposition_10_13
