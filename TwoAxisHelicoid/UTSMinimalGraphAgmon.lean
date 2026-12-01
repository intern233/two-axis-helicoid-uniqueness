import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A one-dimensional Agmon inequality (UTS, Lemma A)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.5.

For `f ∈ C¹([α, α + 2π], ℂ)` with mean square `(1/2π) ∫ |f|² ≤ B²` and `|f'| ≤ L`,
`sup |f|² ≤ B² + 4π B L` (`uts_mg_agmon`).

Proof: `|f(x)|² - |f(y)|² ≤ 2 L ∫ |f|` by the fundamental theorem of calculus for `|f|²`;
`∫ |f| ≤ 2π B` by the pointwise inequality `|f| ≤ |f|²/(2B) + B/2`; then average in `y`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory intervalIntegral
open scoped Topology

/-- The `L¹` bound from the mean square bound: `∫ |f| ≤ 2π B`. -/
theorem uts_mg_agmon_l1 {f : ℝ → ℂ} {α B : ℝ} (hB : 0 < B)
    (contf : ContinuousOn f (Icc α (α + 2 * Real.pi)))
    (mean : (2 * Real.pi)⁻¹ * ∫ x in α..(α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ B ^ 2) :
    ∫ x in α..(α + 2 * Real.pi), ‖f x‖ ≤ 2 * Real.pi * B := by
  have hpi := Real.pi_pos
  have hαβ : α ≤ α + 2 * Real.pi := by linarith
  have intNorm : IntervalIntegrable (fun x => ‖f x‖) volume α (α + 2 * Real.pi) :=
    contf.norm.intervalIntegrable_of_Icc hαβ
  have intSq : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume α (α + 2 * Real.pi) :=
    (contf.norm.pow 2).intervalIntegrable_of_Icc hαβ
  have pt : ∀ x, ‖f x‖ ≤ ‖f x‖ ^ 2 / (2 * B) + B / 2 := by
    intro x
    have h0 : 0 ≤ (‖f x‖ - B) ^ 2 := sq_nonneg _
    have e : ‖f x‖ ^ 2 / (2 * B) + B / 2 = (‖f x‖ ^ 2 + B ^ 2) / (2 * B) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have mono := integral_mono_on hαβ intNorm
    ((intSq.div_const (2 * B)).add intervalIntegrable_const) (fun x _ => pt x)
  rw [integral_add (intSq.div_const _) intervalIntegrable_const, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul] at mono
  have hmean : ∫ x in α..(α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ 2 * Real.pi * B ^ 2 := by
    have h := mean
    rw [inv_mul_le_iff₀ (by positivity)] at h
    linarith
  have step : (∫ x in α..(α + 2 * Real.pi), ‖f x‖ ^ 2) / (2 * B) ≤
      2 * Real.pi * B ^ 2 / (2 * B) := div_le_div_of_nonneg_right hmean (by positivity)
  have e2 : 2 * Real.pi * B ^ 2 / (2 * B) = Real.pi * B := by
    field_simp
  have e3 : (α + 2 * Real.pi - α) * (B / 2) = Real.pi * B := by ring
  linarith

/-- The oscillation of `|f|²` between two points is at most `2 L ∫ |f|`. -/
theorem uts_mg_agmon_osc {f f' : ℝ → ℂ} {α L : ℝ}
    (deriv : ∀ x ∈ Icc α (α + 2 * Real.pi), HasDerivAt f (f' x) x)
    (cont' : ContinuousOn f' (Icc α (α + 2 * Real.pi)))
    (lip : ∀ x ∈ Icc α (α + 2 * Real.pi), ‖f' x‖ ≤ L)
    {x y : ℝ} (hx : x ∈ Icc α (α + 2 * Real.pi)) (hy : y ∈ Icc α (α + 2 * Real.pi)) (hyx : y ≤ x) :
    |‖f x‖ ^ 2 - ‖f y‖ ^ 2| ≤ 2 * L * ∫ s in α..(α + 2 * Real.pi), ‖f s‖ := by
  have hpi := Real.pi_pos
  have hαβ : α ≤ α + 2 * Real.pi := by linarith
  have contf : ContinuousOn f (Icc α (α + 2 * Real.pi)) :=
    fun s hs => (deriv s hs).continuousAt.continuousWithinAt
  have sub : Icc y x ⊆ Icc α (α + 2 * Real.pi) := Icc_subset_Icc hy.1 hx.2
  have hd : ∀ s ∈ uIcc y x, HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * inner ℝ (f s) (f' s)) s := by
    intro s hs
    rw [uIcc_of_le hyx] at hs
    exact (deriv s (sub hs)).norm_sq
  have contd : ContinuousOn (fun s => 2 * inner ℝ (f s) (f' s)) (Icc α (α + 2 * Real.pi)) :=
    continuousOn_const.mul (contf.inner cont')
  have ftc := integral_eq_sub_of_hasDerivAt hd
    ((contd.mono sub).intervalIntegrable_of_Icc hyx)
  have bnd : ∀ s ∈ Icc α (α + 2 * Real.pi), ‖2 * inner ℝ (f s) (f' s)‖ ≤ 2 * L * ‖f s‖ := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (f s) (f' s)
    have h2 := lip s hs
    have h3 := norm_nonneg (f s)
    nlinarith
  have intg : IntervalIntegrable (fun s => 2 * L * ‖f s‖) volume α (α + 2 * Real.pi) :=
    (continuousOn_const.mul contf.norm).intervalIntegrable_of_Icc hαβ
  have norm1 : ‖∫ s in y..x, 2 * inner ℝ (f s) (f' s)‖ ≤ ∫ s in y..x, 2 * L * ‖f s‖ :=
    norm_integral_le_of_norm_le hyx
      (Eventually.of_forall (fun s hs => bnd s (sub (Ioc_subset_Icc_self hs))))
      (intg.mono_set (by rw [uIcc_of_le hyx, uIcc_of_le hαβ]; exact sub))
  have hL : 0 ≤ L := (norm_nonneg _).trans (lip α (left_mem_Icc.mpr hαβ))
  have mono2 : ∫ s in y..x, 2 * L * ‖f s‖ ≤ ∫ s in α..(α + 2 * Real.pi), 2 * L * ‖f s‖ :=
    integral_mono_interval hy.1 hyx hx.2
      (Eventually.of_forall (fun s => by positivity)) intg
  have e : ∫ s in α..(α + 2 * Real.pi), 2 * L * ‖f s‖ =
      2 * L * ∫ s in α..(α + 2 * Real.pi), ‖f s‖ := intervalIntegral.integral_const_mul _ _
  rw [← ftc, ← Real.norm_eq_abs]
  linarith

/-- **Lemma A (one-dimensional Agmon inequality).** -/
theorem uts_mg_agmon {f f' : ℝ → ℂ} {α B L : ℝ} (hB : 0 < B)
    (deriv : ∀ x ∈ Icc α (α + 2 * Real.pi), HasDerivAt f (f' x) x)
    (cont' : ContinuousOn f' (Icc α (α + 2 * Real.pi)))
    (mean : (2 * Real.pi)⁻¹ * ∫ x in α..(α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ B ^ 2)
    (lip : ∀ x ∈ Icc α (α + 2 * Real.pi), ‖f' x‖ ≤ L) :
    ∀ x ∈ Icc α (α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ B ^ 2 + 4 * Real.pi * B * L := by
  intro x hx
  have hpi := Real.pi_pos
  have hαβ : α ≤ α + 2 * Real.pi := by linarith
  have contf : ContinuousOn f (Icc α (α + 2 * Real.pi)) :=
    fun s hs => (deriv s hs).continuousAt.continuousWithinAt
  have hL : 0 ≤ L := (norm_nonneg _).trans (lip α (left_mem_Icc.mpr hαβ))
  have l1 := uts_mg_agmon_l1 hB contf mean
  set E := 2 * L * ∫ s in α..(α + 2 * Real.pi), ‖f s‖ with hE
  have every : ∀ y ∈ Icc α (α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ ‖f y‖ ^ 2 + E := by
    intro y hy
    rcases le_total y x with hyx | hxy
    · have h := uts_mg_agmon_osc deriv cont' lip hx hy hyx
      have := le_abs_self (‖f x‖ ^ 2 - ‖f y‖ ^ 2)
      linarith
    · have h := uts_mg_agmon_osc deriv cont' lip hy hx hxy
      have := neg_abs_le (‖f y‖ ^ 2 - ‖f x‖ ^ 2)
      linarith
  have intSq : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume α (α + 2 * Real.pi) :=
    (contf.norm.pow 2).intervalIntegrable_of_Icc hαβ
  have avg := integral_mono_on hαβ (intervalIntegrable_const (c := ‖f x‖ ^ 2))
    (intSq.add intervalIntegrable_const) every
  rw [integral_add intSq intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    show α + 2 * Real.pi - α = 2 * Real.pi by ring] at avg
  have hmean : ∫ x in α..(α + 2 * Real.pi), ‖f x‖ ^ 2 ≤ 2 * Real.pi * B ^ 2 := by
    have h := mean
    rw [inv_mul_le_iff₀ (by positivity)] at h
    linarith
  have hEb : E ≤ 2 * L * (2 * Real.pi * B) := by
    rw [hE]
    exact mul_le_mul_of_nonneg_left l1 (by positivity)
  have key : 2 * Real.pi * ‖f x‖ ^ 2 ≤ 2 * Real.pi * (B ^ 2 + 4 * Real.pi * B * L) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_agmon_l1
#print axioms TwoAxisHelicoid.uts_mg_agmon_osc
#print axioms TwoAxisHelicoid.uts_mg_agmon
