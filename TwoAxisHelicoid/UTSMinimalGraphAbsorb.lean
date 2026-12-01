import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The one-shot absorption of UTS (Step 5) and the explicit constants

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.6 Steps 5–6.

The bootstrap quantity `𝔥 = sup H/Φ` satisfies (Steps 1–4, squared form)
`𝔥² ≤ K₀ ε₀² + K₁ (β² + 4π β 𝔥 + 4 Λ² ε₀²)`, `β = 4ε₀ + 3(Λε₀/π + 2ε₀²𝔥)/κ`,
with `K₀ = (e · 21504)²` (boundary layers) and `K₁ = 2e · 21504²` (the log Heinz bound
`21504` of `uts_mg_hess_le_osc`, squared, on disks where `Φ` varies by `e^{1/2}`).
If `ε₀² · 12 K₁ (1 + 4π) ≤ κ` (`utsMgTinyConstant`), the source part `β₁ = 6ε₀²/κ` of `β`
is absorbed and `𝔥 ≤ C_h (1 + Λ/κ) ε₀` (`uts_mg_absorb`); then
`β² + 4πβ𝔥 ≤ (C_s (1 + Λ/κ) ε₀)²` (`uts_mg_slope_absorb`).

The constants are explicit closed expressions (`utsMgHessConstant`, `utsMgSlopeConstant`,
`utsMgConstant`); numerically `K₁ ≈ 2.5·10⁹`, `utsMgTinyConstant ≈ 4.1·10¹¹`,
`C_h ≈ 3.9·10¹¹`. They are crude and unoptimized (the study's are smaller); only their
finiteness and their independence of `t₂ - t₁` matter.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

/-- `K₀ = (e · 21504)²`. -/
def utsMgK₀ : ℝ := (Real.exp 1 * 21504) ^ 2

/-- `K₁ = 2e · 21504²`. -/
def utsMgK₁ : ℝ := 2 * Real.exp 1 * 21504 ^ 2

/-- The smallness constant: UTS needs `ε₀² · utsMgTinyConstant ≤ min a b`. -/
def utsMgTinyConstant : ℝ := 12 * utsMgK₁ * (1 + 4 * Real.pi)

/-- `C_h`, the constant of the Hessian bound. -/
def utsMgHessConstant : ℝ := 8 * utsMgK₁ * (2 + 4 * Real.pi) + 2 * (utsMgK₀ + 17 * utsMgK₁)

/-- `C_β`, the constant of `β`. -/
def utsMgBetaConstant : ℝ := 4 + utsMgHessConstant / (2 * utsMgK₁ * (1 + 4 * Real.pi))

/-- `C_s`, the constant of the slope bound. -/
def utsMgSlopeConstant : ℝ :=
  utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant + 1

/-- The UTS constant `C_* = C_s + C_h`. -/
def utsMgConstant : ℝ := utsMgSlopeConstant + utsMgHessConstant

theorem uts_mg_K₀_pos : 0 < utsMgK₀ := by unfold utsMgK₀; positivity
theorem uts_mg_K₁_pos : 0 < utsMgK₁ := by unfold utsMgK₁; positivity
theorem uts_mg_K₁_ge : 1 ≤ utsMgK₁ := by
  unfold utsMgK₁
  have := Real.add_one_le_exp 1
  nlinarith
theorem uts_mg_hess_constant_pos : 0 < utsMgHessConstant := by
  unfold utsMgHessConstant
  have := uts_mg_K₀_pos; have := uts_mg_K₁_pos; have := Real.pi_pos
  positivity
theorem uts_mg_beta_constant_pos : 0 < utsMgBetaConstant := by
  unfold utsMgBetaConstant
  have := uts_mg_hess_constant_pos; have := uts_mg_K₁_pos; have := Real.pi_pos
  positivity
theorem uts_mg_slope_constant_ge : 1 ≤ utsMgSlopeConstant := by
  unfold utsMgSlopeConstant
  have := uts_mg_beta_constant_pos; have := uts_mg_hess_constant_pos; have := Real.pi_pos
  have : 0 ≤ utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant := by
    positivity
  linarith
theorem uts_mg_constant_pos : 0 < utsMgConstant := by
  unfold utsMgConstant
  have := uts_mg_slope_constant_ge; have := uts_mg_hess_constant_pos
  linarith

/-- The quadratic step: `h² ≤ 2p + 2qh`, `r² ≥ 2p` give `h ≤ 2q + r`. -/
theorem uts_mg_quadratic {h p q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hrp : 2 * p ≤ r ^ 2) (quad : h ^ 2 ≤ 2 * p + 2 * q * h) : h ≤ 2 * q + r := by
  by_contra hcon
  have hlt : 2 * q + r < h := not_le.mp hcon
  have h1 : (2 * q + r) * h < h * h := mul_lt_mul_of_pos_right hlt (by linarith)
  have h2 : r * r ≤ r * h := mul_le_mul_of_nonneg_left (by linarith) hr
  nlinarith

/-- The source part of `β` is small. -/
theorem uts_mg_beta_source_small {ε₀ κ : ℝ} (hκ : 0 < κ)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ κ) :
    6 * ε₀ ^ 2 / κ ≤ 1 / (2 * utsMgK₁ * (1 + 4 * Real.pi)) := by
  have hK := uts_mg_K₁_pos
  have hpi := Real.pi_pos
  unfold utsMgTinyConstant at tiny
  rw [div_le_div_iff₀ hκ (by positivity)]
  linarith

/-- `3Λε₀/(πκ) ≤ 4ε₀ (Λ/κ)`. -/
theorem uts_mg_pi_term {ε₀ Λ κ : ℝ} (hε : 0 < ε₀) (hΛ : 0 ≤ Λ) (hκ : 0 < κ) :
    3 * Λ * ε₀ / (Real.pi * κ) ≤ 4 * ε₀ * (Λ / κ) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have h3pi : 3 / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith
  have hY : 0 ≤ Λ * ε₀ / κ := by positivity
  have e1 : 3 * Λ * ε₀ / (Real.pi * κ) = 3 / Real.pi * (Λ * ε₀ / κ) := by
    field_simp
  have e2 : 4 * ε₀ * (Λ / κ) = 4 * (Λ * ε₀ / κ) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right h3pi hY
  linarith

/-- **Step 5 (one-shot absorption).** -/
theorem uts_mg_absorb {h ε₀ Λ κ : ℝ} (hh : 0 ≤ h) (hε : 0 < ε₀) (hΛ : 0 ≤ Λ) (hκ : 0 < κ)
    (hκ2 : κ ≤ 1 / 2) (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ κ)
    (quad : h ^ 2 ≤ utsMgK₀ * ε₀ ^ 2 + utsMgK₁ *
      ((4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ) ^ 2 +
        4 * Real.pi * (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ) * h +
        4 * Λ ^ 2 * ε₀ ^ 2)) :
    h ≤ utsMgHessConstant * (1 + Λ / κ) * ε₀ := by
  have hpi := Real.pi_pos
  have hK0 := uts_mg_K₀_pos
  have hK1 := uts_mg_K₁_pos
  have hK1' := uts_mg_K₁_ge
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + Λ / κ := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1 ≤ X := by rw [hX]; have := div_nonneg hΛ hκ.le; linarith
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ = 4 * ε₀ + 3 * Λ * ε₀ / (Real.pi * κ) := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℝ, β₁ = 6 * ε₀ ^ 2 / κ := ⟨_, rfl⟩
  have split : 4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ = β₀ + β₁ * h := by
    rw [hβ₀, hβ₁]; field_simp; ring
  rw [split] at quad
  have b1 : β₁ ≤ 1 / (2 * utsMgK₁ * (1 + 4 * Real.pi)) := by
    rw [hβ₁]; exact uts_mg_beta_source_small hκ tiny
  have b1pos : 0 ≤ β₁ := by rw [hβ₁]; positivity
  have b1le : β₁ ≤ 1 := b1.trans (by
    rw [div_le_one (by positivity)]
    have := mul_pos hK1 hpi
    linarith)
  have small : utsMgK₁ * (β₁ ^ 2 + 4 * Real.pi * β₁) ≤ 1 / 2 := by
    have q1 : β₁ * β₁ ≤ β₁ * 1 := mul_le_mul_of_nonneg_left b1le b1pos
    have e : utsMgK₁ * (β₁ ^ 2 + 4 * Real.pi * β₁) ≤ utsMgK₁ * (β₁ * (1 + 4 * Real.pi)) := by
      apply mul_le_mul_of_nonneg_left _ hK1.le
      linarith
    have q2 := mul_le_mul_of_nonneg_left b1
      (by positivity : (0 : ℝ) ≤ utsMgK₁ * (1 + 4 * Real.pi))
    have e3 : utsMgK₁ * (1 + 4 * Real.pi) * (1 / (2 * utsMgK₁ * (1 + 4 * Real.pi))) = 1 / 2 := by
      field_simp
    linarith
  have b0 : 0 ≤ β₀ := by rw [hβ₀]; positivity
  have b0X : β₀ ≤ 4 * ε₀ * X := by
    rw [hβ₀, hX]
    have := uts_mg_pi_term hε hΛ hκ
    linarith
  have ΛX : 4 * Λ ^ 2 ≤ X ^ 2 := by
    have h1 : Λ * 2 * κ ≤ Λ := by
      have := mul_le_mul_of_nonneg_left (show 2 * κ ≤ 1 by linarith) hΛ
      linarith
    have h1' : Λ ≤ Λ / κ / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hκ]
      exact h1
    have h2 : 2 * Λ ≤ X := by rw [hX]; linarith
    have := pow_le_pow_left₀ (by positivity) h2 2
    linarith
  -- the reduced quadratic inequality
  have red : h ^ 2 ≤ 2 * (utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * β₀ ^ 2 + 4 * utsMgK₁ * Λ ^ 2 * ε₀ ^ 2) +
      2 * (utsMgK₁ * β₀ * (2 + 4 * Real.pi)) * h := by
    have expand : utsMgK₁ * ((β₀ + β₁ * h) ^ 2 + 4 * Real.pi * (β₀ + β₁ * h) * h +
        4 * Λ ^ 2 * ε₀ ^ 2) = utsMgK₁ * β₀ ^ 2 + 4 * utsMgK₁ * Λ ^ 2 * ε₀ ^ 2 +
          utsMgK₁ * β₀ * (2 * β₁ + 4 * Real.pi) * h +
            utsMgK₁ * (β₁ ^ 2 + 4 * Real.pi * β₁) * h ^ 2 := by
      ring
    rw [expand] at quad
    have t1 : utsMgK₁ * (β₁ ^ 2 + 4 * Real.pi * β₁) * h ^ 2 ≤ 1 / 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right small (sq_nonneg h)
    have t2 : utsMgK₁ * β₀ * (2 * β₁ + 4 * Real.pi) * h ≤
        utsMgK₁ * β₀ * (2 + 4 * Real.pi) * h := by
      apply mul_le_mul_of_nonneg_right _ hh
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have hq0 : 0 ≤ utsMgK₁ * β₀ * (2 + 4 * Real.pi) := by positivity
  have qb : utsMgK₁ * β₀ * (2 + 4 * Real.pi) ≤ utsMgK₁ * (2 + 4 * Real.pi) * (4 * ε₀ * X) := by
    have := mul_le_mul_of_nonneg_left b0X
      (by positivity : (0 : ℝ) ≤ utsMgK₁ * (2 + 4 * Real.pi))
    linarith
  have hεX : 0 ≤ (ε₀ * X) ^ 2 := sq_nonneg _
  have pb : utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * β₀ ^ 2 + 4 * utsMgK₁ * Λ ^ 2 * ε₀ ^ 2 ≤
      (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) ^ 2 := by
    have X2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have e1 : utsMgK₀ * ε₀ ^ 2 ≤ utsMgK₀ * (ε₀ * X) ^ 2 := by
      have := mul_le_mul_of_nonneg_left X2 (sq_nonneg ε₀)
      have := mul_le_mul_of_nonneg_left this hK0.le
      linarith
    have e2 : utsMgK₁ * β₀ ^ 2 ≤ 16 * utsMgK₁ * (ε₀ * X) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 b0X 2) hK1.le
      linarith
    have e3 : 4 * utsMgK₁ * Λ ^ 2 * ε₀ ^ 2 ≤ utsMgK₁ * (ε₀ * X) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ΛX (sq_nonneg ε₀)) hK1.le
      linarith
    linarith
  have hc : 1 ≤ utsMgK₀ + 17 * utsMgK₁ := by linarith
  have hr0 : 0 ≤ 2 * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) := by
    have : 0 ≤ ε₀ * X := by positivity
    positivity
  have hrp : 2 * (utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * β₀ ^ 2 + 4 * utsMgK₁ * Λ ^ 2 * ε₀ ^ 2) ≤
      (2 * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X)) ^ 2 := by
    have c2 : (utsMgK₀ + 17 * utsMgK₁) * 1 ≤ (utsMgK₀ + 17 * utsMgK₁) * (utsMgK₀ + 17 * utsMgK₁) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have k1 := mul_le_mul_of_nonneg_right c2 hεX
    have k2 : 0 ≤ (utsMgK₀ + 17 * utsMgK₁) * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) ^ 2 := by positivity
    have e : (2 * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X)) ^ 2 =
        4 * ((utsMgK₀ + 17 * utsMgK₁) * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) ^ 2) := by ring
    rw [e]
    linarith
  have main := uts_mg_quadratic hq0 hr0 hrp red
  calc h ≤ 2 * (utsMgK₁ * β₀ * (2 + 4 * Real.pi)) + 2 * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) :=
        main
    _ ≤ 2 * (utsMgK₁ * (2 + 4 * Real.pi) * (4 * ε₀ * X)) +
          2 * (utsMgK₀ + 17 * utsMgK₁) * (ε₀ * X) := by linarith
    _ = utsMgHessConstant * X * ε₀ := by unfold utsMgHessConstant; ring

/-- **The slope constant.** With `𝔥 ≤ C_h (1+Λ/κ) ε₀` and the smallness condition,
`β² + 4πβ𝔥 ≤ (C_s (1+Λ/κ) ε₀)²`. -/
theorem uts_mg_slope_absorb {h ε₀ Λ κ : ℝ} (hh : 0 ≤ h) (hε : 0 < ε₀) (hΛ : 0 ≤ Λ)
    (hκ : 0 < κ) (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ κ)
    (hb : h ≤ utsMgHessConstant * (1 + Λ / κ) * ε₀) :
    (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ) ^ 2 +
        4 * Real.pi * (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ) * h ≤
      (utsMgSlopeConstant * (1 + Λ / κ) * ε₀) ^ 2 := by
  have hpi := Real.pi_pos
  have hK1 := uts_mg_K₁_pos
  have hCh := uts_mg_hess_constant_pos
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + Λ / κ := ⟨_, rfl⟩
  rw [← hX] at hb ⊢
  have hX1 : 1 ≤ X := by rw [hX]; have := div_nonneg hΛ hκ.le; linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * h)) / κ :=
    ⟨_, rfl⟩
  rw [← hβ]
  have b1 := uts_mg_beta_source_small hκ tiny
  have split : β = (4 * ε₀ + 3 * Λ * ε₀ / (Real.pi * κ)) + 6 * ε₀ ^ 2 / κ * h := by
    rw [hβ]; field_simp; ring
  have b0X : 4 * ε₀ + 3 * Λ * ε₀ / (Real.pi * κ) ≤ 4 * ε₀ * X := by
    rw [hX]
    have := uts_mg_pi_term hε hΛ hκ
    linarith
  have hsrc : 6 * ε₀ ^ 2 / κ * h ≤ utsMgHessConstant / (2 * utsMgK₁ * (1 + 4 * Real.pi)) *
      (X * ε₀) := by
    calc 6 * ε₀ ^ 2 / κ * h ≤ 1 / (2 * utsMgK₁ * (1 + 4 * Real.pi)) *
          (utsMgHessConstant * X * ε₀) := mul_le_mul b1 hb hh (by positivity)
      _ = _ := by ring
  have hβb : β ≤ utsMgBetaConstant * (X * ε₀) := by
    rw [split]
    unfold utsMgBetaConstant
    have e : (4 + utsMgHessConstant / (2 * utsMgK₁ * (1 + 4 * Real.pi))) * (X * ε₀) =
        4 * ε₀ * X + utsMgHessConstant / (2 * utsMgK₁ * (1 + 4 * Real.pi)) * (X * ε₀) := by ring
    rw [e]
    linarith
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hCβ := uts_mg_beta_constant_pos
  have hCs := uts_mg_slope_constant_ge
  have hxe : 0 ≤ X * ε₀ := by positivity
  have hh' : h ≤ utsMgHessConstant * (X * ε₀) := by rw [← mul_assoc]; exact hb
  have s1 : β ^ 2 ≤ utsMgBetaConstant ^ 2 * (X * ε₀) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hβ0 hβb 2
  have s2 : 4 * Real.pi * β * h ≤ 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant *
      (X * ε₀) ^ 2 := by
    have k := mul_le_mul hβb hh' hh (by positivity)
    have k2 := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    have e : 4 * Real.pi * (utsMgBetaConstant * (X * ε₀) * (utsMgHessConstant * (X * ε₀))) =
        4 * Real.pi * utsMgBetaConstant * utsMgHessConstant * (X * ε₀) ^ 2 := by ring
    have e2 : 4 * Real.pi * (β * h) = 4 * Real.pi * β * h := by ring
    linarith
  have s3 : (utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant) *
      (X * ε₀) ^ 2 ≤ utsMgSlopeConstant ^ 2 * (X * ε₀) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have k : utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant ≤
        utsMgSlopeConstant := by unfold utsMgSlopeConstant; linarith
    have k2 : utsMgSlopeConstant * 1 ≤ utsMgSlopeConstant * utsMgSlopeConstant :=
      mul_le_mul_of_nonneg_left hCs (by linarith)
    have e : utsMgSlopeConstant ^ 2 = utsMgSlopeConstant * utsMgSlopeConstant := sq _
    rw [e]
    linarith
  have e4 : (utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant) *
      (X * ε₀) ^ 2 = utsMgBetaConstant ^ 2 * (X * ε₀) ^ 2 +
        4 * Real.pi * utsMgBetaConstant * utsMgHessConstant * (X * ε₀) ^ 2 := by ring
  calc β ^ 2 + 4 * Real.pi * β * h
      ≤ (utsMgBetaConstant ^ 2 + 4 * Real.pi * utsMgBetaConstant * utsMgHessConstant) *
          (X * ε₀) ^ 2 := by linarith
    _ ≤ utsMgSlopeConstant ^ 2 * (X * ε₀) ^ 2 := s3
    _ = (utsMgSlopeConstant * X * ε₀) ^ 2 := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_quadratic
#print axioms TwoAxisHelicoid.uts_mg_beta_source_small
#print axioms TwoAxisHelicoid.uts_mg_pi_term
#print axioms TwoAxisHelicoid.uts_mg_absorb
#print axioms TwoAxisHelicoid.uts_mg_slope_absorb
