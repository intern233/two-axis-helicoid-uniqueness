import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Mode bounds for the Fourier ODE of UTS (Lemma M, one-dimensional part)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.4.

A Fourier mode `c` of the almost-holomorphic slope satisfies `c' = λ c + r` on `[t₁, t₂]`
with forcing `‖r τ‖ ≤ A e^{-a(τ-t₁)} + B e^{-b(t₂-τ)}`. With the weight
`Φ(t) = e^{-b(t₂-t)} + e^{-a(t-t₁)}` (`utsMgWeight`):

* `uts_mg_mode_pos` (`λ > b`, integrated from `t₂`) and `uts_mg_mode_neg` (`λ < -a`,
  integrated from `t₁`) give the variation-of-constants bounds;
* `uts_mg_mode_zero` (`λ = 0`, vanishing at a minimum point of `Φ`) gives
  `‖c t‖ ≤ (A/a + B/b) Φ(t)`;
* `uts_mg_mode_pos_harmonic`, `uts_mg_mode_neg_harmonic`: on `[t₁+1, t₂-1]` a mode with
  integer rate `n ≠ 0` and `‖c‖ ≤ m` at the far end is `≤ (m + 2A + 2B) Φ(t) / |n|`;
* `uts_mg_sum_le_of_modes`: a square-summable sequence with these bounds has
  `∑ ‖c_n‖² ≤ X² + 4 Y²` (`∑_{n ≠ 0} 1/n² = π²/3 ≤ 4`).

The comparison tool is `uts_mg_norm_sub_le_of_deriv`, the mean value inequality with a
variable bound (from `image_norm_le_of_norm_deriv_right_le_deriv_boundary'`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter
open scoped Topology

/-- The weight `Φ(t) = e^{-b(t₂-t)} + e^{-a(t-t₁)}`. -/
def utsMgWeight (a b t₁ t₂ t : ℝ) : ℝ := Real.exp (-b * (t₂ - t)) + Real.exp (-a * (t - t₁))

theorem uts_mg_weight_pos (a b t₁ t₂ t : ℝ) : 0 < utsMgWeight a b t₁ t₂ t := by
  unfold utsMgWeight; positivity

theorem uts_mg_weight_continuous (a b t₁ t₂ : ℝ) : Continuous (utsMgWeight a b t₁ t₂) := by
  unfold utsMgWeight; fun_prop

/-- A minimum point of the weight on `[t₁, t₂]`. -/
theorem uts_mg_weight_min (a b : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    ∃ tm ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, utsMgWeight a b t₁ t₂ tm ≤ utsMgWeight a b t₁ t₂ t := by
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
    (uts_mg_weight_continuous a b t₁ t₂).continuousOn
  exact ⟨tm, htm, fun t ht => hmin ht⟩

/-- **Mean value inequality with a variable bound.** -/
theorem uts_mg_norm_sub_le_of_deriv {k k' : ℝ → ℂ} {P P' : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hk : ∀ τ ∈ Icc s₁ s₂, HasDerivAt k (k' τ) τ)
    (hP : ∀ τ ∈ Icc s₁ s₂, HasDerivAt P (P' τ) τ)
    (bound : ∀ τ ∈ Icc s₁ s₂, ‖k' τ‖ ≤ P' τ) :
    ‖k s₂ - k s₁‖ ≤ P s₂ - P s₁ := by
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun τ => k τ - k s₁) (f' := k') (a := s₁) (b := s₂)
    (fun τ hτ => ((hk τ hτ).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun τ hτ => ((hk τ (Ico_subset_Icc_self hτ)).sub_const (k s₁)).hasDerivWithinAt)
    (B := fun τ => P τ - P s₁) (B' := P') (by simp)
    (fun τ hτ => ((hP τ hτ).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun τ hτ => ((hP τ (Ico_subset_Icc_self hτ)).sub_const (P s₁)).hasDerivWithinAt)
    (fun τ hτ => bound τ (Ico_subset_Icc_self hτ))
  exact h (right_mem_Icc.mpr hs)

theorem uts_mg_exp_smul_hasDerivAt {c : ℝ → ℂ} {c' : ℂ} {μ τ : ℝ} (hc : HasDerivAt c c' τ) :
    HasDerivAt (fun s => Real.exp (μ * s) • c s)
      (Real.exp (μ * τ) • c' + (μ * Real.exp (μ * τ)) • c τ) τ := by
  have he : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * τ) * μ) τ := by
    have h := ((hasDerivAt_id τ).const_mul μ).exp
    simpa using h
  have h := he.smul hc
  rw [mul_comm (Real.exp (μ * τ)) μ] at h
  exact h

theorem uts_mg_exp_affine_hasDerivAt (α β τ : ℝ) :
    HasDerivAt (fun s => Real.exp (α * s + β)) (α * Real.exp (α * τ + β)) τ := by
  have h := (((hasDerivAt_id' τ).const_mul α).add_const β).exp
  convert h using 1
  ring

theorem uts_mg_cancel {c : ℝ} (hc : c ≠ 0) (x y : ℝ) : x / c * (c * y) = x * y := by
  calc x / c * (c * y) = x * y * (c / c) := by ring
    _ = x * y := by rw [div_self hc, mul_one]

theorem uts_mg_cancel_neg {c : ℝ} (hc : c ≠ 0) (x y : ℝ) : -(x / c) * (-c * y) = x * y := by
  calc -(x / c) * (-c * y) = x * y * (c / c) := by ring
    _ = x * y := by rw [div_self hc, mul_one]

/-- **Positive modes** (`λ > b`), integrated from `t₂`. -/
theorem uts_mg_mode_pos {c r : ℝ → ℂ} {t₁ t₂ a b A B m lam : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : b < lam) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivAt c (lam • c τ + r τ) τ)
    (forcing : ∀ τ ∈ Icc t₁ t₂,
      ‖r τ‖ ≤ A * Real.exp (-a * (τ - t₁)) + B * Real.exp (-b * (t₂ - τ)))
    (far : ‖c t₂‖ ≤ m) :
    ∀ t ∈ Icc t₁ t₂, ‖c t‖ ≤ m * Real.exp (-lam * (t₂ - t)) +
      A * Real.exp (-a * (t - t₁)) / (lam + a) + B * Real.exp (-b * (t₂ - t)) / (lam - b) := by
  intro t ht
  have p1 : 0 < lam + a := by linarith
  have p2 : 0 < lam - b := by linarith
  have kd : ∀ τ ∈ Icc t t₂, HasDerivAt (fun s => Real.exp (-lam * s) • c s)
      (Real.exp (-lam * τ) • r τ) τ := by
    intro τ hτ
    have h := uts_mg_exp_smul_hasDerivAt (μ := -lam) (deriv τ ⟨ht.1.trans hτ.1, hτ.2⟩)
    convert h using 1
    rw [smul_add, smul_smul,
      show -lam * Real.exp (-lam * τ) = -(Real.exp (-lam * τ) * lam) by ring, neg_smul]
    abel
  have Pd : ∀ τ ∈ Icc t t₂, HasDerivAt
      (fun s => -(A / (lam + a)) * Real.exp (-(lam + a) * s + a * t₁) +
        -(B / (lam - b)) * Real.exp (-(lam - b) * s + -b * t₂))
      (A * Real.exp (-(lam + a) * τ + a * t₁) + B * Real.exp (-(lam - b) * τ + -b * t₂)) τ := by
    intro τ _
    have h := ((uts_mg_exp_affine_hasDerivAt (-(lam + a)) (a * t₁) τ).const_mul
      (-(A / (lam + a)))).fun_add
      ((uts_mg_exp_affine_hasDerivAt (-(lam - b)) (-b * t₂) τ).const_mul (-(B / (lam - b))))
    convert h using 1
    rw [uts_mg_cancel_neg p1.ne', uts_mg_cancel_neg p2.ne']
  have bd : ∀ τ ∈ Icc t t₂, ‖Real.exp (-lam * τ) • r τ‖ ≤
      A * Real.exp (-(lam + a) * τ + a * t₁) + B * Real.exp (-(lam - b) * τ + -b * t₂) := by
    intro τ hτ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have f := forcing τ ⟨ht.1.trans hτ.1, hτ.2⟩
    have e1 : Real.exp (-lam * τ) * Real.exp (-a * (τ - t₁)) =
        Real.exp (-(lam + a) * τ + a * t₁) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-lam * τ) * Real.exp (-b * (t₂ - τ)) =
        Real.exp (-(lam - b) * τ + -b * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-lam * τ) * ‖r τ‖
        ≤ Real.exp (-lam * τ) * (A * Real.exp (-a * (τ - t₁)) + B * Real.exp (-b * (t₂ - τ))) :=
          mul_le_mul_of_nonneg_left f (Real.exp_pos _).le
      _ = A * (Real.exp (-lam * τ) * Real.exp (-a * (τ - t₁))) +
            B * (Real.exp (-lam * τ) * Real.exp (-b * (t₂ - τ))) := by ring
      _ = _ := by rw [e1, e2]
  have mvt := uts_mg_norm_sub_le_of_deriv ht.2 kd Pd bd
  have q1 : 0 ≤ A / (lam + a) * Real.exp (-(lam + a) * t₂ + a * t₁) := by positivity
  have q2 : 0 ≤ B / (lam - b) * Real.exp (-(lam - b) * t₂ + -b * t₂) := by positivity
  have h1 : ‖Real.exp (-lam * t₂) • c t₂‖ ≤ Real.exp (-lam * t₂) * m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left far (Real.exp_pos _).le
  have h2 := norm_sub_norm_le (Real.exp (-lam * t) • c t) (Real.exp (-lam * t₂) • c t₂)
  rw [norm_sub_rev] at h2
  have kt : ‖Real.exp (-lam * t) • c t‖ ≤ Real.exp (-lam * t₂) * m +
      (A / (lam + a) * Real.exp (-(lam + a) * t + a * t₁) +
        B / (lam - b) * Real.exp (-(lam - b) * t + -b * t₂)) := by
    have e : -(A / (lam + a)) * Real.exp (-(lam + a) * t₂ + a * t₁) +
          -(B / (lam - b)) * Real.exp (-(lam - b) * t₂ + -b * t₂) -
        (-(A / (lam + a)) * Real.exp (-(lam + a) * t + a * t₁) +
          -(B / (lam - b)) * Real.exp (-(lam - b) * t + -b * t₂)) =
        A / (lam + a) * Real.exp (-(lam + a) * t + a * t₁) +
          B / (lam - b) * Real.exp (-(lam - b) * t + -b * t₂) -
        (A / (lam + a) * Real.exp (-(lam + a) * t₂ + a * t₁) +
          B / (lam - b) * Real.exp (-(lam - b) * t₂ + -b * t₂)) := by ring
    rw [e] at mvt
    linarith
  have ct : ‖c t‖ = Real.exp (lam * t) * ‖Real.exp (-lam * t) • c t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add,
      show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
  rw [ct]
  have e1 : Real.exp (lam * t) * Real.exp (-lam * t₂) = Real.exp (-lam * (t₂ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (lam * t) * Real.exp (-(lam + a) * t + a * t₁) = Real.exp (-a * (t - t₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (lam * t) * Real.exp (-(lam - b) * t + -b * t₂) =
      Real.exp (-b * (t₂ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (lam * t) * ‖Real.exp (-lam * t) • c t‖
      ≤ Real.exp (lam * t) * (Real.exp (-lam * t₂) * m +
          (A / (lam + a) * Real.exp (-(lam + a) * t + a * t₁) +
            B / (lam - b) * Real.exp (-(lam - b) * t + -b * t₂))) :=
        mul_le_mul_of_nonneg_left kt (Real.exp_pos _).le
    _ = m * (Real.exp (lam * t) * Real.exp (-lam * t₂)) +
          A * (Real.exp (lam * t) * Real.exp (-(lam + a) * t + a * t₁)) / (lam + a) +
          B * (Real.exp (lam * t) * Real.exp (-(lam - b) * t + -b * t₂)) / (lam - b) := by ring
    _ = _ := by rw [e1, e2, e3]

/-- **Negative modes** (`λ = -μ`, `μ > a`), integrated from `t₁`. -/
theorem uts_mg_mode_neg {c r : ℝ → ℂ} {t₁ t₂ a b A B m μ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : a < μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivAt c ((-μ) • c τ + r τ) τ)
    (forcing : ∀ τ ∈ Icc t₁ t₂,
      ‖r τ‖ ≤ A * Real.exp (-a * (τ - t₁)) + B * Real.exp (-b * (t₂ - τ)))
    (near : ‖c t₁‖ ≤ m) :
    ∀ t ∈ Icc t₁ t₂, ‖c t‖ ≤ m * Real.exp (-μ * (t - t₁)) +
      A * Real.exp (-a * (t - t₁)) / (μ - a) + B * Real.exp (-b * (t₂ - t)) / (μ + b) := by
  intro t ht
  have p1 : 0 < μ - a := by linarith
  have p2 : 0 < μ + b := by linarith
  have kd : ∀ τ ∈ Icc t₁ t, HasDerivAt (fun s => Real.exp (μ * s) • c s)
      (Real.exp (μ * τ) • r τ) τ := by
    intro τ hτ
    have h := uts_mg_exp_smul_hasDerivAt (μ := μ) (deriv τ ⟨hτ.1, hτ.2.trans ht.2⟩)
    convert h using 1
    rw [smul_add, smul_smul,
      show Real.exp (μ * τ) * -μ = -(μ * Real.exp (μ * τ)) by ring, neg_smul]
    abel
  have Pd : ∀ τ ∈ Icc t₁ t, HasDerivAt
      (fun s => A / (μ - a) * Real.exp ((μ - a) * s + a * t₁) +
        B / (μ + b) * Real.exp ((μ + b) * s + -b * t₂))
      (A * Real.exp ((μ - a) * τ + a * t₁) + B * Real.exp ((μ + b) * τ + -b * t₂)) τ := by
    intro τ _
    have h := ((uts_mg_exp_affine_hasDerivAt (μ - a) (a * t₁) τ).const_mul (A / (μ - a))).fun_add
      ((uts_mg_exp_affine_hasDerivAt (μ + b) (-b * t₂) τ).const_mul (B / (μ + b)))
    convert h using 1
    rw [uts_mg_cancel p1.ne', uts_mg_cancel p2.ne']
  have bd : ∀ τ ∈ Icc t₁ t, ‖Real.exp (μ * τ) • r τ‖ ≤
      A * Real.exp ((μ - a) * τ + a * t₁) + B * Real.exp ((μ + b) * τ + -b * t₂) := by
    intro τ hτ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have f := forcing τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have e1 : Real.exp (μ * τ) * Real.exp (-a * (τ - t₁)) = Real.exp ((μ - a) * τ + a * t₁) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (μ * τ) * Real.exp (-b * (t₂ - τ)) = Real.exp ((μ + b) * τ + -b * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (μ * τ) * ‖r τ‖
        ≤ Real.exp (μ * τ) * (A * Real.exp (-a * (τ - t₁)) + B * Real.exp (-b * (t₂ - τ))) :=
          mul_le_mul_of_nonneg_left f (Real.exp_pos _).le
      _ = A * (Real.exp (μ * τ) * Real.exp (-a * (τ - t₁))) +
            B * (Real.exp (μ * τ) * Real.exp (-b * (t₂ - τ))) := by ring
      _ = _ := by rw [e1, e2]
  have mvt := uts_mg_norm_sub_le_of_deriv ht.1 kd Pd bd
  have q1 : 0 ≤ A / (μ - a) * Real.exp ((μ - a) * t₁ + a * t₁) := by positivity
  have q2 : 0 ≤ B / (μ + b) * Real.exp ((μ + b) * t₁ + -b * t₂) := by positivity
  have h1 : ‖Real.exp (μ * t₁) • c t₁‖ ≤ Real.exp (μ * t₁) * m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left near (Real.exp_pos _).le
  have h2 := norm_sub_norm_le (Real.exp (μ * t) • c t) (Real.exp (μ * t₁) • c t₁)
  have kt : ‖Real.exp (μ * t) • c t‖ ≤ Real.exp (μ * t₁) * m +
      (A / (μ - a) * Real.exp ((μ - a) * t + a * t₁) +
        B / (μ + b) * Real.exp ((μ + b) * t + -b * t₂)) := by
    linarith
  have ct : ‖c t‖ = Real.exp (-μ * t) * ‖Real.exp (μ * t) • c t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add,
      show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
  rw [ct]
  have e1 : Real.exp (-μ * t) * Real.exp (μ * t₁) = Real.exp (-μ * (t - t₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-μ * t) * Real.exp ((μ - a) * t + a * t₁) = Real.exp (-a * (t - t₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-μ * t) * Real.exp ((μ + b) * t + -b * t₂) = Real.exp (-b * (t₂ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-μ * t) * ‖Real.exp (μ * t) • c t‖
      ≤ Real.exp (-μ * t) * (Real.exp (μ * t₁) * m +
          (A / (μ - a) * Real.exp ((μ - a) * t + a * t₁) +
            B / (μ + b) * Real.exp ((μ + b) * t + -b * t₂))) :=
        mul_le_mul_of_nonneg_left kt (Real.exp_pos _).le
    _ = m * (Real.exp (-μ * t) * Real.exp (μ * t₁)) +
          A * (Real.exp (-μ * t) * Real.exp ((μ - a) * t + a * t₁)) / (μ - a) +
          B * (Real.exp (-μ * t) * Real.exp ((μ + b) * t + -b * t₂)) / (μ + b) := by ring
    _ = _ := by rw [e1, e2, e3]

/-- **The zero mode**, vanishing at a minimum point of the weight. -/
theorem uts_mg_mode_zero {c r : ℝ → ℂ} {t₁ t₂ a b A B tm : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivAt c (r τ) τ)
    (forcing : ∀ τ ∈ Icc t₁ t₂,
      ‖r τ‖ ≤ A * Real.exp (-a * (τ - t₁)) + B * Real.exp (-b * (t₂ - τ)))
    (htm : tm ∈ Icc t₁ t₂)
    (minimum : ∀ t ∈ Icc t₁ t₂, utsMgWeight a b t₁ t₂ tm ≤ utsMgWeight a b t₁ t₂ t)
    (vanish : c tm = 0) :
    ∀ t ∈ Icc t₁ t₂, ‖c t‖ ≤ (A / a + B / b) * utsMgWeight a b t₁ t₂ t := by
  intro t ht
  set P : ℝ → ℝ := fun s => -A * Real.exp (-a * (s - t₁)) / a + B * Real.exp (-b * (t₂ - s)) / b
    with hP
  set P' : ℝ → ℝ := fun s => A * Real.exp (-a * (s - t₁)) + B * Real.exp (-b * (t₂ - s)) with hP'
  have Pd : ∀ τ, HasDerivAt P (P' τ) τ := by
    intro τ
    have h := ((uts_mg_exp_affine_hasDerivAt (-a) (a * t₁) τ).const_mul (-(A / a))).fun_add
      ((uts_mg_exp_affine_hasDerivAt b (-b * t₂) τ).const_mul (B / b))
    have e1 : ∀ s, Real.exp (-a * (s - t₁)) = Real.exp (-a * s + a * t₁) := fun s => by
      congr 1; ring
    have e2 : ∀ s, Real.exp (-b * (t₂ - s)) = Real.exp (b * s + -b * t₂) := fun s => by
      congr 1; ring
    have fP : P = fun s => -(A / a) * Real.exp (-a * s + a * t₁) +
        B / b * Real.exp (b * s + -b * t₂) := by
      funext s; simp only [hP, e1, e2]; ring
    rw [fP]
    convert h using 1
    simp only [hP', e1, e2]
    rw [uts_mg_cancel_neg ha.ne', uts_mg_cancel hb.ne']
  have ex := uts_mg_weight_pos a b t₁ t₂ t
  have Φt : Real.exp (-a * (t - t₁)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-b * (t₂ - t))]
  have Φt' : Real.exp (-b * (t₂ - t)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-a * (t - t₁))]
  have Φm : Real.exp (-a * (tm - t₁)) ≤ utsMgWeight a b t₁ t₂ t := by
    have h := minimum t ht
    unfold utsMgWeight at h ⊢; linarith [Real.exp_pos (-b * (t₂ - tm))]
  have Φm' : Real.exp (-b * (t₂ - tm)) ≤ utsMgWeight a b t₁ t₂ t := by
    have h := minimum t ht
    unfold utsMgWeight at h ⊢; linarith [Real.exp_pos (-a * (tm - t₁))]
  have hAa : 0 ≤ A / a := div_nonneg hA ha.le
  have hBb : 0 ≤ B / b := div_nonneg hB hb.le
  rcases le_total t tm with h | h
  · have mvt := uts_mg_norm_sub_le_of_deriv h
      (fun τ hτ => deriv τ ⟨ht.1.trans hτ.1, hτ.2.trans htm.2⟩) (fun τ _ => Pd τ)
      (fun τ hτ => forcing τ ⟨ht.1.trans hτ.1, hτ.2.trans htm.2⟩)
    rw [vanish, zero_sub, norm_neg] at mvt
    have e : P tm - P t = A / a * Real.exp (-a * (t - t₁)) - A / a * Real.exp (-a * (tm - t₁)) +
        (B / b * Real.exp (-b * (t₂ - tm)) - B / b * Real.exp (-b * (t₂ - t))) := by
      simp only [hP]; ring
    rw [e] at mvt
    have p1 : 0 ≤ A / a * Real.exp (-a * (tm - t₁)) := by positivity
    have p2 : 0 ≤ B / b * Real.exp (-b * (t₂ - t)) := by positivity
    have q1 := mul_le_mul_of_nonneg_left Φt hAa
    have q2 := mul_le_mul_of_nonneg_left Φm' hBb
    nlinarith
  · have mvt := uts_mg_norm_sub_le_of_deriv h
      (fun τ hτ => deriv τ ⟨htm.1.trans hτ.1, hτ.2.trans ht.2⟩) (fun τ _ => Pd τ)
      (fun τ hτ => forcing τ ⟨htm.1.trans hτ.1, hτ.2.trans ht.2⟩)
    rw [vanish, sub_zero] at mvt
    have e : P t - P tm = A / a * Real.exp (-a * (tm - t₁)) - A / a * Real.exp (-a * (t - t₁)) +
        (B / b * Real.exp (-b * (t₂ - t)) - B / b * Real.exp (-b * (t₂ - tm))) := by
      simp only [hP]; ring
    rw [e] at mvt
    have p1 : 0 ≤ A / a * Real.exp (-a * (t - t₁)) := by positivity
    have p2 : 0 ≤ B / b * Real.exp (-b * (t₂ - tm)) := by positivity
    have q1 := mul_le_mul_of_nonneg_left Φm hAa
    have q2 := mul_le_mul_of_nonneg_left Φt' hBb
    nlinarith

/-- `n e^{-n s} ≤ e^{-b s}` for `n ≥ 1`, `s ≥ 1`, `b ≤ 1/2`. -/
theorem uts_mg_exp_decay_harmonic {n b s : ℝ} (hn : 1 ≤ n) (hb : b ≤ 1 / 2) (hs : 1 ≤ s) :
    n * Real.exp (-n * s) ≤ Real.exp (-b * s) := by
  have h1 : n ≤ Real.exp ((n - b) * s) := by
    have := Real.add_one_le_exp ((n - b) * s)
    nlinarith
  have e : Real.exp (-n * s) = Real.exp (-b * s) * Real.exp (-((n - b) * s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, Real.exp_neg]
  have hp := Real.exp_pos ((n - b) * s)
  have hq := Real.exp_pos (-b * s)
  rw [show n * (Real.exp (-b * s) * (Real.exp ((n - b) * s))⁻¹) =
      Real.exp (-b * s) * (n / Real.exp ((n - b) * s)) by field_simp]
  have : n / Real.exp ((n - b) * s) ≤ 1 := (div_le_one hp).mpr h1
  nlinarith

/-- The positive mode bound in harmonic form on `[t₁+1, t₂-1]`. -/
theorem uts_mg_mode_pos_harmonic {t₁ t₂ a b A B m n t : ℝ}
    (ha : 0 ≤ a) (hb' : b ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hn : 1 ≤ n) (ht : t ≤ t₂ - 1) :
    m * Real.exp (-n * (t₂ - t)) + A * Real.exp (-a * (t - t₁)) / (n + a) +
        B * Real.exp (-b * (t₂ - t)) / (n - b) ≤
      (m + 2 * A + 2 * B) * utsMgWeight a b t₁ t₂ t / n := by
  have hn0 : 0 < n := by linarith
  have Φ1 : Real.exp (-a * (t - t₁)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-b * (t₂ - t))]
  have Φ2 : Real.exp (-b * (t₂ - t)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-a * (t - t₁))]
  have d := uts_mg_exp_decay_harmonic hn hb' (by linarith : (1 : ℝ) ≤ t₂ - t)
  have X : m * Real.exp (-n * (t₂ - t)) ≤ m * utsMgWeight a b t₁ t₂ t / n := by
    rw [le_div_iff₀ hn0]
    nlinarith [mul_le_mul_of_nonneg_left (d.trans Φ2) hm]
  have Y : A * Real.exp (-a * (t - t₁)) / (n + a) ≤ 2 * A * utsMgWeight a b t₁ t₂ t / n := by
    rw [div_le_div_iff₀ (by linarith) hn0]
    have h1 := mul_le_mul_of_nonneg_left Φ1 hA
    have h2 : 0 ≤ A * utsMgWeight a b t₁ t₂ t := mul_nonneg hA (uts_mg_weight_pos _ _ _ _ _).le
    have h3 : 0 ≤ A * Real.exp (-a * (t - t₁)) := by positivity
    nlinarith
  have Z : B * Real.exp (-b * (t₂ - t)) / (n - b) ≤ 2 * B * utsMgWeight a b t₁ t₂ t / n := by
    rw [div_le_div_iff₀ (by linarith) hn0]
    have h1 := mul_le_mul_of_nonneg_left Φ2 hB
    have h2 : 0 ≤ B * utsMgWeight a b t₁ t₂ t := mul_nonneg hB (uts_mg_weight_pos _ _ _ _ _).le
    have h3 : 0 ≤ B * Real.exp (-b * (t₂ - t)) := by positivity
    nlinarith
  have e : (m + 2 * A + 2 * B) * utsMgWeight a b t₁ t₂ t / n =
      m * utsMgWeight a b t₁ t₂ t / n + 2 * A * utsMgWeight a b t₁ t₂ t / n +
        2 * B * utsMgWeight a b t₁ t₂ t / n := by ring
  linarith

/-- The negative mode bound in harmonic form on `[t₁+1, t₂-1]`. -/
theorem uts_mg_mode_neg_harmonic {t₁ t₂ a b A B m μ t : ℝ}
    (ha' : a ≤ 1 / 2) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hμ : 1 ≤ μ) (ht : t₁ + 1 ≤ t) :
    m * Real.exp (-μ * (t - t₁)) + A * Real.exp (-a * (t - t₁)) / (μ - a) +
        B * Real.exp (-b * (t₂ - t)) / (μ + b) ≤
      (m + 2 * A + 2 * B) * utsMgWeight a b t₁ t₂ t / μ := by
  have hμ0 : 0 < μ := by linarith
  have Φ1 : Real.exp (-a * (t - t₁)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-b * (t₂ - t))]
  have Φ2 : Real.exp (-b * (t₂ - t)) ≤ utsMgWeight a b t₁ t₂ t := by
    unfold utsMgWeight; linarith [Real.exp_pos (-a * (t - t₁))]
  have d := uts_mg_exp_decay_harmonic hμ ha' (by linarith : (1 : ℝ) ≤ t - t₁)
  have X : m * Real.exp (-μ * (t - t₁)) ≤ m * utsMgWeight a b t₁ t₂ t / μ := by
    rw [le_div_iff₀ hμ0]
    nlinarith [mul_le_mul_of_nonneg_left (d.trans Φ1) hm]
  have Y : A * Real.exp (-a * (t - t₁)) / (μ - a) ≤ 2 * A * utsMgWeight a b t₁ t₂ t / μ := by
    rw [div_le_div_iff₀ (by linarith) hμ0]
    have h1 := mul_le_mul_of_nonneg_left Φ1 hA
    have h2 : 0 ≤ A * utsMgWeight a b t₁ t₂ t := mul_nonneg hA (uts_mg_weight_pos _ _ _ _ _).le
    have h3 : 0 ≤ A * Real.exp (-a * (t - t₁)) := by positivity
    nlinarith
  have Z : B * Real.exp (-b * (t₂ - t)) / (μ + b) ≤ 2 * B * utsMgWeight a b t₁ t₂ t / μ := by
    rw [div_le_div_iff₀ (by linarith) hμ0]
    have h1 := mul_le_mul_of_nonneg_left Φ2 hB
    have h2 : 0 ≤ B * utsMgWeight a b t₁ t₂ t := mul_nonneg hB (uts_mg_weight_pos _ _ _ _ _).le
    have h3 : 0 ≤ B * Real.exp (-b * (t₂ - t)) := by positivity
    nlinarith
  have e : (m + 2 * A + 2 * B) * utsMgWeight a b t₁ t₂ t / μ =
      m * utsMgWeight a b t₁ t₂ t / μ + 2 * A * utsMgWeight a b t₁ t₂ t / μ +
        2 * B * utsMgWeight a b t₁ t₂ t / μ := by ring
  linarith

/-- `∑_{n ∈ ℤ} 1/n² = π²/3` (the `n = 0` term is `1/0 = 0`). -/
theorem uts_mg_int_inv_sq_hasSum :
    HasSum (fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℤ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have e : (fun n : ℕ => (1 : ℝ) / ((n : ℤ) : ℝ) ^ 2) = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by
      funext n; simp
    rw [e]
    exact hasSum_zeta_two
  have h2 : HasSum (fun n : ℕ => (1 : ℝ) / ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have e1 : (fun n : ℕ => (1 : ℝ) / ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
        fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      funext n; push_cast; ring
    have e2 : Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
      simp
    rw [e1]
    rw [e2] at h
    exact h
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) h1 h2
  convert h using 1
  ring

/-- **Parseval summation with harmonic mode bounds.** -/
theorem uts_mg_sum_le_of_modes {C : ℤ → ℂ} {S X Y : ℝ} (hsum : HasSum (fun n => ‖C n‖ ^ 2) S)
    (zero : ‖C 0‖ ≤ X)
    (modes : ∀ n : ℤ, n ≠ 0 → ‖C n‖ ≤ Y / |(n : ℝ)|) :
    S ≤ X ^ 2 + 4 * Y ^ 2 := by
  have major : HasSum (fun n : ℤ => (if n = 0 then X ^ 2 else 0) + Y ^ 2 * (1 / (n : ℝ) ^ 2))
      (X ^ 2 + Y ^ 2 * (Real.pi ^ 2 / 3)) :=
    (hasSum_ite_eq (0 : ℤ) (X ^ 2)).add (uts_mg_int_inv_sq_hasSum.mul_left (Y ^ 2))
  have le := hasSum_le (fun n => by
    by_cases hn : n = 0
    · subst hn
      have e : (if (0 : ℤ) = 0 then X ^ 2 else 0) + Y ^ 2 * (1 / ((0 : ℤ) : ℝ) ^ 2) = X ^ 2 := by
        simp
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) zero 2
    · have e : (if n = 0 then X ^ 2 else 0) = 0 := by simp [hn]
      rw [e, zero_add]
      have h := modes n hn
      have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      have h2 : ‖C n‖ ^ 2 ≤ (Y / |(n : ℝ)|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [div_pow, sq_abs] at h2
      rw [mul_one_div]
      exact h2) hsum major
  have pi2 : Real.pi ^ 2 / 3 ≤ 4 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have : Y ^ 2 * (Real.pi ^ 2 / 3) ≤ Y ^ 2 * 4 := mul_le_mul_of_nonneg_left pi2 (sq_nonneg Y)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_weight_min
#print axioms TwoAxisHelicoid.uts_mg_norm_sub_le_of_deriv
#print axioms TwoAxisHelicoid.uts_mg_mode_pos
#print axioms TwoAxisHelicoid.uts_mg_mode_neg
#print axioms TwoAxisHelicoid.uts_mg_mode_zero
#print axioms TwoAxisHelicoid.uts_mg_exp_decay_harmonic
#print axioms TwoAxisHelicoid.uts_mg_mode_pos_harmonic
#print axioms TwoAxisHelicoid.uts_mg_mode_neg_harmonic
#print axioms TwoAxisHelicoid.uts_mg_int_inv_sq_hasSum
#print axioms TwoAxisHelicoid.uts_mg_sum_le_of_modes
