import TwoAxisHelicoid.UTSMinimalGraph
import TwoAxisHelicoid.UTSMinimalGraphJump

/-!
# The CM7 replacements: Lemma 1.8′ and Corollary 1.14′ (UTS, §4)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §1.2–1.3 and §4.

From Theorem UTS-M (`uts_mg_uniform`):
* `uts_mg_gradient_transport` (**Lemma 1.8′**, CM IV l.1438–1450 use (N2)): for two points of
  the inner window, `|v(z) - v(z')| ≤ C(1+Λ/κ)ε₀ (Φ(Re z) + Φ(Re z'))`;
* `uts_mg_normalized_decay` (**Corollary 1.14′**, CM IV l.1322–1330 use (N1)): if
  `v(z_n) = 0` at an inner-window point, `|v(z)| ≤ C(1+Λ/κ)ε₀ (Φ(Re z) + Φ(Re z_n))`;
  `uts_mg_normalized_decay_inner` is the one-sided form used at l.1322: for `a ≤ b` and
  `Re z ≤ Re z_n ≤ (t₁+t₂)/2`, `|v(z)| ≤ 4C(1+Λ/κ)ε₀ e^{-a(Re z - t₁)}`, i.e.
  `|∇u(ρ,θ)| ≤ C_a (s/ρ)^a` with `s = e^{t₁}`;
* `uts_mg_weight_radius`: `Φ(log ρ) = (ρ/R₂)^b + (R₁/ρ)^a` for `R_i = e^{t_i}`.

`uts_mg_uniform_of_growth` combines UTS-M with Theorem 2.2 (`uts_mg_jump_decay`): the jump
hypothesis is derived from the repository's dyadic sublinear growth of the separation
(`sublinear_sep_multiscale_growth`, `α = 1/2`) and the linear estimate between the sheets
(`sublinear_sep_sheet_grad_estimate`), giving the theorem with `a = 1/2`, `Λ = 4π C_S`,
for the window centred at `θc = 2πℓ + 2π`, whose jump strip lies in the `ℓ`-th sheet.

Not covered here (paper level, study §4): the choice of CM's constants (`ε_g`, `N_g`,
`C_U`, `K_δ`, `β₀`), CM's frame alignment (Cor III.1.3, Prop III.2.2 "without a rotation"),
and the thin-slab tilt corollary Cor 4.4 (it needs cm4in Lemma 4.3).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Complex
open scoped Topology ContDiff

/-- The weight in radius form: `Φ(log ρ) = (ρ/e^{t₂})^b + (e^{t₁}/ρ)^a`. -/
theorem uts_mg_weight_radius (a b t₁ t₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    utsMgWeight a b t₁ t₂ (Real.log ρ) =
      (ρ / Real.exp t₂) ^ b + (Real.exp t₁ / ρ) ^ a := by
  unfold utsMgWeight
  rw [Real.rpow_def_of_pos (div_pos hρ (Real.exp_pos _)),
    Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hρ), Real.log_div hρ.ne' (Real.exp_pos _).ne',
    Real.log_div (Real.exp_pos _).ne' hρ.ne', Real.log_exp, Real.log_exp]
  congr 1 <;> congr 1 <;> ring

/-- **Lemma 1.8′ (gradient transport between radii).** -/
theorem uts_mg_gradient_transport {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hΛ : 0 ≤ Λ)
    (long : t₁ + 4 ≤ t₂) (hε : 0 < ε₀) (small : ε₀ ≤ 1 / 3)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ min a b)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u z‖ ≤ ε₀)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁)))
    {z z' : ℂ} (h1 : t₁ + 1 ≤ z.re) (h2 : z.re ≤ t₂ - 1) (h3 : |z.im - θc| ≤ Real.pi)
    (h1' : t₁ + 1 ≤ z'.re) (h2' : z'.re ≤ t₂ - 1) (h3' : |z'.im - θc| ≤ Real.pi) :
    ‖utsMgSlope u z - utsMgSlope u z'‖ ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ *
      (utsMgWeight a b t₁ t₂ z.re + utsMgWeight a b t₁ t₂ z'.re) := by
  obtain ⟨V, -, -, hb2⟩ := uts_mg_uniform ha ha' hb hb' hΛ long hε small tiny smooth minimal
    slope jump
  have e1 := hb2 z h1 h2 h3
  have e2 := hb2 z' h1' h2' h3'
  have n1 : 0 ≤ utsMgHess u z := norm_nonneg _
  have n2 : 0 ≤ utsMgHess u z' := norm_nonneg _
  calc ‖utsMgSlope u z - utsMgSlope u z'‖ ≤ ‖utsMgSlope u z - V‖ + ‖V - utsMgSlope u z'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖utsMgSlope u z - V‖ + ‖utsMgSlope u z' - V‖ := by rw [norm_sub_rev V]
    _ ≤ _ := by nlinarith

/-- **Corollary 1.14′ (decay after normalization).** -/
theorem uts_mg_normalized_decay {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hΛ : 0 ≤ Λ)
    (long : t₁ + 4 ≤ t₂) (hε : 0 < ε₀) (small : ε₀ ≤ 1 / 3)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ min a b)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u z‖ ≤ ε₀)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁)))
    {zn : ℂ} (n1 : t₁ + 1 ≤ zn.re) (n2 : zn.re ≤ t₂ - 1) (n3 : |zn.im - θc| ≤ Real.pi)
    (normal : utsMgSlope u zn = 0)
    {z : ℂ} (h1 : t₁ + 1 ≤ z.re) (h2 : z.re ≤ t₂ - 1) (h3 : |z.im - θc| ≤ Real.pi) :
    ‖utsMgSlope u z‖ ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ *
      (utsMgWeight a b t₁ t₂ z.re + utsMgWeight a b t₁ t₂ zn.re) := by
  have h := uts_mg_gradient_transport ha ha' hb hb' hΛ long hε small tiny smooth minimal slope
    jump h1 h2 h3 n1 n2 n3
  rwa [normal, sub_zero] at h

/-- The weight on the inner half: `Φ(t) ≤ 2 e^{-a(t-t₁)}` for `t ≤ (t₁+t₂)/2`, `a ≤ b`. -/
theorem uts_mg_weight_inner_half {a b t₁ t₂ t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht₁ : t₁ ≤ t)
    (ht : t ≤ (t₁ + t₂) / 2) :
    utsMgWeight a b t₁ t₂ t ≤ 2 * Real.exp (-a * (t - t₁)) := by
  unfold utsMgWeight
  have k1 : a * (t - t₁) ≤ a * (t₂ - t) := mul_le_mul_of_nonneg_left (by linarith) ha
  have k2 : a * (t₂ - t) ≤ b * (t₂ - t) := mul_le_mul_of_nonneg_right hab (by linarith)
  have := Real.exp_le_exp.mpr (show -b * (t₂ - t) ≤ -a * (t - t₁) by linarith)
  linarith

/-- **Corollary 1.14′, one-sided form (CM IV l.1322, (N1)).** If `v(z_n) = 0` with
`Re z ≤ Re z_n ≤ (t₁+t₂)/2` and `a ≤ b`, then `|v(z)| ≤ 4C(1+Λ/κ)ε₀ e^{-a(Re z - t₁)}`. -/
theorem uts_mg_normalized_decay_inner {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hab : a ≤ b) (hΛ : 0 ≤ Λ)
    (long : t₁ + 4 ≤ t₂) (hε : 0 < ε₀) (small : ε₀ ≤ 1 / 3)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ min a b)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u z‖ ≤ ε₀)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁)))
    {zn : ℂ} (n2 : zn.re ≤ (t₁ + t₂) / 2) (n3 : |zn.im - θc| ≤ Real.pi)
    (normal : utsMgSlope u zn = 0)
    {z : ℂ} (h1 : t₁ + 1 ≤ z.re) (hz : z.re ≤ zn.re) (h3 : |z.im - θc| ≤ Real.pi) :
    ‖utsMgSlope u z‖ ≤ 4 * utsMgConstant * (1 + Λ / min a b) * ε₀ *
      Real.exp (-a * (z.re - t₁)) := by
  have hmid : (t₁ + t₂) / 2 ≤ t₂ - 1 := by linarith
  have h := uts_mg_normalized_decay ha ha' hb hb' hΛ long hε small tiny smooth minimal slope jump
    (h1.trans hz) (n2.trans hmid) n3 normal h1 (hz.trans (n2.trans hmid)) h3
  have w1 := uts_mg_weight_inner_half (t₂ := t₂) ha.le hab (by linarith) (hz.trans n2)
  have w2 := uts_mg_weight_inner_half (t₂ := t₂) ha.le hab (by linarith) n2
  have mono : Real.exp (-a * (zn.re - t₁)) ≤ Real.exp (-a * (z.re - t₁)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hC := uts_mg_constant_pos
  have hκ : 0 < min a b := lt_min ha hb
  have hX : 0 ≤ 1 + Λ / min a b := by have := div_nonneg hΛ hκ.le; linarith
  have hK : 0 ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ := by positivity
  calc ‖utsMgSlope u z‖ ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ *
        (utsMgWeight a b t₁ t₂ z.re + utsMgWeight a b t₁ t₂ zn.re) := h
    _ ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ *
        (2 * Real.exp (-a * (z.re - t₁)) + 2 * Real.exp (-a * (z.re - t₁))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        linarith
    _ = _ := by ring

/-- **UTS-M with the jump hypothesis from the dyadic sublinear growth.** The constant `N` is
the one of `uts_mg_jump_decay`. The window is centred at `θc = 2πℓ + 2π`; its jump strip
`|θ - (2πℓ + π)| ≤ 1` lies in the `ℓ`-th sheet. -/
theorem uts_mg_uniform_of_growth :
    ∃ N : ℝ, 10 < N ∧ ∀ (u : ℂ → ℝ) (R₀ ε₀ t₁ t₂ b : ℝ) (k : ℕ) (ℓ : ℤ),
      0 < R₀ → Real.log R₀ ≤ t₁ → t₂ ≤ Real.log (2 ^ (k + 1) * R₀) →
      0 < b → b ≤ 1 / 2 → t₁ + 4 ≤ t₂ → 0 < ε₀ → ε₀ ≤ 1 / 3 →
      ε₀ ^ 2 * utsMgTinyConstant ≤ min (1 / 2) b →
      (∀ j : ℕ, j ≤ k →
        SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
            (sublinearSepGraphRegion (2 ^ j * R₀) N) ∧
          ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) N,
            0 < sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z) →
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε₀) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ContDiffAt ℝ ∞ u z) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi),
        coordinateMeanCurvature (logarithmicGraph u) z = 0) →
      (∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ‖utsMgSlope u z‖ ≤ ε₀) →
      ∃ V : ℂ, ‖V‖ ≤ ε₀ ∧
        (∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
          utsMgHess u z ≤ utsMgConstant *
            (1 + 4 * Real.pi * sublinearSepSheetGradientConstant / min (1 / 2) b) * ε₀ *
              utsMgWeight (1 / 2) b t₁ t₂ z.re) ∧
        (∀ z : ℂ, t₁ + 1 ≤ z.re → z.re ≤ t₂ - 1 →
          |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
          ‖utsMgSlope u z - V‖ + utsMgHess u z ≤ utsMgConstant *
            (1 + 4 * Real.pi * sublinearSepSheetGradientConstant / min (1 / 2) b) * ε₀ *
              utsMgWeight (1 / 2) b t₁ t₂ z.re) := by
  obtain ⟨N, hN, decay⟩ := uts_mg_jump_decay
  refine ⟨N, hN, ?_⟩
  intro u R₀ ε₀ t₁ t₂ b k ℓ hR ht₁ ht₂ hb hb' long hε small tiny hyp base smooth minimal slope
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hC := sublinearSepSheetGradientConstant_pos
  apply uts_mg_uniform (a := 1 / 2) (Λ := 4 * Real.pi * sublinearSepSheetGradientConstant)
    (by norm_num) le_rfl hb hb' (by positivity) long hε small tiny smooth minimal slope
  intro z hz1 hz2 hz3
  have hz3' := abs_le.mp hz3
  have d := decay R₀ ε₀ u k ℓ hR hyp base z (ht₁.trans hz1) (hz2.trans ht₂)
    (by linarith) (by linarith)
  exact uts_mg_jump_hypothesis ht₁ d hε.le

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_weight_radius
#print axioms TwoAxisHelicoid.uts_mg_gradient_transport
#print axioms TwoAxisHelicoid.uts_mg_normalized_decay
#print axioms TwoAxisHelicoid.uts_mg_weight_inner_half
#print axioms TwoAxisHelicoid.uts_mg_normalized_decay_inner
#print axioms TwoAxisHelicoid.uts_mg_uniform_of_growth
