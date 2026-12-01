import TwoAxisHelicoid.TubeTrappedHandoff
import TwoAxisHelicoid.SpacerCeiling
import TwoAxisHelicoid.SpacerLemmaII38Wedge
import TwoAxisHelicoid.SpacerThmII021

/-!
# Node H0: Theorem 0.3 Spacer-Route Assembly (even `N = 4` recovery & P7 l. 2032 rerouting)

Formalizes `spacer-route-constants.md` §2.8 & §4 and `spacer-route-constants-fix.md` §1.5, §2.6,
and §3 slips 2, 3, 4:
* `spacerThm03Tau1`, `spacerThm03Tau2`, `spacerThm03D1Prime`, `spacerThm03Omega`: exact Theorem 0.3
  constants with `τ₁ ≤ c₃ / 10⁶`, `τ₂ = spacerTau2 (spacerC3 4 p C_ceil) τ₁` (`δ₃ = 8 τ₂`),
  `d₁' = max{d₁, 2 Ω₁^(I)}`, and `Ω = max{d₁', 12 d₃ Ω₁}`.
* `spacer_thm03_box_and_IV06_bounds` (`cfix` §2.6 & §3 slip 4): box containment `a_N = 2 d₃ r₀ + 4ℓ
  < 3.99 d₃ r₀ < 4 d₃ r₀` and `(IV.0.6′)` inner ratio `> 1/4`.
* `spacer_thm03_secondary_disk_radius` (`cfix` §3 slip 2): proves `R_F^z ≥ 0.957 R₀` and
  `R_F^z / Ω₁^(I) ≥ 1.914 ζ > 1.46 ζ + 8 (ζ / 150)` at `d₁' ≥ 2 Ω₁^(I)`, ensuring the enlarged
  secondary disk contains the entire P7 rerouting loop plus its `8 r` margin.
* `spacer_thm03_N4_recovery_output`: instantiates Lemma II.3.8-R1 at even `N = 4` with `τ₂` and
  `δ₃ = 8 τ₂`, delivering `u 0 < ... < u 4` with gap `≤ w₀*(s/16)` and slope `≤ τ₁ ≤ c₃ / 10⁶`.
* `spacer_thm03_p7_margin_and_thin`: verifies EVERY margin and `(H4)` thinness inequality of
  `cst` §4.2–§4.3 for `r(x) = min (ζ / 150) (d / 32)` under `τ_G ≤ c₃ / 10⁶` and `τ_S ≤ 10⁻⁶`.
* `spacer_thm03_p7_rerouting_contradiction`: applies `f6_walls_pinch_free_chain` along the finite
  sector cover of the lifted rerouting loop `ℓ` (`cst` §4.4), deriving `S p < G₂ p` contradicting
  `G₂ p < S p < G₃ p` — eliminating CM's E-self use at l. 2025–2035.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology

/-! ## Theorem 0.3 constants (`cst` §2.8 & `cfix` §1.5, §3 slips 2–4) -/

/-- Theorem 0.3 gradient target `τ₁ := min{τ / (5 C_g), β_s / 5, d₂ / 10, c₃ / 10⁶}`. -/
def spacerThm03Tau1 (τ C_g β_s d₂ c₃ : ℝ) : ℝ :=
  min (τ / (5 * C_g)) (min (β_s / 5) (min (d₂ / 10) (c₃ / 10 ^ 6)))

/-- Theorem 0.3 inner gradient `τ₂ := spacerTau2 (spacerC3 4 p C_ceil) τ₁` (`cfix` §1.5, `N = 4`). -/
def spacerThm03Tau2 (p : ℕ) (C_ceil τ₁ : ℝ) : ℝ :=
  spacerTau2 (spacerC3 4 p C_ceil) τ₁

/-- Theorem 0.3 enlarged scale `d₁' := max{d₁, 2 Ω₁^(I)}` (`cst` §2.8, §4.1). -/
def spacerThm03D1Prime (d₁ Ω₁_I : ℝ) : ℝ := max d₁ (2 * Ω₁_I)

/-- Theorem 0.3 outer scale `Ω := max{d₁', 12 d₃ Ω₁}` (`cst` §2.8). -/
def spacerThm03Omega (d₁' d₃ Ω₁ : ℝ) : ℝ := max d₁' (12 * d₃ * Ω₁)

theorem spacerThm03Tau1_pos {τ C_g β_s d₂ c₃ : ℝ}
    (hτ : 0 < τ) (hCg : 0 < C_g) (hβ : 0 < β_s) (hd₂ : 0 < d₂) (hc₃ : 0 < c₃) :
    0 < spacerThm03Tau1 τ C_g β_s d₂ c₃ := by
  unfold spacerThm03Tau1
  exact lt_min (div_pos hτ (by positivity))
    (lt_min (div_pos hβ (by norm_num))
      (lt_min (div_pos hd₂ (by norm_num)) (div_pos hc₃ (by norm_num))))

theorem spacerThm03Tau1_le_c3_div (τ C_g β_s d₂ c₃ : ℝ) :
    spacerThm03Tau1 τ C_g β_s d₂ c₃ ≤ c₃ / 10 ^ 6 :=
  ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)

theorem spacerThm03Tau2_pos {p : ℕ} {C_ceil τ₁ : ℝ} (hC : 1 ≤ C_ceil) (hτ₁ : 0 < τ₁) :
    0 < spacerThm03Tau2 p C_ceil τ₁ :=
  spacerTau2_pos (spacerC3_pos (by norm_num) hC) hτ₁

/-- **`cfix` §2.6 & §3 slip 4**: Theorem 0.3 box containment with `4ℓ` corner smoothing and
`(IV.0.6′)` inner ratio `> 1/4`. -/
theorem spacer_thm03_box_and_IV06_bounds {d₃ r₀ ℓ : ℝ}
    (hd₃ : 0 < d₃) (hr₀ : 0 < r₀) (hℓ : ℓ ≤ d₃ * r₀ / 6) :
    2 * d₃ * r₀ + 4 * ℓ ≤ (8 / 3 : ℝ) * d₃ * r₀ ∧
    2 * d₃ * r₀ + 4 * ℓ < (399 / 100 : ℝ) * d₃ * r₀ ∧
    (399 / 100 : ℝ) * d₃ * r₀ < 4 * d₃ * r₀ ∧
    (1 / 4 : ℝ) < ((399 / 100 : ℝ) * d₃ * r₀ - (2 * d₃ * r₀ + 4 * ℓ)) /
      ((399 / 100 : ℝ) * d₃ * r₀) := by
  have hprod : 0 < d₃ * r₀ := mul_pos hd₃ hr₀
  refine ⟨by linarith only [hℓ], by linarith only [hℓ, hprod], by linarith only [hprod], ?_⟩
  rw [lt_div_iff₀ (by positivity : 0 < (399 / 100 : ℝ) * d₃ * r₀)]
  linarith only [hℓ, hprod]

/-- **`cfix` §3 slip 2**: enlarged secondary disk far radius `R_F^z ≥ 0.957 R₀` and outer
graphical radius `R_F^z / Ω₁^(I) ≥ 1.914 ζ > 1.46 ζ + 8 (ζ / 150)` at `d₁' ≥ 2 Ω₁^(I)`. -/
theorem spacer_thm03_secondary_disk_radius {R₀ Ω₁_I d₁ ζ ℓ : ℝ}
    (hR₀ : 0 < R₀) (hΩ₁ : 12 ≤ Ω₁_I) (hζpos : 0 < ζ)
    (hζ : ζ < R₀ / spacerThm03D1Prime d₁ Ω₁_I)
    (hℓ : ℓ ≤ (5 / 10 ^ 5 : ℝ) * R₀) :
    let R_Fz := (999 / 1000 : ℝ) * R₀ - ζ * (1 + 1 / 10 ^ 12) - 4 * ℓ
    (957 / 1000 : ℝ) * R₀ ≤ R_Fz ∧
    (1914 / 1000 : ℝ) * ζ < R_Fz / Ω₁_I ∧
    (146 / 100 : ℝ) * ζ + 8 * (ζ / 150) < R_Fz / Ω₁_I := by
  intro R_Fz
  have hΩpos : 0 < Ω₁_I := by linarith only [hΩ₁]
  have hd1Ge : 2 * Ω₁_I ≤ spacerThm03D1Prime d₁ Ω₁_I := le_max_right _ _
  have hd1Pos : 0 < spacerThm03D1Prime d₁ Ω₁_I := by linarith only [hΩpos, hd1Ge]
  have hζ2Ω : 2 * Ω₁_I * ζ < R₀ := by
    have h1 := (lt_div_iff₀ hd1Pos).mp hζ
    have h2 : 2 * Ω₁_I * ζ ≤ spacerThm03D1Prime d₁ Ω₁_I * ζ :=
      mul_le_mul_of_nonneg_right hd1Ge hζpos.le
    linarith only [h1, h2]
  have hζ24 : ζ < R₀ / 24 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
    nlinarith only [hΩ₁, hζpos, hζ2Ω]
  have hRFz : (957 / 1000 : ℝ) * R₀ ≤ R_Fz := by
    dsimp only [R_Fz]
    linarith only [hζ24, hℓ, hR₀]
  have hdiv : (1914 / 1000 : ℝ) * ζ < R_Fz / Ω₁_I := by
    rw [lt_div_iff₀ hΩpos]
    nlinarith only [hRFz, hζ2Ω]
  exact ⟨hRFz, hdiv, by linarith only [hdiv, hζpos]⟩

/-! ## Even `N = 4` Lemma II.3.8-R1 output for Theorem 0.3 (`cfix` §1.5) -/

/-- **Theorem 0.3 four-sheet recovery (`N = 4` even, `cfix` §1.5).**
With `τ₁ = spacerThm03Tau1 τ C_g β_s d₂ c₃` and `τ₂ = spacerThm03Tau2 p C_ceil τ₁` (`δ₃ = 8 τ₂`),
every recovered sheet `j ≤ 4` has cumulative separation `≤ w₀*(s/16)` and sharpened gradient
`≤ τ₁ ≤ c₃ / 10⁶`, feeding directly into the P7 rerouting bound! -/
theorem spacer_thm03_N4_recovery_output
    {p : ℕ} {C_ceil s τ C_g β_s d₂ c₃ : ℝ}
    (hC : 1 ≤ C_ceil) (hs : 0 < s)
    (hτ : 0 < τ) (hCg : 0 < C_g) (hβ : 0 < β_s) (hd₂ : 0 < d₂) (hc₃ : 0 < c₃)
    {U : Set ℂ} {x : ℂ} (subU : ball x (s / 5) ⊆ U)
    {u : ℕ → ℂ → ℝ}
    (smooth : ∀ j ≤ 4, ∀ y ∈ U, ContDiffAt ℝ ∞ (u j) y)
    (minimal : ∀ j ≤ 4, ∀ y ∈ U, MinimalGraphEquation (u j) y)
    (grad : ∀ j ≤ 4, ∀ y ∈ U, fderiv ℝ (u j) y 1 ^ 2 + fderiv ℝ (u j) y Complex.I ^ 2 ≤ 1 / 4)
    (baseSlope : ∀ d : ℂ,
      |fderiv ℝ (u 0) x d| ≤
        spacerThm03Tau2 p C_ceil (spacerThm03Tau1 τ C_g β_s d₂ c₃) * ‖d‖)
    (stepGap : ∀ j < 4, ∀ y ∈ closedBall x (s / 10),
      0 < u (j + 1) y - u j y ∧
        u (j + 1) y - u j y ≤
          C_ceil ^ ((j + 1) * p) *
            (8 * spacerThm03Tau2 p C_ceil (spacerThm03Tau1 τ C_g β_s d₂ c₃) * s)) :
    (∀ j ≤ 4, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ spacerW0Star (s / 16)) ∧
    (∀ j ≤ 4, ∀ d : ℂ,
      |fderiv ℝ (u j) x d| ≤ spacerThm03Tau1 τ C_g β_s d₂ c₃ * ‖d‖ ∧
      |fderiv ℝ (u j) x d| ≤ (c₃ / 10 ^ 6) * ‖d‖) := by
  set τ₁ := spacerThm03Tau1 τ C_g β_s d₂ c₃
  have hτ₁pos : 0 < τ₁ := spacerThm03Tau1_pos hτ hCg hβ hd₂ hc₃
  have ⟨hgap, hslope⟩ := spacer_lemma_II38_thm03_N4_specialization hC hs hτ₁pos subU
    smooth minimal grad baseSlope stepGap
  have hc3le : τ₁ ≤ c₃ / 10 ^ 6 := spacerThm03Tau1_le_c3_div τ C_g β_s d₂ c₃
  exact ⟨hgap, fun j hj d =>
    ⟨hslope j hj d, (hslope j hj d).trans (mul_le_mul_of_nonneg_right hc3le (norm_nonneg d))⟩⟩

/-! ## P7 l. 2032 rerouting: margins, `(H4)` thinness, and `f6_walls_pinch_free_chain` contradiction -/

/-- The P7 rerouting scale `r(x) = min{ζ / 150, d / 32}` (`cst` §4.2). -/
def spacerP7Scale (ζ d : ℝ) : ℝ := min (ζ / 150) (d / 32)

/-- **P7 margin & `(H4)` thinness verification (`cst` §4.2–§4.3).**
For `0 < c₃ ≤ 1`, `0 < ζ`, `15 d₃ r₀ < ζ`, `0 ≤ τ_G ≤ c₃ / 10⁶`, and `0 ≤ τ_S ≤ 10⁻⁶`:
1. Circle margins: `8 (ζ / 150) < (4 / 10) ζ - 5 d₃ r₀` and `(4 / 10) ζ + 8 (ζ / 150) < (46 / 100) ζ`.
2. Radial margins for `d ≥ c₃ ζ / 24`: `8 * spacerP7Scale ζ d ≤ d / 4` and `c₃ ζ / 48 < d - 8 * spacerP7Scale ζ d`.
3. A-priori `(H4)` thinness: for EVERY `d ≥ c₃ ζ / 24` and path distance `L_path ≤ (1857 / 1000) ζ`
   with `L_path ≤ d` whenever `d ≤ (2133 / 10000) ζ`:
   `2 π ζ τ_G + (τ_G + τ_S) * L_path ≤ spacerP7Scale ζ d / 100`. -/
theorem spacer_thm03_p7_margin_and_thin {c₃ ζ d₃ r₀ τ_G τ_S : ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ) (hinner : 15 * d₃ * r₀ < ζ)
    (hτG0 : 0 ≤ τ_G) (hτG : τ_G ≤ c₃ / 10 ^ 6) (hτS : τ_S ≤ 1 / 10 ^ 6) :
    (8 * (ζ / 150) < (4 / 10 : ℝ) * ζ - 5 * d₃ * r₀ ∧
      (4 / 10 : ℝ) * ζ + 8 * (ζ / 150) < (46 / 100 : ℝ) * ζ) ∧
    (∀ d : ℝ, c₃ * ζ / 24 ≤ d →
      8 * spacerP7Scale ζ d ≤ d / 4 ∧ c₃ * ζ / 48 < d - 8 * spacerP7Scale ζ d) ∧
    (∀ d L_path : ℝ, c₃ * ζ / 24 ≤ d → 0 ≤ L_path →
      (d ≤ (2133 / 10000 : ℝ) * ζ → L_path ≤ d) →
      L_path ≤ (1857 / 1000 : ℝ) * ζ →
      2 * Real.pi * ζ * τ_G + (τ_G + τ_S) * L_path ≤ spacerP7Scale ζ d / 100) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hτG1 : τ_G ≤ 1 / 10 ^ 6 := hτG.trans (div_le_div_of_nonneg_right hc₃le (by norm_num))
  refine ⟨⟨by linarith only [hinner, hζ], by linarith only [hζ]⟩, ?_, ?_⟩
  · intro d hd
    have hle : spacerP7Scale ζ d ≤ d / 32 := min_le_right _ _
    have hprod : 0 < c₃ * ζ := mul_pos hc₃pos hζ
    exact ⟨by linarith only [hle], by linarith only [hle, hd, hprod]⟩
  · intro d L_path hd hL0 hLsmall hLbig
    have hpiTauG : 2 * Real.pi * ζ * τ_G ≤ 2 * (31416 / 10000 : ℝ) * (c₃ * ζ / 10 ^ 6) := by
      have h1 : 2 * Real.pi * τ_G ≤ 2 * (31416 / 10000 : ℝ) * (c₃ / 10 ^ 6) := by
        nlinarith only [hpi, hτG0, hτG, Real.pi_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hζ.le
      linarith only [h2]
    have hsumTau : τ_G + τ_S ≤ 2 / 10 ^ 6 := by linarith only [hτG1, hτS]
    unfold spacerP7Scale
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100), le_min_iff]
    constructor
    · -- Case bounded by `ζ / 150`
      have hterm2 : (τ_G + τ_S) * L_path ≤ (2 / 10 ^ 6 : ℝ) * ((1857 / 1000 : ℝ) * ζ) :=
        mul_le_mul hsumTau hLbig hL0 (by norm_num)
      have hc3z : c₃ * ζ ≤ ζ := by nlinarith only [hc₃le, hζ]
      linarith only [hpiTauG, hterm2, hc3z, hζ]
    · -- Case bounded by `d / 32`
      rcases le_or_gt d ((2133 / 10000 : ℝ) * ζ) with hdSmall | hdBig
      · have hLd : L_path ≤ d := hLsmall hdSmall
        have hterm2 : (τ_G + τ_S) * L_path ≤ (2 / 10 ^ 6 : ℝ) * d :=
          mul_le_mul hsumTau hLd hL0 (by norm_num)
        have hc3d : c₃ * ζ ≤ 24 * d := by linarith only [hd]
        have hpiD : 2 * Real.pi * ζ * τ_G ≤ (62832 / 10 ^ 10 : ℝ) * (24 * d) := by
          have hstep : 2 * (31416 / 10000 : ℝ) * (c₃ * ζ / 10 ^ 6) ≤
              (62832 / 10 ^ 10 : ℝ) * (24 * d) := by
            have hmul := mul_le_mul_of_nonneg_left hc3d (by norm_num : (0 : ℝ) ≤ 62832 / 10 ^ 10)
            linarith only [hmul]
          exact hpiTauG.trans hstep
        have hdPos : 0 < d := lt_of_lt_of_le (div_pos (mul_pos hc₃pos hζ) (by norm_num)) hd
        linarith only [hpiD, hterm2, hdPos]
      · have hterm2 : (τ_G + τ_S) * L_path ≤ (2 / 10 ^ 6 : ℝ) * ((1857 / 1000 : ℝ) * ζ) :=
          mul_le_mul hsumTau hLbig hL0 (by norm_num)
        have hc3z : c₃ * ζ ≤ ζ := by nlinarith only [hc₃le, hζ]
        linarith only [hpiTauG, hterm2, hc3z, hdBig, hζ]

/-- **P7 l. 2032 rerouting contradiction via `f6_walls_pinch_free_chain` (`cst` §4.4).**
Along a finite chain of `n` sectors covering the lifted rerouting loop `ℓ` from `p` (where
`u₁ 0 = S`, `u₃ 0 = G₃`, `S p < G₃ p`, and `Σ` is trapped between `S` and `G₃` at `p`) back to
`p` on the adjacent sheet (`u₁ n = S`, `u₃ n = G₂`), `f6_walls_pinch_free_chain` propagates strict
ordering `S p < G₂ p`, contradicting the initial order `G₂ p < S p`! -/
theorem spacer_thm03_p7_rerouting_contradiction
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : ℕ → Set ℂ} {u₁ u₃ : ℕ → ℂ → ℝ} {δ : ℕ → ℝ}
    {V : ℕ → Set ℂ} {r : ℕ → ℂ → ℝ} {n : ℕ}
    (walls : ∀ i ≤ n, TrappedWalls Y (U i) (u₁ i) (u₃ i) (δ i))
    (scale : ∀ i ≤ n, TrappedScale Y (U i) (u₁ i) (u₃ i) (V i) (r i))
    (connected : ∀ i ≤ n, IsPreconnected (V i))
    {p : ℂ} (hp₀ : p ∈ V 0) (hpN : p ∈ V n)
    {S G₂ G₃ : ℂ → ℝ}
    (startWalls : u₁ 0 p = S p ∧ u₃ 0 p = G₃ p)
    (endWalls : u₁ n p = S p ∧ u₃ n p = G₂ p)
    (sandwich : G₂ p < S p ∧ S p < G₃ p)
    (present : TrappedPresence Y (U 0) (u₁ 0) (u₃ 0) p (r 0 p))
    (x : ℕ → ℂ) (ρ : ℕ → ℝ)
    (handoff : ∀ i < n, x i ∈ V i ∧ x i ∈ V (i + 1) ∧ r i (x i) ≤ ρ i ∧
      r i (x i) ≤ 2 * r (i + 1) (x i) ∧
      ∀ z ∈ ball (x i) (ρ i), z ∈ U (i + 1) ∧ u₁ i z = u₁ (i + 1) z ∧ u₃ i z = u₃ (i + 1) z) :
    False := by
  have hord0 : u₁ 0 p < u₃ 0 p := by rw [startWalls.1, startWalls.2]; exact sandwich.2
  have hchain := f6_walls_pinch_free_chain walls scale connected hp₀ hord0 present x ρ handoff
  have hordN : u₁ n p < u₃ n p := (hchain n le_rfl p hpN).1
  rw [endWalls.1, endWalls.2] at hordN
  exact lt_asymm sandwich.1 hordN

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacerThm03Tau1_pos
#print axioms TwoAxisHelicoid.spacerThm03Tau2_pos
#print axioms TwoAxisHelicoid.spacer_thm03_box_and_IV06_bounds
#print axioms TwoAxisHelicoid.spacer_thm03_secondary_disk_radius
#print axioms TwoAxisHelicoid.spacer_thm03_N4_recovery_output
#print axioms TwoAxisHelicoid.spacer_thm03_p7_margin_and_thin
#print axioms TwoAxisHelicoid.spacer_thm03_p7_rerouting_contradiction
