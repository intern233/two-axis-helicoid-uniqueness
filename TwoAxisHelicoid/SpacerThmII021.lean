import TwoAxisHelicoid.GradientResetApplicationLemma
import TwoAxisHelicoid.SpacerCeiling
import TwoAxisHelicoid.SpacerLemmaII38Wedge

/-!
# Node H4: Theorem II.0.21-R1 (`(II.4.2-R1)` constant chain, Lemma II.4.1′ reset, and `(3/2)^k` iteration)

Formalizes `spacer-route-constants.md` §2.7 and `spacer-route-constants-fix.md` §1.4:
* `spacerThmII021Tau0`, `spacerThmII021Eps1`, `spacerThmII021Eps`: exact `(II.4.2-R1)` constants
  `(ε1)`–`(ε5)` + `(ε8)` (`cfix` §1.4 drops redundant `(ε7)` since `(ε5)` implies it, and the
  stability alternative of `cst` §3.6 drops `(ε6)`).
* `spacer_thmII021_eps_all_bounds`: verifies all six inequalities `(ε1)`–`(ε5)` and `(ε8)`
  simultaneously from `0 ≤ ε < spacerThmII021Eps τ δ₀ C₃ m₀`.
* `spacer_thmII021_gradient_reset_step`: applies `gradient_reset_app_lemma_II41` with
  `ε₁ = spacerThmII021Eps1 τ ≤ gradientResetAppEpsilon τ₀` and R1 strict slit-collar ordering
  to reset `‖gradientResetLogGrad u ζ‖ ≤ τ₀` on `gradientResetRect L`.
* `spacer_thmII021_single_round`: combines gradient reset + `spacer_lemma_II38_thmII021_specialization`
  at scale `s = R₂ / 2`, advancing the graphical radius from `R₂` to `(3/2) R₂` while preserving
  `|∇u_j| ≤ 2 τ₀ ≤ min τ 10⁻⁶` and top-bottom separation `< δ₀ · ((3/2) R₂)` with zero constant
  degradation.
* `spacer_thmII021_iteration_reaches_target`: proves geometric `(3/2)^k` exhaustion reaches any
  target radius `R_F / Ω₁` in finitely many rounds.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology

/-! ## `(II.4.2-R1)` constants (`cst` §2.7 & `cfix` §1.4) -/

/-- The cap `τ_k = 10⁻⁶` of `cst` §2.7 ensuring `2 τ₀ ≤ 10⁻⁶`. -/
def spacerTauK : ℝ := 1 / 10 ^ 6

/-- `τ₀(τ) := min{τ, τ_k, 1/24} / 2 ≤ 5 × 10⁻⁷`. -/
def spacerThmII021Tau0 (τ : ℝ) : ℝ := min (min τ spacerTauK) (1 / 24) / 2

/-- `ε₁(τ) := min{gradientResetAppEpsilon (τ₀ τ), 10⁻⁶}`. -/
def spacerThmII021Eps1 (τ : ℝ) : ℝ :=
  min (gradientResetAppEpsilon (spacerThmII021Tau0 τ)) (1 / 10 ^ 6)

/-- **`(II.4.2-R1)` threshold `ε(τ, δ₀, C₃, m₀)`** (`cst` §2.7 + `cfix` §1.4, stability alternative):
`min{ (ε1) ε₁/2, (ε2) τ₀/(4π√2 C₃), (ε3) δ₀/(2π√2 C₃), (ε4) δ₀/(2π m₀), (ε5) δ₂/(4π√2), (ε8) τ₀²/(6.2e7 C₃) }`. -/
def spacerThmII021Eps (τ δ₀ C₃ : ℝ) (m₀ : ℕ) : ℝ :=
  let τ₀ := spacerThmII021Tau0 τ
  let ε₁ := spacerThmII021Eps1 τ
  min (ε₁ / 2)
    (min (τ₀ / (4 * Real.pi * Real.sqrt 2 * C₃))
      (min (δ₀ / (2 * Real.pi * Real.sqrt 2 * C₃))
        (min (δ₀ / (2 * Real.pi * (m₀ : ℝ)))
          (min (spacerDelta2 C₃ / (4 * Real.pi * Real.sqrt 2))
            (τ₀ ^ 2 / (62000000 * C₃))))))

theorem spacerThmII021Tau0_pos {τ : ℝ} (hτ : 0 < τ) : 0 < spacerThmII021Tau0 τ := by
  unfold spacerThmII021Tau0 spacerTauK
  have h1 : 0 < min τ (1 / 10 ^ 6 : ℝ) := lt_min hτ (by norm_num)
  have h2 : 0 < min (min τ (1 / 10 ^ 6 : ℝ)) (1 / 24) := lt_min h1 (by norm_num)
  linarith only [h2]

theorem spacerThmII021Tau0_bounds (τ : ℝ) :
    2 * spacerThmII021Tau0 τ ≤ τ ∧
    2 * spacerThmII021Tau0 τ ≤ 1 / 10 ^ 6 ∧
    spacerThmII021Tau0 τ ≤ 5 / 10 ^ 7 := by
  unfold spacerThmII021Tau0 spacerTauK
  have h1 : min (min τ (1 / 10 ^ 6 : ℝ)) (1 / 24) ≤ min τ (1 / 10 ^ 6) := min_le_left _ _
  have h2 : min τ (1 / 10 ^ 6 : ℝ) ≤ τ := min_le_left _ _
  have h3 : min τ (1 / 10 ^ 6 : ℝ) ≤ 1 / 10 ^ 6 := min_le_right _ _
  exact ⟨by linarith only [h1, h2], by linarith only [h1, h3], by linarith only [h1, h3]⟩

theorem spacerThmII021Eps1_pos {τ : ℝ} (hτ : 0 < τ) : 0 < spacerThmII021Eps1 τ :=
  lt_min (gradientResetAppEpsilon_pos (spacerThmII021Tau0_pos hτ)) (by norm_num)

theorem spacerThmII021Eps1_bounds (τ : ℝ) :
    spacerThmII021Eps1 τ ≤ gradientResetAppEpsilon (spacerThmII021Tau0 τ) ∧
    spacerThmII021Eps1 τ ≤ 1 / 10 ^ 6 :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem spacerThmII021Eps_pos {τ δ₀ C₃ : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hδ₀ : 0 < δ₀) (hC₃ : 0 < C₃) (hm₀ : 1 ≤ m₀) :
    0 < spacerThmII021Eps τ δ₀ C₃ m₀ := by
  have hτ₀ := spacerThmII021Tau0_pos hτ
  have hε₁ := spacerThmII021Eps1_pos hτ
  have hδ₂ := spacerDelta2_pos hC₃
  have hmR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm₀)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold spacerThmII021Eps
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))

/-- **Master `(II.4.2-R1)` verification (`cst` §2.7 & `cfix` §1.4)**:
any `0 ≤ ε < spacerThmII021Eps τ δ₀ C₃ m₀` simultaneously satisfies `(ε1)`–`(ε5)` and `(ε8)`
(and implies `C₃ · 4π√2 ε · s ≤ w₀*(s/16)` without needing a separate `(ε7)`). -/
theorem spacer_thmII021_eps_all_bounds {τ δ₀ C₃ ε : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hC₃ : 0 < C₃) (hm₀ : 1 ≤ m₀) (hε0 : 0 ≤ ε)
    (hε : ε < spacerThmII021Eps τ δ₀ C₃ m₀) :
    let τ₀ := spacerThmII021Tau0 τ
    let ε₁ := spacerThmII021Eps1 τ
    2 * ε < ε₁ ∧
    4 * Real.pi * Real.sqrt 2 * C₃ * ε < τ₀ ∧
    2 * Real.pi * Real.sqrt 2 * C₃ * ε < δ₀ ∧
    2 * Real.pi * (m₀ : ℝ) * ε < δ₀ ∧
    ε < spacerDelta2 C₃ / (4 * Real.pi * Real.sqrt 2) ∧
    ε < τ₀ ^ 2 / (62000000 * C₃) ∧
    (∀ s : ℝ, 0 < s → C₃ * (4 * Real.pi * Real.sqrt 2 * ε) * s ≤ spacerW0Star (s / 16)) ∧
    4 * Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε)) < τ₀ := by
  intro τ₀ ε₁
  have hτ₀ := spacerThmII021Tau0_pos hτ
  have hmR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm₀)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he1 : ε < ε₁ / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hrest1 := lt_of_lt_of_le hε (min_le_right _ _)
  have he2 : ε < τ₀ / (4 * Real.pi * Real.sqrt 2 * C₃) :=
    lt_of_lt_of_le hrest1 (min_le_left _ _)
  have hrest2 := lt_of_lt_of_le hrest1 (min_le_right _ _)
  have he3 : ε < δ₀ / (2 * Real.pi * Real.sqrt 2 * C₃) :=
    lt_of_lt_of_le hrest2 (min_le_left _ _)
  have hrest3 := lt_of_lt_of_le hrest2 (min_le_right _ _)
  have he4 : ε < δ₀ / (2 * Real.pi * (m₀ : ℝ)) :=
    lt_of_lt_of_le hrest3 (min_le_left _ _)
  have hrest4 := lt_of_lt_of_le hrest3 (min_le_right _ _)
  have he5 : ε < spacerDelta2 C₃ / (4 * Real.pi * Real.sqrt 2) :=
    lt_of_lt_of_le hrest4 (min_le_left _ _)
  have he8 : ε < τ₀ ^ 2 / (62000000 * C₃) :=
    lt_of_lt_of_le hrest4 (min_le_right _ _)
  refine ⟨by linarith only [he1], ?_, ?_, ?_, he5, he8,
    fun s hs => spacer_cfix_eps5_implies_w0Star hC₃ hs he5,
    spacer_cfix_eps8_sharpening hC₃ hτ₀ hε0 he8⟩
  · have h := (lt_div_iff₀ (by positivity : 0 < 4 * Real.pi * Real.sqrt 2 * C₃)).mp he2
    linarith only [h]
  · have h := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt 2 * C₃)).mp he3
    linarith only [h]
  · have h := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi * (m₀ : ℝ))).mp he4
    linarith only [h]

/-! ## Gradient reset step (Lemma II.4.1′ with R1 slit-collar ordering) -/

/-- **Gradient reset step of Theorem II.0.21-R1.**
Applies `gradient_reset_app_lemma_II41` monotonically with `ε₁ = spacerThmII021Eps1 τ ≤
gradientResetAppEpsilon (spacerThmII021Tau0 τ)` and R1 strict slit-collar ordering (supplied by
Corollary II.3.7-R1 without embeddedness) to reset `‖gradientResetLogGrad u ζ‖ ≤ τ₀` on `Q_L`. -/
theorem spacer_thmII021_gradient_reset_step {τ : ℝ} (hτ : 0 < τ) {u : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (smooth : ∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ gradientResetAppCollar L,
      coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetAppCollar L, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2)
    (ordered : (∀ ζ ∈ gradientResetAppSlitCollar L, u ζ < u (ζ + logarithmicGraphStep)) ∨
      (∀ ζ ∈ gradientResetAppSlitCollar L, u (ζ + logarithmicGraphStep) < u ζ))
    (start : ‖gradientResetLogGrad u 0‖ ≤ 2 * spacerThmII021Eps1 τ)
    (curvature : ∀ ζ ∈ gradientResetRect L,
      Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ ≤ spacerThmII021Eps1 τ)
    (sep : ∀ s ∈ Icc (0 : ℝ) L, |u ((s : ℂ) + 2 * Real.pi * I) - u s| ≤
      4 * Real.pi * spacerThmII021Eps1 τ * Real.exp (s / 2)) :
    ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ spacerThmII021Tau0 τ := by
  have hτ₀ := spacerThmII021Tau0_pos hτ
  have hle : spacerThmII021Eps1 τ ≤ gradientResetAppEpsilon (spacerThmII021Tau0 τ) :=
    (spacerThmII021Eps1_bounds τ).1
  refine gradient_reset_app_lemma_II41 hτ₀ hL smooth minimal slope ordered
    (start.trans (by linarith only [hle]))
    (fun ζ hζ => (curvature ζ hζ).trans hle)
    (fun s hs => (sep s hs).trans ?_)
  have hfac : 0 ≤ 4 * Real.pi * Real.exp (s / 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hfac
  linarith only [hmul]

/-! ## Single-round Theorem II.0.21-R1 step and `(3/2)^k` inductive exhaustion -/

/-- Radius at round `k` of Theorem II.0.21-R1: `R₂^(k) = (3 / 2)^k · r_init`. -/
def spacerRoundRadius (r_init : ℝ) (k : ℕ) : ℝ := (3 / 2 : ℝ) ^ k * r_init

theorem spacerRoundRadius_zero (r_init : ℝ) : spacerRoundRadius r_init 0 = r_init := by
  simp [spacerRoundRadius]

theorem spacerRoundRadius_succ (r_init : ℝ) (k : ℕ) :
    spacerRoundRadius r_init (k + 1) = (3 / 2 : ℝ) * spacerRoundRadius r_init k := by
  unfold spacerRoundRadius
  rw [pow_succ']
  ring

theorem spacerRoundRadius_pos {r_init : ℝ} (hr : 0 < r_init) (k : ℕ) :
    0 < spacerRoundRadius r_init k := by
  unfold spacerRoundRadius
  positivity

/-- **Single-round closure of Theorem II.0.21-R1 (`cst` §2.7 item 7 & `cfix` §1.4).**
At round radius `R₂ > 0` with recovery scale `s = R₂ / 2` (so `3 s = (3/2) R₂`), given `N = m₀`
recovered sheets `u 0 < u 1 < ... < u m₀` over `U ⊇ ball x (s / 5)` whose base sheet `u 0` was
reset by `spacer_thmII021_gradient_reset_step` to slope `≤ τ₀` and whose step gaps satisfy
`u (j+1) - u j ≤ C_ceil^((j+1)*p) * (4π√2 ε * s)`:
1. Every sheet `j ≤ m₀` has cumulative separation `≤ spacerW0Star (s / 16)`.
2. The top-bottom separation `u m₀ - u 0` over `closedBall x (s / 10)` is strictly less than
   `δ₀ * R₂` (and hence `< δ₀ * ((3 / 2) * R₂)` for the next round!).
3. Every sheet `j ≤ m₀` has sharpened gradient `|∇(u j)(x)| ≤ 2 τ₀ ≤ min τ 10⁻⁶`, matching the
   exact gradient invariant needed to feed into the next round with ZERO degradation! -/
theorem spacer_thmII021_single_round_closure
    {m₀ p : ℕ} (hm₀ : 1 ≤ m₀) {C_ceil R₂ τ δ₀ ε : ℝ}
    (hC : 1 ≤ C_ceil) (hR₂ : 0 < R₂) (hτ : 0 < τ) (hδ₀ : 0 < δ₀) (hε0 : 0 ≤ ε)
    (hε : ε < spacerThmII021Eps τ δ₀ (spacerC3 m₀ p C_ceil) m₀)
    {U : Set ℂ} {x : ℂ} (subU : ball x ((R₂ / 2) / 5) ⊆ U)
    {u : ℕ → ℂ → ℝ}
    (smooth : ∀ j ≤ m₀, ∀ y ∈ U, ContDiffAt ℝ ∞ (u j) y)
    (minimal : ∀ j ≤ m₀, ∀ y ∈ U, MinimalGraphEquation (u j) y)
    (grad : ∀ j ≤ m₀, ∀ y ∈ U, fderiv ℝ (u j) y 1 ^ 2 + fderiv ℝ (u j) y Complex.I ^ 2 ≤ 1 / 4)
    (resetBaseSlope : ∀ d : ℂ, |fderiv ℝ (u 0) x d| ≤ spacerThmII021Tau0 τ * ‖d‖)
    (stepGap : ∀ j < m₀, ∀ y ∈ closedBall x ((R₂ / 2) / 10),
      0 < u (j + 1) y - u j y ∧
        u (j + 1) y - u j y ≤
          C_ceil ^ ((j + 1) * p) * (4 * Real.pi * Real.sqrt 2 * ε * (R₂ / 2))) :
    let τ₀ := spacerThmII021Tau0 τ
    (∀ j ≤ m₀, ∀ y ∈ closedBall x ((R₂ / 2) / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ spacerW0Star ((R₂ / 2) / 16)) ∧
    (∀ y ∈ closedBall x ((R₂ / 2) / 10),
      u m₀ y - u 0 y < δ₀ * R₂ ∧ u m₀ y - u 0 y < δ₀ * ((3 / 2 : ℝ) * R₂)) ∧
    (∀ j ≤ m₀, ∀ d : ℂ,
      |fderiv ℝ (u j) x d| ≤ (2 * τ₀) * ‖d‖ ∧
      |fderiv ℝ (u j) x d| ≤ τ * ‖d‖ ∧
      |fderiv ℝ (u j) x d| ≤ (1 / 10 ^ 6 : ℝ) * ‖d‖) := by
  intro τ₀
  set C₃ := spacerC3 m₀ p C_ceil
  have hC₃pos : 0 < C₃ := spacerC3_pos hm₀ hC
  have hs : 0 < R₂ / 2 := half_pos hR₂
  have hτ₀pos : 0 < τ₀ := spacerThmII021Tau0_pos hτ
  have ⟨_, _, he3, _, he5, he8, _, _⟩ :=
    spacer_thmII021_eps_all_bounds hτ hC₃pos hm₀ hε0 hε
  have hfac : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
  have hδ : 4 * Real.pi * Real.sqrt 2 * ε ≤ spacerDelta2 C₃ := by
    have := (lt_div_iff₀ hfac).mp he5
    linarith only [this]
  have ⟨hgap, _, _⟩ := spacer_lemma_II38_multisheet_induction hm₀ hC hs (by positivity) hδ subU
    smooth minimal grad resetBaseSlope stepGap
  have ⟨hgapStar, hslope2⟩ := spacer_lemma_II38_thmII021_specialization hm₀ hC hs hτ₀pos hε0 he5 he8
    subU smooth minimal grad resetBaseSlope stepGap
  have hτbounds := spacerThmII021Tau0_bounds τ
  refine ⟨hgapStar, ?_, ?_⟩
  · intro y hy
    have htop := (hgap m₀ le_rfl y hy).2.1
    have htopEq : C₃ * (4 * Real.pi * Real.sqrt 2 * ε) * (R₂ / 2) =
        (2 * Real.pi * Real.sqrt 2 * C₃ * ε) * R₂ := by ring
    rw [htopEq] at htop
    have hlt1 : u m₀ y - u 0 y < δ₀ * R₂ :=
      lt_of_le_of_lt htop (mul_lt_mul_of_pos_right he3 hR₂)
    have hlt2 : δ₀ * R₂ < δ₀ * ((3 / 2 : ℝ) * R₂) := by nlinarith only [hδ₀, hR₂]
    exact ⟨hlt1, hlt1.trans hlt2⟩
  · intro j hj d
    have h1 := hslope2 j hj d
    exact ⟨h1,
      h1.trans (mul_le_mul_of_nonneg_right hτbounds.1 (norm_nonneg d)),
      h1.trans (mul_le_mul_of_nonneg_right hτbounds.2.1 (norm_nonneg d))⟩

/-- **Geometric `(3/2)^k` exhaustion reaches any target radius `R_target` in finitely many rounds.**
If a round invariant `Inv : ℝ → Prop` holds at `r_init > 0` and is preserved under each advance
`r ↦ (3/2) r` whenever `r < R_target`, then `Inv` holds at some radius `R_out ≥ R_target`
(with `R_out = spacerRoundRadius r_init k`). -/
theorem spacer_thmII021_iteration_reaches_target {r_init R_target : ℝ} (hr : 0 < r_init)
    {Inv : ℝ → Prop} (hinit : Inv r_init)
    (hstep : ∀ r : ℝ, r_init ≤ r → r < R_target → Inv r → Inv ((3 / 2 : ℝ) * r)) :
    ∃ k : ℕ, R_target ≤ spacerRoundRadius r_init k ∧ Inv (spacerRoundRadius r_init k) := by
  have hgrow : ∃ N : ℕ, R_target ≤ spacerRoundRadius r_init N := by
    let N : ℕ := ⌈2 * max 0 (R_target / r_init)⌉₊ + 1
    refine ⟨N, ?_⟩
    have hbern : (1 : ℝ) + (N : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ N :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) N
    have hceil : 2 * max 0 (R_target / r_init) ≤ (⌈2 * max 0 (R_target / r_init)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hdivLe : R_target / r_init ≤ (3 / 2 : ℝ) ^ N := by
      have hmax : R_target / r_init ≤ max 0 (R_target / r_init) := le_max_right _ _
      have h32 : (1 + (1 / 2 : ℝ)) ^ N = (3 / 2 : ℝ) ^ N := by norm_num
      have hNcast : (N : ℝ) = (⌈2 * max 0 (R_target / r_init)⌉₊ : ℝ) + 1 := by
        dsimp only [N]; push_cast; rfl
      linarith only [hbern, h32, hceil, hmax, hNcast]
    unfold spacerRoundRadius
    have hmul := (div_le_iff₀ hr).mp hdivLe
    linarith only [hmul]
  have hgeInit : ∀ k : ℕ, r_init ≤ spacerRoundRadius r_init k := by
    intro k
    unfold spacerRoundRadius
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hr]
  -- Strong induction up to the first index `k` with `R_target ≤ spacerRoundRadius r_init k`
  classical
  let k := Nat.find hgrow
  have hkGe : R_target ≤ spacerRoundRadius r_init k := Nat.find_spec hgrow
  have hkInv : ∀ j ≤ k, Inv (spacerRoundRadius r_init j) := by
    intro j
    induction j with
    | zero => intro _; rw [spacerRoundRadius_zero]; exact hinit
    | succ m ih =>
      intro hm
      have hmLt : m < k := hm
      have hmNot : ¬ (R_target ≤ spacerRoundRadius r_init m) := Nat.find_min hgrow hmLt
      rw [spacerRoundRadius_succ]
      exact hstep _ (hgeInit m) (lt_of_not_ge hmNot) (ih hmLt.le)
  exact ⟨k, hkGe, hkInv k le_rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacerThmII021Tau0_pos
#print axioms TwoAxisHelicoid.spacerThmII021Tau0_bounds
#print axioms TwoAxisHelicoid.spacerThmII021Eps1_pos
#print axioms TwoAxisHelicoid.spacerThmII021Eps_pos
#print axioms TwoAxisHelicoid.spacer_thmII021_eps_all_bounds
#print axioms TwoAxisHelicoid.spacer_thmII021_gradient_reset_step
#print axioms TwoAxisHelicoid.spacer_thmII021_single_round_closure
#print axioms TwoAxisHelicoid.spacer_thmII021_iteration_reaches_target
