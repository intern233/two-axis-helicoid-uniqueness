import TwoAxisHelicoid.GradientResetApplicationCM4
import TwoAxisHelicoid.GradientResetApplicationJump

/-!
# Gradient reset applications, part 4: Lemma II.4.1′ (replacement for CM I Lemma II.4.1)

Task key `gr2`; study `audit/independent-annals-20261127/gradient-reset-study.md`, §2.4 and §4.2.

CM I Lemma II.4.1 (CM I l. 1574–1599): given `τ₀ > 0` there is `0 < ε₁ < 1/24` such that a graph
`Σ^{0,2π}_{1,r₃}` of `u` with `|∇u| ≤ 1/12`, `|u| + |∇u| ≤ 2ε₁` on `Σ^{0,2π}_{1,1}`,
`|A| ≤ ε₁/r` and separation `≤ 4πε₁ t^{1/2}` over `∂D_t` has `|∇u| ≤ τ₀`. CM's proof uses that
"Σ is a graph over a larger set in P" (the collar), the separation bound and elliptic estimates
to bound the jump of `∇u` along the slit, and then [CM9] Thm 3.36. Here [CM9] is replaced by
Theorem GR (`gradient_reset_slit_annulus`) and the collar is an explicit hypothesis.

In log-polar coordinates (`ζ = s + iθ`, `ρ = e^s`, `v = gradientResetLogGrad u = ∇u`,
`L = log r₃`), **Lemma II.4.1′** (`gradient_reset_app_lemma_II41`) assumes:
* (collar) `u` is smooth with minimal log-graph on `N = gradientResetAppCollar L =
  {-1 < s < L + 1, -1 < θ < 2π + 1}`, with `|v| ≤ 1/2` on `N`;
* (order) the sheets beside the slit are strictly ordered on
  `gradientResetAppSlitCollar L = {-1 < s < L + 1, -1 < θ < 1}`, either way
  (from embeddedness by `gradient_reset_app_sheet_order_of_embedded`, or from R1 /
  `f6_walls_pinch_free` in the spacer route);
* `|v(0)| ≤ 2ε₁` (CM: `|∇u| ≤ 2ε₁` on the unit circle);
* `ρ √(-K) ≤ ε₁` on `Q_L` (CM: `|A| ≤ ε₁/r`; `√(-K) = |A|/√2` on a minimal surface);
* `|w(s)| = |u(s + 2πi) - u(s)| ≤ 4πε₁ e^{s/2}` for `0 ≤ s ≤ L` (CM's separation bound);

and concludes `|v| ≤ τ₀` on `Q_L = S^{0,2π}_{1,r₃}`, for the explicit
`ε₁ = gradientResetAppEpsilon τ₀ = (min τ₀ 1 / (4000 κ))²`, `κ = 1892 + 1080 K`,
`K = gradientResetAppJumpConstant`. CM's `|∇u| ≤ 1/12` on `Q_L` is not needed.

Proof (study §4.2): (a) `|∂_θ v| ≤ 7 ρ √(-K) ≤ 7 ε₁` (`gradient_reset_app_angular_of_curvature`);
(b) `J(s) ≤ K √ε₁ e^{-s/4}` (`gradient_reset_app_jump_bound`), so `∫₀^L J ≤ 4 K √ε₁`;
(c) Theorem GR with `α = 7ε₁ + 4K√ε₁ ≤ 1/4000` gives `|v| ≤ 2ε₁ + 270 α ≤ τ₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The collar `N = {-1 < s < L + 1, -1 < θ < 2π + 1}` of the slit annulus `Q_L`. -/
def gradientResetAppCollar (L : ℝ) : Set ℂ :=
  {ζ | -1 < ζ.re ∧ ζ.re < L + 1 ∧ -1 < ζ.im ∧ ζ.im < 2 * Real.pi + 1}

/-- The part `{-1 < s < L + 1, -1 < θ < 1}` of the collar beside the lower edge of the slit;
its translate by `2πi` is the part beside the upper edge. -/
def gradientResetAppSlitCollar (L : ℝ) : Set ℂ :=
  {ζ | -1 < ζ.re ∧ ζ.re < L + 1 ∧ -1 < ζ.im ∧ ζ.im < 1}

theorem mem_gradientResetAppCollar {L : ℝ} {ζ : ℂ} :
    ζ ∈ gradientResetAppCollar L ↔
      -1 < ζ.re ∧ ζ.re < L + 1 ∧ -1 < ζ.im ∧ ζ.im < 2 * Real.pi + 1 := Iff.rfl

theorem mem_gradientResetAppSlitCollar {L : ℝ} {ζ : ℂ} :
    ζ ∈ gradientResetAppSlitCollar L ↔ -1 < ζ.re ∧ ζ.re < L + 1 ∧ -1 < ζ.im ∧ ζ.im < 1 :=
  Iff.rfl

theorem gradient_reset_app_ball_re_im {ζ z : ℂ} (hz : z ∈ ball ζ 1) :
    |z.re - ζ.re| < 1 ∧ |z.im - ζ.im| < 1 := by
  have h : ‖z - ζ‖ < 1 := by rw [← dist_eq_norm]; exact hz
  constructor
  · rw [← sub_re]; exact (abs_re_le_norm _).trans_lt h
  · rw [← sub_im]; exact (abs_im_le_norm _).trans_lt h

/-- The unit log-disk around every point of `Q_L` lies in the collar. -/
theorem gradient_reset_app_ball_subset_collar {L : ℝ} {ζ : ℂ} (hζ : ζ ∈ gradientResetRect L) :
    ball ζ 1 ⊆ gradientResetAppCollar L := by
  intro z hz
  obtain ⟨h1, h2⟩ := gradient_reset_app_ball_re_im hz
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  obtain ⟨b1, b2⟩ := abs_lt.mp h2
  exact ⟨by linarith [hζ.1], by linarith [hζ.2.1], by linarith [hζ.2.2.1],
    by linarith [hζ.2.2.2]⟩

theorem gradient_reset_app_rect_subset_collar {L : ℝ} {ζ : ℂ} (hζ : ζ ∈ gradientResetRect L) :
    ζ ∈ gradientResetAppCollar L :=
  gradient_reset_app_ball_subset_collar hζ (mem_ball_self one_pos)

/-- The unit log-disk around a bottom-edge point lies in the slit collar. -/
theorem gradient_reset_app_ball_subset_slitCollar {L s : ℝ} (hs : s ∈ Icc (0:ℝ) L) :
    ball (s : ℂ) 1 ⊆ gradientResetAppSlitCollar L := by
  intro z hz
  obtain ⟨h1, h2⟩ := gradient_reset_app_ball_re_im hz
  rw [ofReal_re] at h1
  rw [ofReal_im] at h2
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  obtain ⟨b1, b2⟩ := abs_lt.mp h2
  exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith, by linarith⟩

/-- The unit log-disk around a top-edge point lies in the collar. -/
theorem gradient_reset_app_ball_top_subset_collar {L s : ℝ} (hs : s ∈ Icc (0:ℝ) L) :
    ball ((s : ℂ) + 2 * Real.pi * I) 1 ⊆ gradientResetAppCollar L := by
  intro z hz
  obtain ⟨h1, h2⟩ := gradient_reset_app_ball_re_im hz
  have hre : ((s : ℂ) + 2 * Real.pi * I).re = s := by simp
  have him : ((s : ℂ) + 2 * Real.pi * I).im = 2 * Real.pi := by simp
  rw [hre] at h1
  rw [him] at h2
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  obtain ⟨b1, b2⟩ := abs_lt.mp h2
  exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith [Real.pi_pos], by linarith⟩

theorem gradient_reset_app_slitCollar_subset {L : ℝ} :
    gradientResetAppSlitCollar L ⊆ gradientResetAppCollar L := fun _ h =>
  ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2, Real.pi_pos]⟩

theorem gradient_reset_app_slitCollar_step {L : ℝ} {ζ : ℂ}
    (h : ζ ∈ gradientResetAppSlitCollar L) : ζ + logarithmicGraphStep ∈ gradientResetAppCollar L := by
  have hre : (ζ + logarithmicGraphStep).re = ζ.re := by simp [logarithmicGraphStep]
  have him : (ζ + logarithmicGraphStep).im = ζ.im + 2 * Real.pi := by simp [logarithmicGraphStep]
  rw [mem_gradientResetAppCollar, hre, him]
  exact ⟨h.1, h.2.1, by linarith [h.2.2.1, Real.pi_pos], by linarith [h.2.2.2]⟩

theorem gradient_reset_app_slitCollar_convex (L : ℝ) : Convex ℝ (gradientResetAppSlitCollar L) := by
  have h := ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt (L + 1))).inter
    ((convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt 1))
  convert h using 1
  ext ζ
  simp only [mem_gradientResetAppSlitCollar, mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- **The order of the sheets beside the slit from embeddedness** (E-self; in the spacer route
the order comes from R1 instead and is passed to `gradient_reset_app_lemma_II41` directly). -/
theorem gradient_reset_app_sheet_order_of_embedded {u : ℂ → ℝ} {L : ℝ}
    (smooth : ∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u ζ)
    (embedded : InjOn (logarithmicGraph u) (gradientResetAppCollar L)) :
    (∀ ζ ∈ gradientResetAppSlitCollar L, u ζ < u (ζ + logarithmicGraphStep)) ∨
      (∀ ζ ∈ gradientResetAppSlitCollar L, u (ζ + logarithmicGraphStep) < u ζ) := by
  have hsub : gradientResetAppSlitCollar L ∪
      (fun z => z + logarithmicGraphStep) '' gradientResetAppSlitCollar L ⊆
        gradientResetAppCollar L := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact gradient_reset_app_slitCollar_subset hz
    · exact gradient_reset_app_slitCollar_step hw
  exact embedded_logarithmic_graph_sheet_order (gradient_reset_app_slitCollar_convex L).isPreconnected
    (fun z hz => (smooth z (hsub hz)).continuousAt.continuousWithinAt) (embedded.mono hsub)

/-- `κ = 1892 + 1080 K`. -/
def gradientResetAppKappa : ℝ := 1892 + 1080 * gradientResetAppJumpConstant

/-- `δ(τ₀) = min τ₀ 1 / (4000 κ)`. -/
def gradientResetAppDelta (τ₀ : ℝ) : ℝ := min τ₀ 1 / (4000 * gradientResetAppKappa)

/-- **The constant of Lemma II.4.1′**: `ε₁(τ₀) = δ(τ₀)²`. -/
def gradientResetAppEpsilon (τ₀ : ℝ) : ℝ := gradientResetAppDelta τ₀ ^ 2

theorem gradientResetAppKappa_ge : 1892 ≤ gradientResetAppKappa := by
  have hK := gradientResetAppJumpConstant_pos
  unfold gradientResetAppKappa
  linarith

theorem gradientResetAppDelta_pos {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : 0 < gradientResetAppDelta τ₀ := by
  have hκ := gradientResetAppKappa_ge
  have hm : 0 < min τ₀ 1 := lt_min hτ₀ one_pos
  unfold gradientResetAppDelta
  exact div_pos hm (by linarith)

/-- `κ δ = min τ₀ 1 / 4000`. -/
theorem gradientResetAppKappa_mul_delta (τ₀ : ℝ) :
    gradientResetAppKappa * gradientResetAppDelta τ₀ = min τ₀ 1 / 4000 := by
  have hκ := gradientResetAppKappa_ge
  have h4 : 4000 * gradientResetAppKappa ≠ 0 := by positivity
  have e := div_mul_cancel₀ (min τ₀ 1) h4
  unfold gradientResetAppDelta
  linarith

theorem gradientResetAppDelta_le {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : gradientResetAppDelta τ₀ ≤ 1 / 4000 := by
  have hκ := gradientResetAppKappa_ge
  have hδ := gradientResetAppDelta_pos hτ₀
  have e := gradientResetAppKappa_mul_delta τ₀
  have hm : min τ₀ 1 ≤ 1 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hκ hδ.le]

theorem gradientResetAppEpsilon_pos {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : 0 < gradientResetAppEpsilon τ₀ :=
  pow_pos (gradientResetAppDelta_pos hτ₀) 2

theorem gradientResetAppEpsilon_lt {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : gradientResetAppEpsilon τ₀ < 1 / 24 := by
  have hδ := gradientResetAppDelta_pos hτ₀
  have hδ1 := gradientResetAppDelta_le hτ₀
  unfold gradientResetAppEpsilon
  nlinarith

/-- **Lemma II.4.1′** (replacement for CM I Lemma II.4.1, study §2.4): with the collar and the
order of the sheets beside the slit as explicit hypotheses, and `ε₁ = gradientResetAppEpsilon τ₀`,
`|v(0)| ≤ 2ε₁`, `ρ √(-K) ≤ ε₁` on `Q_L` and `|w(s)| ≤ 4πε₁ e^{s/2}` give `|v| ≤ τ₀` on `Q_L`. -/
theorem gradient_reset_app_lemma_II41 {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {u : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (smooth : ∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ gradientResetAppCollar L,
      coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetAppCollar L, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2)
    (ordered : (∀ ζ ∈ gradientResetAppSlitCollar L, u ζ < u (ζ + logarithmicGraphStep)) ∨
      (∀ ζ ∈ gradientResetAppSlitCollar L, u (ζ + logarithmicGraphStep) < u ζ))
    (start : ‖gradientResetLogGrad u 0‖ ≤ 2 * gradientResetAppEpsilon τ₀)
    (curvature : ∀ ζ ∈ gradientResetRect L,
      Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ ≤ gradientResetAppEpsilon τ₀)
    (sep : ∀ s ∈ Icc (0:ℝ) L, |u ((s : ℂ) + 2 * Real.pi * I) - u s| ≤
      4 * Real.pi * gradientResetAppEpsilon τ₀ * Real.exp (s / 2)) :
    ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ τ₀ := by
  -- constants
  have hK := gradientResetAppJumpConstant_pos
  have hκ := gradientResetAppKappa_ge
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = gradientResetAppDelta τ₀ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact gradientResetAppDelta_pos hτ₀
  have hδ1 : δ ≤ 1 / 4000 := by rw [hδdef]; exact gradientResetAppDelta_le hτ₀
  have hκδ : gradientResetAppKappa * δ = min τ₀ 1 / 4000 := by
    rw [hδdef]; exact gradientResetAppKappa_mul_delta τ₀
  have hmτ : min τ₀ 1 ≤ τ₀ := min_le_left _ _
  have hm1 : min τ₀ 1 ≤ 1 := min_le_right _ _
  have hεδ : gradientResetAppEpsilon τ₀ = δ ^ 2 := by rw [gradientResetAppEpsilon, hδdef]
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hKδ : 0 ≤ gradientResetAppJumpConstant * δ := by positivity
  rw [hεδ] at start curvature sep
  obtain ⟨α, hαdef⟩ : ∃ α, α = 7 * δ ^ 2 + 4 * gradientResetAppJumpConstant * δ := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; positivity
  have hακ : α ≤ gradientResetAppKappa * δ := by
    rw [hαdef]; unfold gradientResetAppKappa; nlinarith
  have hαsmall : α ≤ 1 / 4000 := by linarith
  -- the domain of Theorem GR is the collar
  have hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ gradientResetAppCollar L :=
    fun ζ hζ => gradient_reset_app_ball_subset_collar hζ
  have inN : ∀ ζ ∈ gradientResetRect L, ζ ∈ gradientResetAppCollar L :=
    fun ζ hζ => gradient_reset_app_rect_subset_collar hζ
  -- (a) the angular bound from the curvature
  have angular : ∀ ζ ∈ gradientResetRect L, ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ α := by
    intro ζ hζ
    have h := gradient_reset_app_angular_of_curvature (fun z hz => smooth z (hU ζ hζ hz))
      (fun z hz => minimal z (hU ζ hζ hz)) (slope ζ (inN ζ hζ))
    have hc := curvature ζ hζ
    rw [hαdef]
    linarith
  -- (b) the jump at each bottom-edge point
  have hε1 : δ ^ 2 ≤ 1 / 1024 := by linarith
  have hsq : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq hδ.le
  have ordered' : ∀ s ∈ Icc (0:ℝ) L,
      (∀ ζ ∈ ball (s : ℂ) 1, u ζ < u (ζ + logarithmicGraphStep)) ∨
        (∀ ζ ∈ ball (s : ℂ) 1, u (ζ + logarithmicGraphStep) < u ζ) := by
    intro s hs
    rcases ordered with h | h
    · exact Or.inl fun ζ hζ => h ζ (gradient_reset_app_ball_subset_slitCollar hs hζ)
    · exact Or.inr fun ζ hζ => h ζ (gradient_reset_app_ball_subset_slitCollar hs hζ)
  have jumpPt : ∀ s ∈ Icc (0:ℝ) L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤
        gradientResetAppJumpConstant * δ * Real.exp ((3 / 4 - 1) * s) := by
    intro s hs
    have h := gradient_reset_app_jump_bound hs.1 (pow_pos hδ 2) hε1
      (gradient_reset_app_ball_subset_collar (gradient_reset_rect_bottom hs))
      (gradient_reset_app_ball_top_subset_collar hs) smooth minimal slope (ordered' s hs)
      (sep s hs)
    rw [hsq] at h
    have e : Real.exp ((3 / 4 - 1) * s) = Real.exp (-(s / 4)) := by congr 1; ring
    rw [e]
    exact h
  have hvcont : ContinuousOn (gradientResetLogGrad u) (gradientResetRect L) := fun ζ hζ =>
    ((gradient_reset_logGrad_contDiffAt ((smooth ζ (inN ζ hζ)).of_le (by norm_num))).differentiableAt
      one_ne_zero).continuousAt.continuousWithinAt
  have hJcont : ContinuousOn (fun s : ℝ =>
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖)
        (Icc 0 L) :=
    ((hvcont.comp ((continuous_ofReal.add continuous_const).continuousOn)
      fun s hs => gradient_reset_rect_top hs).sub
      (hvcont.comp continuous_ofReal.continuousOn fun s hs => gradient_reset_rect_bottom hs)).norm
  have hjump : ∫ s in (0:ℝ)..L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤ α := by
    have hint2 : IntervalIntegrable
        (fun s : ℝ => gradientResetAppJumpConstant * δ * Real.exp ((3 / 4 - 1) * s)) volume 0 L :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    have hmono := intervalIntegral.integral_mono_on hL
      (hJcont.intervalIntegrable_of_Icc (μ := volume) hL) hint2 jumpPt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hdec := gradient_reset_integral_exp_decay (by norm_num : (3 / 4 : ℝ) < 1) L
    calc _ ≤ gradientResetAppJumpConstant * δ *
          ∫ s in (0:ℝ)..L, Real.exp ((3 / 4 - 1) * s) := hmono
      _ ≤ gradientResetAppJumpConstant * δ * (1 / (1 - 3 / 4)) :=
          mul_le_mul_of_nonneg_left hdec hKδ
      _ ≤ α := by rw [hαdef]; nlinarith [sq_nonneg δ]
  -- (c) Theorem GR
  have hGR := gradient_reset_slit_annulus hL hU smooth minimal
    (fun ζ hζ => (slope ζ (inN ζ hζ)).trans (by norm_num)) hα hαsmall angular hjump
  intro ζ hζ
  have h0 := hGR ζ hζ 0 (gradient_reset_rect_zero_mem hL)
  have htri := norm_sub_norm_le (gradientResetLogGrad u ζ) (gradientResetLogGrad u 0)
  have hfin : 2 * δ ^ 2 + 270 * α ≤ gradientResetAppKappa * δ := by
    rw [hαdef]; unfold gradientResetAppKappa; nlinarith
  linarith

/-- **Lemma II.4.1′ in CM's quantifier form**: given `τ₀ > 0` there is `0 < ε₁ < 1/24` such
that the hypotheses of `gradient_reset_app_lemma_II41` give `|∇u| ≤ τ₀` on `Q_L`. -/
theorem gradient_reset_app_lemma_II41_exists {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 24 ∧
      ∀ (u : ℂ → ℝ) (L : ℝ), 0 ≤ L →
        (∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u ζ) →
        (∀ ζ ∈ gradientResetAppCollar L, coordinateMeanCurvature (logarithmicGraph u) ζ = 0) →
        (∀ ζ ∈ gradientResetAppCollar L, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2) →
        ((∀ ζ ∈ gradientResetAppSlitCollar L, u ζ < u (ζ + logarithmicGraphStep)) ∨
          (∀ ζ ∈ gradientResetAppSlitCollar L, u (ζ + logarithmicGraphStep) < u ζ)) →
        ‖gradientResetLogGrad u 0‖ ≤ 2 * ε₁ →
        (∀ ζ ∈ gradientResetRect L,
          Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ ≤ ε₁) →
        (∀ s ∈ Icc (0:ℝ) L, |u ((s : ℂ) + 2 * Real.pi * I) - u s| ≤
          4 * Real.pi * ε₁ * Real.exp (s / 2)) →
        ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ τ₀ :=
  ⟨gradientResetAppEpsilon τ₀, gradientResetAppEpsilon_pos hτ₀, gradientResetAppEpsilon_lt hτ₀,
    fun _ _ hL smooth minimal slope ordered start curvature sep =>
      gradient_reset_app_lemma_II41 hτ₀ hL smooth minimal slope ordered start curvature sep⟩

/-- **Lemma II.4.1′ with the order of the sheets from embeddedness** (CM's E-self route). -/
theorem gradient_reset_app_lemma_II41_embedded {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {u : ℂ → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (smooth : ∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ gradientResetAppCollar L,
      coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (embedded : InjOn (logarithmicGraph u) (gradientResetAppCollar L))
    (slope : ∀ ζ ∈ gradientResetAppCollar L, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2)
    (start : ‖gradientResetLogGrad u 0‖ ≤ 2 * gradientResetAppEpsilon τ₀)
    (curvature : ∀ ζ ∈ gradientResetRect L,
      Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ ≤ gradientResetAppEpsilon τ₀)
    (sep : ∀ s ∈ Icc (0:ℝ) L, |u ((s : ℂ) + 2 * Real.pi * I) - u s| ≤
      4 * Real.pi * gradientResetAppEpsilon τ₀ * Real.exp (s / 2)) :
    ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ τ₀ :=
  gradient_reset_app_lemma_II41 hτ₀ hL smooth minimal slope
    (gradient_reset_app_sheet_order_of_embedded smooth embedded) start curvature sep

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_app_sheet_order_of_embedded
#print axioms TwoAxisHelicoid.gradientResetAppEpsilon_pos
#print axioms TwoAxisHelicoid.gradientResetAppEpsilon_lt
#print axioms TwoAxisHelicoid.gradient_reset_app_lemma_II41
#print axioms TwoAxisHelicoid.gradient_reset_app_lemma_II41_exists
#print axioms TwoAxisHelicoid.gradient_reset_app_lemma_II41_embedded
