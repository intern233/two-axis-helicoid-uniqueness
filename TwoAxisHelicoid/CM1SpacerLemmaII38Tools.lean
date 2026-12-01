import TwoAxisHelicoid.CM1SpacerLemmaII38Wedges
import TwoAxisHelicoid.CM1SpacerLemmaII38Glue

/-!
# Node H7 (Part 2B-0): Lemma II.3.8-R1 Multi-Sheet Constants, Strip Builders & Sharpening Helpers

Factored helpers for `CM1SpacerLemmaII38Half` and `CM1SpacerLemmaII38`:
1. Universal multi-sheet constants `cm1II38KSteps`, `cm1II38PStep`, `cm1II38Ceil`, `cm1II38C3`
   with `cm1II38_gap_le_w0Star` and `cm1II38_wtot_div_sH`.
2. Strip/escape/injectivity/tilt utilities: `cm1_spacer_strip_restrict`,
   `cm1_spacer_escape_extend_strip`, `cm1_spacer_strip_rotX0_gen`, `cm1_spacer_strip_of_lift`,
   `cm1_spacer_injOn_of_strictOrder`, `cm1II38_sectorLog_eq_of_close`,
   `cm1II38_next_center_ball_subset_wedge`, `cm1II38_chartTilt_of_logBand_slope`.
3. `cm1II38_shifted_lower_wall`: constructs the `2πi`-shifted lower wall `(Ψ_lo, u_lo)`.
4. `cm1II38_step_sharpen_at`: proves the sharpened slope bound `≤ τ_sharp` at an outer point `w₀`
   via `cm1_spacer_sharpen_logBand` using the cumulative base-sheet comparison.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Universal Lemma II.3.8-R1 multi-sheet constants -/

/-- Number of half-turn (`+π`) spiral steps per pass: `2 * N_tot`. -/
def cm1II38KSteps (N_tot : ℕ) : ℕ := 2 * N_tot

/-- Wedge-chain length per half-turn step (`64 / 16 = 4 > π + 3 / 4`). -/
def cm1II38PStep : ℕ := 64

/-- Scale-invariant Harnack ceiling factor at recovery radius `R = s / (16 * K_steps)`. -/
def cm1II38Ceil (N_tot : ℕ) : ℝ :=
  spacerCeilingFactor (2 * ((cm1II38KSteps N_tot : ℕ) : ℝ))

/-- Effective cumulative constant `C₃(N_tot) = 4 * K_steps * spacerC3 K_steps (p_step + 1) C_ceil`. -/
def cm1II38C3 (N_tot : ℕ) : ℝ :=
  (4 * ((cm1II38KSteps N_tot : ℕ) : ℝ)) *
    spacerC3 (cm1II38KSteps N_tot) (cm1II38PStep + 1) (cm1II38Ceil N_tot)

theorem cm1II38KSteps_pos {N_tot : ℕ} (hN : 1 ≤ N_tot) : 1 ≤ cm1II38KSteps N_tot := by
  unfold cm1II38KSteps; omega

theorem cm1II38Ceil_ge_one (N_tot : ℕ) : 1 ≤ cm1II38Ceil N_tot :=
  spacerCeilingFactor_ge_one _

theorem cm1II38C3_ge_one {N_tot : ℕ} (hN : 1 ≤ N_tot) : 1 ≤ cm1II38C3 N_tot := by
  unfold cm1II38C3
  have hK : (1 : ℝ) ≤ ((cm1II38KSteps N_tot : ℕ) : ℝ) := by
    exact_mod_cast cm1II38KSteps_pos hN
  have hC3 : 1 ≤ spacerC3 (cm1II38KSteps N_tot) (cm1II38PStep + 1) (cm1II38Ceil N_tot) :=
    spacerC3_ge_one (cm1II38KSteps_pos hN) (cm1II38Ceil_ge_one N_tot)
  nlinarith only [hK, hC3]

theorem cm1II38C3_pos {N_tot : ℕ} (hN : 1 ≤ N_tot) : 0 < cm1II38C3 N_tot :=
  lt_of_lt_of_le one_pos (cm1II38C3_ge_one hN)

/-- Every single-step ceiling gap `C_ceil ^ (k * 65) * (δ₃ * s)` lies below
`spacerW0Star (s_k / (16 * K_steps))` whenever `δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot)` and
`(39 / 40) * s ≤ s_k`. -/
theorem cm1II38_gap_le_w0Star {N_tot k : ℕ} {δ₃ s s_k : ℝ}
    (hN : 1 ≤ N_tot) (hk : k ≤ cm1II38KSteps N_tot)
    (hs : 0 < s) (hsk : (39 / 40 : ℝ) * s ≤ s_k)
    (hδ0 : 0 ≤ δ₃) (hδ : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot)) :
    (cm1II38Ceil N_tot) ^ (k * (cm1II38PStep + 1)) * (δ₃ * s) ≤
      spacerW0Star (s_k / (16 * ((cm1II38KSteps N_tot : ℕ) : ℝ))) := by
  set K := cm1II38KSteps N_tot
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hC_ge1 : 1 ≤ cm1II38Ceil N_tot := cm1II38Ceil_ge_one N_tot
  have hpow_le : (cm1II38Ceil N_tot) ^ (k * (cm1II38PStep + 1)) ≤
      (cm1II38Ceil N_tot) ^ (K * (cm1II38PStep + 1)) :=
    pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ hk)
  have hC3_bound := spacer_delta2_recovery_gap_le_w0Star (cm1II38C3_pos hN) hs hδ
  have hCS : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  have hw_ratio : spacerW0Star (s / 16) / (4 * (K : ℝ)) ≤
      spacerW0Star (s_k / (16 * (K : ℝ))) := by
    have hscale : spacerW0Star (s_k / (16 * (K : ℝ))) =
        (s_k / (s * (K : ℝ))) * spacerW0Star (s / 16) := by
      unfold spacerW0Star spacerRS spacerRho
      field_simp [hs.ne', hKpos.ne', hCS.ne']
    rw [hscale]
    have hw_pos : 0 ≤ spacerW0Star (s / 16) := by
      unfold spacerW0Star spacerRS spacerRho; positivity
    have hcoeff : 1 / (4 * (K : ℝ)) ≤ s_k / (s * (K : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsk, hs, hKpos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hw_pos
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hpow_C3 : (4 * (K : ℝ)) * ((cm1II38Ceil N_tot) ^ (k * (cm1II38PStep + 1)) * (δ₃ * s)) ≤
      cm1II38C3 N_tot * δ₃ * s := by
    unfold cm1II38C3 spacerC3
    have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
    have h1 : (cm1II38Ceil N_tot) ^ (k * (cm1II38PStep + 1)) ≤
        (K : ℝ) * (cm1II38Ceil N_tot) ^ (K * (cm1II38PStep + 1)) := by
      have h0 : 0 ≤ (cm1II38Ceil N_tot) ^ (K * (cm1II38PStep + 1)) :=
        pow_nonneg (by linarith only [hC_ge1]) _
      nlinarith only [hKR, hpow_le, h0]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hδs0)
      (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ))
    linarith only [h2]
  have hdiv : (cm1II38Ceil N_tot) ^ (k * (cm1II38PStep + 1)) * (δ₃ * s) ≤
      spacerW0Star (s / 16) / (4 * (K : ℝ)) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mpr (by linarith only [hpow_C3, hC3_bound])
  exact hdiv.trans hw_ratio

/-- Cumulative-separation bound: `K * C_ceil^(K * 65) * (δ₃ * s) = cm1II38C3 N_tot * δ₃ * s_H`
for `s_H = s / (4 * K)` whenever `s ≠ 0`. -/
theorem cm1II38_wtot_div_sH {N_tot : ℕ} (hN : 1 ≤ N_tot) {δ₃ s : ℝ} (hs : s ≠ 0) :
    (((cm1II38KSteps N_tot : ℕ) : ℝ) *
        (cm1II38Ceil N_tot) ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1)) * (δ₃ * s)) /
      (s / (4 * ((cm1II38KSteps N_tot : ℕ) : ℝ))) =
      cm1II38C3 N_tot * δ₃ := by
  have hKne : ((cm1II38KSteps N_tot : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ cm1II38KSteps N_tot := cm1II38KSteps_pos hN
    exact_mod_cast (show cm1II38KSteps N_tot ≠ 0 by omega)
  unfold cm1II38C3 spacerC3
  field_simp [hs, hKne]

/-! ## 2. Strip, escape, injectivity, and geometry helpers -/

/-- Restricts a `param_disk_minp_strip` from `[r_a, r_b]` to `[s_cur, 2 * s_cur]`. -/
theorem cm1_spacer_strip_restrict
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) {φ : ℝ × ℝ → ℂ} {r_a r_b s_cur θ₁ θ₂ : ℝ}
    (strip : param_disk_minp_strip ctx.F φ r_a r_b θ₁ θ₂)
    (hs_cur : 0 < s_cur) (hlo : r_a ≤ s_cur) (hhi : 2 * s_cur ≤ r_b) :
    param_disk_minp_strip ctx.F φ s_cur (2 * s_cur) θ₁ θ₂ :=
  let hsub := prod_mono (Icc_subset_Icc hlo hhi) (Subset.rfl : Icc θ₁ θ₂ ⊆ Icc θ₁ θ₂)
  { pos := hs_cur
    radii := by linarith only [hs_cur]
    angles := strip.angles
    cont := strip.cont.mono hsub
    inj := strip.inj.mono hsub
    disk := fun x hx => strip.disk (hsub hx)
    isOpenAt := fun x hx W hW =>
      strip.isOpenAt x ⟨⟨lt_of_le_of_lt hlo hx.1.1, lt_of_lt_of_le hx.1.2 hhi⟩, hx.2⟩ W hW
    polar := fun x hx => strip.polar x (hsub hx) }

/-- Extends `param_disk_recov_escape` radially along a `param_disk_minp_strip` from `r_a` to `s_cur`. -/
theorem cm1_spacer_escape_extend_strip
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) {φ : ℝ × ℝ → ℂ} {r_a r_b s_cur θ₁ θ₂ θη : ℝ}
    (strip : param_disk_minp_strip ctx.F φ r_a r_b θ₁ θ₂)
    (hθη : θη ∈ Icc θ₁ θ₂) (hlo : r_a ≤ s_cur) (hhi : s_cur ≤ r_b)
    (eta : param_disk_recov_escape ctx.F ctx.Near r_a (φ (r_a, θη))) :
    param_disk_recov_escape ctx.F ctx.Near s_cur (φ (s_cur, θη)) := by
  obtain ⟨K, hKconn, hraK, ⟨e, heK, heSph⟩, hKNear, hKrad⟩ := eta
  have hmaps : MapsTo (fun t : ℝ => (t, θη)) (Icc r_a s_cur) (Icc r_a r_b ×ˢ Icc θ₁ θ₂) :=
    fun t ht => ⟨⟨ht.1, ht.2.trans hhi⟩, hθη⟩
  have hcontE : ContinuousOn (fun t : ℝ => φ (t, θη)) (Icc r_a s_cur) :=
    strip.cont.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  set E : Set ℂ := (fun t : ℝ => φ (t, θη)) '' Icc r_a s_cur
  have hEconn : IsPreconnected E := (convex_Icc r_a s_cur).isPreconnected.image _ hcontE
  have hraE : φ (r_a, θη) ∈ E := ⟨r_a, ⟨le_rfl, hlo⟩, rfl⟩
  have hscE : φ (s_cur, θη) ∈ E := ⟨s_cur, ⟨hlo, le_rfl⟩, rfl⟩
  refine ⟨K ∪ E, hKconn.union' ⟨φ (r_a, θη), hraK, hraE⟩ hEconn, Or.inr hscE,
    ⟨e, Or.inl heK, heSph⟩, ?_, ?_⟩
  · rintro z ⟨hzK | ⟨t, ht, rfl⟩, hzSph⟩
    · exact hKNear ⟨hzK, hzSph⟩
    · have hlt : ‖φ (t, θη)‖ < 1 := by simpa [mem_ball_zero_iff] using strip.disk (hmaps ht)
      have heq : ‖φ (t, θη)‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hzSph
      linarith only [hlt, heq]
  · rintro z (hzK | ⟨t, ht, rfl⟩)
    · exact (hKrad z hzK).trans hlo
    · rw [strip.polar (t, θη) (hmaps ht)]
      unfold param_disk_minp_polar
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (lt_of_lt_of_le strip.pos ht.1).le]
      exact ht.2

/-- Transport of a `param_disk_minp_strip` with arbitrary radii `[r_a, r_b]` under `ctx.rotX0`. -/
theorem cm1_spacer_strip_rotX0_gen
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) {φ : ℝ × ℝ → ℂ} {r_a r_b : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip ctx.F φ r_a r_b (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) :
    param_disk_minp_strip ctx.rotX0.F (fun x : ℝ × ℝ => φ (x.1, -x.2)) r_a r_b
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
  let revH : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x => (x.1, -x.2)
      invFun := fun x => (x.1, -x.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have hrev_maps : MapsTo revH (Icc r_a r_b ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
      (Icc r_a r_b ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    exact ⟨hr, by change -((N : ℝ) * Real.pi) ≤ -θ; linarith only [hθ2],
      by change -θ ≤ (N : ℝ) * Real.pi; linarith only [hθ1]⟩
  exact
    { pos := strip.pos
      radii := strip.radii
      angles := strip.angles
      cont := strip.cont.comp revH.continuous.continuousOn hrev_maps
      inj := strip.inj.comp revH.injective.injOn hrev_maps
      disk := fun x hx => strip.disk (hrev_maps hx)
      isOpenAt := fun x hx N_nhds hN => by
        have hrev_Ioo : revH x ∈ Ioo r_a r_b ×ˢ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) :=
          ⟨hx.1, by change -((N : ℝ) * Real.pi) < -x.2; linarith only [hx.2.2],
            by change -x.2 < (N : ℝ) * Real.pi; linarith only [hx.2.1]⟩
        have h1 := strip.isOpenAt (revH x) hrev_Ioo (revH '' N_nhds) (revH.isOpenMap.image_mem_nhds hN)
        rwa [image_image] at h1
      polar := fun x hx => by
        rw [ctx.rotX0_F, cm1RotX0Cart_proj]
        have hp := strip.polar (revH x) (hrev_maps hx)
        change (starRingEnd ℂ) (spatialGraphProjection 0 1 (ctx.F (φ (revH x)))) = _
        rw [hp]; unfold param_disk_minp_polar; dsimp only [revH]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp }

/-- Builds a `param_disk_minp_strip` from an injective locally-horizontal lift `Ψ` on a log-band. -/
theorem cm1_spacer_strip_of_lift
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {r₂ R_cur r_a r_b θ₁ θ₂ : ℝ}
    (hr₂ : 0 < r₂) (hra : r₂ < r_a) (hrab : r_a < r_b) (hrb : r_b < R_cur) (hθ : θ₁ < θ₂)
    (hcont : ContinuousOn Ψ (cm1LogBand r₂ R_cur (θ₁ - 1 / 4) (θ₂ + 1 / 4)))
    (hinj : InjOn Ψ (cm1LogBand r₂ R_cur (θ₁ - 1 / 4) (θ₂ + 1 / 4)))
    (hproj : ∀ w ∈ cm1LogBand r₂ R_cur (θ₁ - 1 / 4) (θ₂ + 1 / 4),
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ w)) = Complex.exp w)
    (hloc : ∀ w ∈ cm1LogBand r₂ R_cur (θ₁ - 1 / 4) (θ₂ + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ w)) :
    param_disk_minp_strip ctx.F
      (fun p : ℝ × ℝ => (Ψ ((Real.log p.1 : ℂ) + (p.2 : ℂ) * I) : ℂ)) r_a r_b θ₁ θ₂ := by
  let enc : ℝ × ℝ → ℂ := fun p => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I
  let φ : ℝ × ℝ → ℂ := fun p => (Ψ (enc p) : ℂ)
  have hra_pos : 0 < r_a := hr₂.trans hra
  have henc_maps : MapsTo enc (Icc r_a r_b ×ˢ Icc θ₁ θ₂)
      (cm1LogBand r₂ R_cur (θ₁ - 1 / 4) (θ₂ + 1 / 4)) := by
    rintro ⟨r, θ⟩ ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩
    have hrpos : 0 < r := lt_of_lt_of_le hra_pos hr1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [enc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log hr₂ (lt_of_lt_of_le hra hr1)
    · simp only [enc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log hrpos (lt_of_le_of_lt hr2 hrb)
    · simp only [enc, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; linarith only [hθ1]
    · simp only [enc, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; linarith only [hθ2]
  have henc_cont : ContinuousOn enc (Icc r_a r_b ×ˢ Icc θ₁ θ₂) := by
    refine ContinuousOn.add ?_ (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const).continuousOn
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.comp continuous_fst.continuousOn fun p hp => (lt_of_lt_of_le hra_pos hp.1.1).ne')
  have hφ_cont : ContinuousOn φ (Icc r_a r_b ×ˢ Icc θ₁ θ₂) :=
    continuous_subtype_val.comp_continuousOn (hcont.comp henc_cont henc_maps)
  have hpolar : ∀ p ∈ Icc r_a r_b ×ˢ Icc θ₁ θ₂,
      spatialGraphProjection 0 1 (ctx.F (φ p)) = param_disk_minp_polar p := by
    intro p hp
    have h1 := hproj (enc p) (henc_maps hp)
    change spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ (enc p))) = _
    rw [h1]
    dsimp only [enc, param_disk_minp_polar]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (lt_of_lt_of_le hra_pos hp.1.1)]
  refine
    { pos := hra_pos
      radii := hrab
      angles := hθ
      cont := hφ_cont
      inj := fun p₁ hp₁ p₂ hp₂ heq => by
        have hΨeq : Ψ (enc p₁) = Ψ (enc p₂) := Subtype.ext heq
        have henc_eq : enc p₁ = enc p₂ := hinj (henc_maps hp₁) (henc_maps hp₂) hΨeq
        have hre : Real.log p₁.1 = Real.log p₂.1 := by
          have := congrArg Complex.re henc_eq; simpa [enc] using this
        have him : p₁.2 = p₂.2 := by
          have := congrArg Complex.im henc_eq; simpa [enc] using this
        exact Prod.ext (Real.log_injOn_pos (lt_of_lt_of_le hra_pos hp₁.1.1)
          (lt_of_lt_of_le hra_pos hp₂.1.1) hre) him
      disk := fun p hp => barrierRegularLocus_inside ctx.Q (Ψ (enc p)).2
      isOpenAt := fun p hp W hW => by
        obtain ⟨r₀, θ₀⟩ := p
        have hp_Icc : (r₀, θ₀) ∈ Icc r_a r_b ×ˢ Icc θ₁ θ₂ :=
          ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
        have hr₀_pos : 0 < r₀ := hra_pos.trans hp.1.1
        obtain ⟨V_sub, hV_nhds, hV_inj⟩ := hloc (enc (r₀, θ₀)) (henc_maps hp_Icc)
        rw [nhds_induced] at hV_nhds
        obtain ⟨t, ht_nhds, ht_sub⟩ := hV_nhds
        obtain ⟨V, hVt, hV_open, hφ_memV⟩ := _root_.mem_nhds_iff.mp
          (inter_mem ht_nhds (isOpen_ball.mem_nhds (barrierRegularLocus_inside ctx.Q (Ψ (enc (r₀, θ₀))).2)))
        have hV_ball : V ⊆ ball (0 : ℂ) 1 := hVt.trans inter_subset_right
        have hV_F_inj : InjOn (fun a => spatialGraphProjection 0 1 (ctx.F a)) V := by
          intro a₁ ha₁ a₂ ha₂ heq
          have ha1_reg : a₁ ∈ (barrierRegularLocus ctx.Q : Set ℂ) := by rw [ctx.hReg]; exact hV_ball ha₁
          have ha2_reg : a₂ ∈ (barrierRegularLocus ctx.Q : Set ℂ) := by rw [ctx.hReg]; exact hV_ball ha₂
          have h1 : (⟨a₁, ha1_reg⟩ : barrierRegularLocus ctx.Q) ∈ V_sub := ht_sub (hVt ha₁).1
          have h2 : (⟨a₂, ha2_reg⟩ : barrierRegularLocus ctx.Q) ∈ V_sub := ht_sub (hVt ha₂).1
          exact congrArg Subtype.val (hV_inj h1 h2 heq)
        have hφ_contAt : ContinuousAt φ (r₀, θ₀) :=
          hφ_cont.continuousAt (mem_nhds_iff.mpr ⟨Ioo r_a r_b ×ˢ Ioo θ₁ θ₂,
            prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self, isOpen_Ioo.prod isOpen_Ioo, hp⟩)
        have hbox_nhds : W ∩ (Ioo r_a r_b ×ˢ Ioo θ₁ θ₂) ∩ φ ⁻¹' V ∈ 𝓝 (r₀, θ₀) :=
          inter_mem (inter_mem hW ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp))
            (hφ_contAt.preimage_mem_nhds (hV_open.mem_nhds hφ_memV))
        obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hbox_nhds
        set δ : ℝ := min (δ₀ / 2) (min (r₀ / 2) (1 / 2))
        have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
        have hδ_lt_δ0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos])
        have hrect_sub : Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ) ⊆
            W ∩ (Ioo r_a r_b ×ˢ Ioo θ₁ θ₂) ∩ φ ⁻¹' V := by
          rintro ⟨r, θ⟩ ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩
          apply hδ₀_sub; rw [mem_ball, Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hr1, hr2, hδ_lt_δ0]
          · rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hθ1, hθ2, hδ_lt_δ0]
        let e_rot : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
        let z₀ : ℂ := param_disk_minp_polar (r₀, θ₀)
        let U_z : Set ℂ := {z : ℂ | 0 < (z * e_rot).re ∧ r₀ - δ < ‖z‖ ∧ ‖z‖ < r₀ + δ ∧
          |Complex.arg (z * e_rot)| < δ}
        have hz0_rot : z₀ * e_rot = (r₀ : ℂ) := by
          dsimp only [z₀, e_rot, param_disk_minp_polar]
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        have hz0_norm : ‖z₀‖ = r₀ := by
          dsimp only [z₀, param_disk_minp_polar]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr₀_pos.le]
        have hz0_mem : z₀ ∈ U_z :=
          ⟨by rw [hz0_rot]; simpa using hr₀_pos, by linarith only [hz0_norm, hδ_pos],
            by linarith only [hz0_norm, hδ_pos],
            by rw [hz0_rot, Complex.arg_ofReal_of_nonneg hr₀_pos.le, abs_zero]; exact hδ_pos⟩
        have hUz_nhds : U_z ∈ 𝓝 z₀ := by
          have h1 : IsOpen {z : ℂ | 0 < (z * e_rot).re} :=
            isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
          have h2 : IsOpen {z : ℂ | r₀ - δ < ‖z‖ ∧ ‖z‖ < r₀ + δ} :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          have hslit : z₀ * e_rot ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl hz0_mem.1)
          have h3 : ContinuousAt (fun z : ℂ => |Complex.arg (z * e_rot)|) z₀ :=
            continuous_abs.continuousAt.comp
              ((Complex.continuousAt_arg hslit).comp (f := fun z : ℂ => z * e_rot)
                (continuous_id.mul continuous_const).continuousAt)
          filter_upwards [h1.mem_nhds hz0_mem.1, h2.mem_nhds ⟨hz0_mem.2.1, hz0_mem.2.2.1⟩,
            h3.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hz0_mem.2.2.2)]
            with z hz1 hz2 hz3
          exact ⟨hz1, hz2.1, hz2.2, hz3⟩
        have hF_contAt : ContinuousAt (fun a => spatialGraphProjection 0 1 (ctx.F a)) (φ (r₀, θ₀)) := by
          obtain ⟨_, O, _, subO, smoothQ⟩ := ctx.hQ
          have hcontF : ContinuousOn ctx.F (closedBall (0 : ℂ) 1) :=
            surfaceCartesianEquiv.continuous.comp_continuousOn
              (((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO)
          exact ((spatialGraphProjection 0 1).continuous.comp_continuousOn hcontF).continuousAt
            (_root_.mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall,
              isOpen_ball, barrierRegularLocus_inside ctx.Q (Ψ (enc (r₀, θ₀))).2⟩)
        have hV'_nhds : V ∩ (fun a => spatialGraphProjection 0 1 (ctx.F a)) ⁻¹' U_z ∈ 𝓝 (φ (r₀, θ₀)) :=
          inter_mem (hV_open.mem_nhds hφ_memV)
            (hF_contAt.preimage_mem_nhds (by rw [hpolar (r₀, θ₀) hp_Icc]; exact hUz_nhds))
        refine Filter.mem_of_superset hV'_nhds ?_
        rintro a ⟨haV, haU⟩
        set z := spatialGraphProjection 0 1 (ctx.F a)
        let p' : ℝ × ℝ := (‖z‖, θ₀ + Complex.arg (z * e_rot))
        have hp'_rect : p' ∈ Ioo (r₀ - δ) (r₀ + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ) :=
          ⟨⟨haU.2.1, haU.2.2.1⟩,
            by linarith only [(abs_lt.mp haU.2.2.2).1], by linarith only [(abs_lt.mp haU.2.2.2).2]⟩
        have hp'_all := hrect_sub hp'_rect
        have hp'_Icc : p' ∈ Icc r_a r_b ×ˢ Icc θ₁ θ₂ :=
          ⟨Ioo_subset_Icc_self hp'_all.1.2.1, Ioo_subset_Icc_self hp'_all.1.2.2⟩
        have hp'_polar : param_disk_minp_polar p' = z := by
          unfold param_disk_minp_polar; dsimp only [p']
          have hnorm_rot : ‖z‖ = ‖z * e_rot‖ := by
            dsimp only [e_rot]; rw [spacer_norm_rot]
          have hsplit : (((θ₀ + Complex.arg (z * e_rot) : ℝ) : ℂ) * I) =
              ((Complex.arg (z * e_rot) : ℂ) * I) + ((θ₀ : ℂ) * I) := by push_cast; ring
          rw [hsplit, Complex.exp_add, ← mul_assoc, hnorm_rot, Complex.norm_mul_exp_arg_mul_I,
            mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        have ha_eq : a = φ p' := hV_F_inj haV hp'_all.2 (by
          change spatialGraphProjection 0 1 (ctx.F a) = spatialGraphProjection 0 1 (ctx.F (φ p'))
          rw [hpolar p' hp'_Icc, hp'_polar])
        exact ⟨p', hp'_all.1.1, ha_eq.symm⟩
      polar := hpolar }

/-- Strict vertical `2πi`-monotonicity on any `cm1LogBand` implies global `InjOn Ψ`. -/
theorem cm1_spacer_injOn_of_strictOrder
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hgr : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hord : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      w + logarithmicGraphStep ∈ cm1LogBand r₁ r₂ θ₁ θ₂ → u w < u (w + logarithmicGraphStep)) :
    InjOn Ψ (cm1LogBand r₁ r₂ θ₁ θ₂) := by
  have hstep_lt : ∀ (k : ℕ), 1 ≤ k → ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      w + (k : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₁ r₂ θ₁ θ₂ →
      u w < u (w + (k : ℂ) * logarithmicGraphStep) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ w hw hw_hi
      by_cases hm0 : m = 0
      · subst hm0; simpa using hord w hw (by simpa using hw_hi)
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hw_mid : w + (m : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₁ r₂ θ₁ θ₂ := by
          have him_m : (w + (m : ℂ) * logarithmicGraphStep).im = w.im + (m : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have him_hi : (w + ((m + 1 : ℕ) : ℂ) * logarithmicGraphStep).im =
              w.im + ((m : ℝ) + 1) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have hre_m : (w + (m : ℂ) * logarithmicGraphStep).re = w.re := by
            simp [logarithmicGraphStep]
          refine ⟨by rw [hre_m]; exact hw.1, by rw [hre_m]; exact hw.2.1, ?_, ?_⟩
          · rw [him_m]; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith only [hw.2.2.1, this, Real.pi_pos]
          · have h2 := hw_hi.2.2.2; rw [him_hi] at h2; rw [him_m]; linarith only [h2, Real.pi_pos]
        have h1 := ih hm1 w hw hw_mid
        have hstep_eq : w + (m : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
            w + ((m + 1 : ℕ) : ℂ) * logarithmicGraphStep := by push_cast; ring
        have h2 := hord _ hw_mid (by rwa [hstep_eq])
        rw [hstep_eq] at h2
        exact h1.trans h2
  intro w₁ hw₁ w₂ hw₂ hΨeq
  have hg1 := hgr w₁ hw₁; have hg2 := hgr w₂ hw₂; rw [hΨeq] at hg1
  have hlog_eq : logarithmicGraph u w₁ = logarithmicGraph u w₂ := hg1.symm.trans hg2
  have hexp_eq : Complex.exp w₁ = Complex.exp w₂ :=
    Complex.ext (congrFun hlog_eq 0) (congrFun hlog_eq 1)
  have hu_eq : u w₁ = u w₂ := congrFun hlog_eq 2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · set m : ℕ := (-k).toNat
    have hm1 : 1 ≤ m := by omega
    have hk_eq : (k : ℂ) = -(m : ℂ) := by
      have : (k : ℤ) = -(m : ℤ) := by omega
      exact_mod_cast this
    have hw2_eq : w₁ + (m : ℂ) * logarithmicGraphStep = w₂ := by
      rw [hk, hk_eq]; unfold logarithmicGraphStep; ring
    have hlt := hstep_lt m hm1 w₁ hw₁ (by rwa [hw2_eq])
    rw [hw2_eq] at hlt; linarith only [hu_eq, hlt]
  · simpa using hk
  · set m : ℕ := k.toNat
    have hm1 : 1 ≤ m := by omega
    have hk_eq : (k : ℂ) = (m : ℂ) := by
      have : (k : ℤ) = (m : ℤ) := by omega
      exact_mod_cast this
    have hw1_eq : w₂ + (m : ℂ) * logarithmicGraphStep = w₁ := by
      rw [hk, hk_eq]; unfold logarithmicGraphStep; ring
    have hlt := hstep_lt m hm1 w₂ hw₂ (by rwa [hw1_eq])
    rw [hw1_eq] at hlt; linarith only [hu_eq, hlt]

/-- Two `cm1SectorLog` branches at nearby angles `|θ₁ - θ₂| ≤ 1 / 4` agree wherever both rotated
arguments lie within `1 / 4` of the positive real axis. -/
theorem cm1II38_sectorLog_eq_of_close {θ₁ θ₂ : ℝ} {u : ℂ}
    (hθ : |θ₁ - θ₂| ≤ 1 / 4)
    (hre₁ : 0 < (u * Complex.exp (-((θ₁ : ℂ) * I))).re)
    (hre₂ : 0 < (u * Complex.exp (-((θ₂ : ℂ) * I))).re)
    (harg₁ : |Complex.arg (u * Complex.exp (-((θ₁ : ℂ) * I)))| < 1 / 4)
    (harg₂ : |Complex.arg (u * Complex.exp (-((θ₂ : ℂ) * I)))| < 1 / 4) :
    cm1SectorLog θ₁ u = cm1SectorLog θ₂ u := by
  have hexp : ∀ θ : ℝ, 0 < (u * Complex.exp (-((θ : ℂ) * I))).re →
      Complex.exp (cm1SectorLog θ u) = u := fun θ hre => by
    have hne : u * Complex.exp (-((θ : ℂ) * I)) ≠ 0 := fun h0 => by
      rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    unfold cm1SectorLog
    rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((hexp θ₁ hre₁).trans (hexp θ₂ hre₂).symm)
  have him : (cm1SectorLog θ₁ u).im - (cm1SectorLog θ₂ u).im = (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp [mul_assoc] at h1
    linarith only [h1]
  have him₁ : (cm1SectorLog θ₁ u).im = θ₁ + Complex.arg (u * Complex.exp (-((θ₁ : ℂ) * I))) := by
    unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
  have him₂ : (cm1SectorLog θ₂ u).im = θ₂ + Complex.arg (u * Complex.exp (-((θ₂ : ℂ) * I))) := by
    unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
  have habs : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [← him, him₁, him₂]
    have h1 := abs_le.mp hθ; have h2 := abs_lt.mp harg₁; have h3 := abs_lt.mp harg₂
    rw [abs_lt]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, Real.pi_gt_three]
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    nlinarith only [habs, Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hk_abs).1
    have h2 : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hk_abs).2
    omega
  rw [hk, hk0]; simp

/-- `closedBall (spacerRecoveryCenter s_next θ_next) (s_k / 64)` sits inside
`spacerRecoveryWedge s_k θ_c` whenever `(195 / 200) * s_k ≤ s_next ≤ s_k` and `|θ_next - θ_c| ≤ 1 / 32`. -/
theorem cm1II38_next_center_ball_subset_wedge {s s_k s_next θ_c θ_next : ℝ}
    (hs : 0 < s) (hsk_lo : (39 / 40 : ℝ) * s ≤ s_k)
    (hsnext_lo : (195 / 200 : ℝ) * s_k ≤ s_next) (hsnext_hi : s_next ≤ s_k)
    (hθ : |θ_next - θ_c| ≤ 1 / 32) :
    closedBall (spacerRecoveryCenter s_next θ_next) (s_k / 64) ⊆
      spacerRecoveryWedge s_k θ_c := by
  have hsk_pos : 0 < s_k := by linarith only [hs, hsk_lo]
  have hsnext_pos : 0 < s_next := by linarith only [hsk_pos, hsnext_lo]
  intro z hz
  have hdist : ‖z - spacerRecoveryCenter s_next θ_next‖ ≤ s_k / 64 := by
    have := mem_closedBall.mp hz; rwa [dist_eq_norm] at this
  let e : ℂ := Complex.exp (-((θ_c : ℂ) * I))
  let w : ℂ := z * e
  let v : ℂ := spacerRecoveryCenter s_next θ_next * e
  have hdiff_norm : ‖w - v‖ ≤ s_k / 64 := by
    have : w - v = (z - spacerRecoveryCenter s_next θ_next) * e := (sub_mul _ _ _).symm
    rw [this, spacer_norm_rot]; exact hdist
  have hv_eq : v = ((2 * s_next : ℝ) : ℂ) * Complex.exp (((θ_next - θ_c : ℝ) : ℂ) * I) := by
    dsimp only [v, e, spacerRecoveryCenter]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hv_re : v.re = 2 * s_next * Real.cos (θ_next - θ_c) := by
    rw [hv_eq, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hv_im : v.im = 2 * s_next * Real.sin (θ_next - θ_c) := by
    rw [hv_eq, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hcos : (99 / 100 : ℝ) ≤ Real.cos (θ_next - θ_c) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_next - θ_c)
    have hsq : (θ_next - θ_c) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith only [h1, hsq]
  have hsin : |Real.sin (θ_next - θ_c)| ≤ 1 / 32 := Real.abs_sin_le_abs.trans hθ
  have hvre : (193 / 100 : ℝ) * s_k ≤ v.re := by
    rw [hv_re]; nlinarith only [hsk_pos, hsnext_lo, hcos]
  have hvim : |v.im| ≤ (1 / 16 : ℝ) * s_k := by
    rw [hv_im, abs_mul, abs_of_pos (by linarith only [hsnext_pos] : 0 < 2 * s_next)]
    nlinarith only [hsk_pos, hsnext_hi, hsnext_pos, hsin]
  have hre_diff : |w.re - v.re| ≤ s_k / 64 := (Complex.abs_re_le_norm (w - v)).trans hdiff_norm
  have him_diff : |w.im - v.im| ≤ s_k / 64 := (Complex.abs_im_le_norm (w - v)).trans hdiff_norm
  have hwre : (19 / 10 : ℝ) * s_k ≤ w.re := by
    linarith only [(abs_le.mp hre_diff).1, hvre, hsk_pos]
  have hwim : |w.im| ≤ (5 / 64 : ℝ) * s_k := by
    have h1 : |w.im| ≤ |w.im - v.im| + |v.im| := by
      have := abs_add_le (w.im - v.im) v.im; simpa only [sub_add_cancel] using this
    linarith only [h1, him_diff, hvim]
  have hznorm : ‖z‖ ≤ 3 * s_k := by
    have hknorm : ‖spacerRecoveryCenter s_next θ_next‖ = 2 * s_next := by
      unfold spacerRecoveryCenter
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hsnext_pos])]
    have htri : ‖z‖ ≤ ‖z - spacerRecoveryCenter s_next θ_next‖ + ‖spacerRecoveryCenter s_next θ_next‖ := by
      have := norm_add_le (z - spacerRecoveryCenter s_next θ_next) (spacerRecoveryCenter s_next θ_next)
      simpa only [sub_add_cancel] using this
    linarith only [htri, hdist, hknorm, hsnext_hi, hsk_pos]
  refine ⟨hwre, hznorm, ?_⟩
  change |w.im| ≤ (1 / 10 : ℝ) * w.re
  linarith only [hwim, hwre, hsk_pos]

/-- Converts a smooth log-polar lift with slope `≤ spacerDeltaW` on a `cm1LogBand` into
`ChartTilt ... verticalUnit spacerKappa`. -/
theorem cm1II38_chartTilt_of_logBand_slope
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ : ℝ} {θ_c : ℝ} {z : ℂ}
    (hcont : ContinuousOn Ψ (cm1LogBand r₁ r₂ θ₁ θ₂))
    (hgr : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hsm : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ContDiffAt ℝ ∞ u w)
    (hsl : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      ∀ d : ℂ, |fderiv ℝ u w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖)
    (hre_pos : 0 < (z * Complex.exp (-((θ_c : ℂ) * I))).re)
    (hmem : cm1SectorLog θ_c z ∈ cm1LogBand r₁ r₂ θ₁ θ₂) :
    ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Ψ (cm1SectorLog θ_c z)) := by
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ
      ctx.core ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  let e : ℂ := Complex.exp (-((θ_c : ℂ) * I))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hlog_sm : ContDiffAt ℝ ∞ (cm1SectorLog θ_c) z :=
    (((analyticAt_id (𝕜 := ℂ) (z := z * e)).clog hslit).contDiffAt.restrict_scalars ℝ
      |>.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
  have hlog_fderiv : HasFDerivAt (cm1SectorLog θ_c)
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := by
    have hcomp := (((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp z
      ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).hasFDerivAt).add_const
      ((θ_c : ℂ) * I)
    have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
        ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ) := by
      ext d; change d * z⁻¹ = (d * e) * (z * e)⁻¹; field_simp [he]
    rwa [hL]
  have hnhds : cm1SectorLog θ_c ⁻¹' cm1LogBand r₁ r₂ θ₁ θ₂ ∩ {x : ℂ | 0 < (x * e).re} ∈ 𝓝 z :=
    inter_mem (hlog_sm.continuousAt.preimage_mem_nhds ((cm1LogBand_isOpen _ _ _ _).mem_nhds hmem))
      ((isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_id.mul continuous_const))).mem_nhds hre_pos)
  have hgerm_X : regularLocusCartesian ctx.Q ∘ (fun x => Ψ (cm1SectorLog θ_c x)) =ᶠ[𝓝 z]
      euclideanGraph (fun x => u (cm1SectorLog θ_c x)) := by
    filter_upwards [hnhds] with x hx
    change regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_c x)) = _
    rw [hgr _ hx.1]
    have hne : x * e ≠ 0 := fun h0 => by
      have hpos : 0 < (x * e).re := hx.2
      rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
    have hexp : Complex.exp (cm1SectorLog θ_c x) = x := by
      unfold cm1SectorLog
      rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    ext k; fin_cases k <;> simp [logarithmicGraph, euclideanGraph, hexp]
  have hv_sm : ContDiffAt ℝ ∞ (fun x => u (cm1SectorLog θ_c x)) z := (hsm _ hmem).comp z hlog_sm
  have hφ_cont : ContinuousAt (fun x => Ψ (cm1SectorLog θ_c x)) z :=
    (hcont.continuousAt ((cm1LogBand_isOpen _ _ _ _).mem_nhds hmem)).comp hlog_sm.continuousAt
  have hznorm_pos : 0 < ‖z‖ := by
    have h1 := Complex.re_le_norm (z * e); rw [spacer_norm_rot] at h1; linarith only [hre_pos, h1]
  have hslope_v : ∀ d : ℂ, |fderiv ℝ (fun x => regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_c x)) 2) z d| ≤
      spacerKappa * ‖d‖ := by
    intro d
    have hgerm2 : (fun x => regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_c x)) 2) =ᶠ[𝓝 z]
        (fun x => u (cm1SectorLog θ_c x)) :=
      hgerm_X.mono fun x hx => congrFun hx 2
    rw [hgerm2.fderiv_eq]
    have hfd := (((hsm _ hmem).differentiableAt (by simp)).hasFDerivAt.comp z hlog_fderiv).fderiv
    change |fderiv ℝ (u ∘ cm1SectorLog θ_c) z d| ≤ spacerKappa * ‖d‖
    rw [hfd, ContinuousLinearMap.comp_apply]
    have h1 := hsl _ hmem (d * z⁻¹)
    have hre_log : (cm1SectorLog θ_c z).re = Real.log ‖z‖ := by
      unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
    have hexp_re : Real.exp (cm1SectorLog θ_c z).re = ‖z‖ := by rw [hre_log, Real.exp_log hznorm_pos]
    rw [hexp_re, norm_mul, norm_inv] at h1
    have hcancel : spacerDeltaW * ‖z‖ * (‖d‖ * ‖z‖⁻¹) = spacerDeltaW * ‖d‖ := by
      field_simp [hznorm_pos.ne']
    have hdk : spacerDeltaW ≤ spacerKappa := by norm_num [spacerDeltaW, spacerKappa]
    have hmul : spacerDeltaW * ‖d‖ ≤ spacerKappa * ‖d‖ :=
      mul_le_mul_of_nonneg_right hdk (norm_nonneg d)
    change |fderiv ℝ u (cm1SectorLog θ_c z) (d * z⁻¹)| ≤ spacerKappa * ‖d‖
    linarith only [h1, hcancel, hmul]
  exact chart_tilt_of_horizontal_section regX hφ_cont
    ((euclideanGraph_contDiffAt hv_sm).congr_of_eventuallyEq hgerm_X)
    (hgerm_X.mono fun x hx => by
      dsimp only [Function.comp_apply] at hx
      change spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_c x))) = x
      rw [hx]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph])
    spacerKappa_nonneg hslope_v

/-! ## 3. Factored lower-wall shift & sharpening step helpers -/

/-- Shifts a smooth minimal log-polar lift `(Ψ, u)` upward by `2πi` in angle (`w ↦ w - 2πi`). -/
theorem cm1II38_shifted_lower_wall
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ δw Mh : ℝ}
    (hgr : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hsm : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ContDiffAt ℝ ∞ u w)
    (hmin : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (hsl : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ∀ d : ℂ, |fderiv ℝ u w d| ≤ δw * Real.exp w.re * ‖d‖)
    (hht : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, |u w| ≤ Mh) :
    let Ψ_lo : ℂ → barrierRegularLocus ctx.Q := fun w => Ψ (w - logarithmicGraphStep)
    let u_lo : ℂ → ℝ := fun w => u (w - logarithmicGraphStep)
    (∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi),
      regularLocusCartesian ctx.Q (Ψ_lo w) = logarithmicGraph u_lo w) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi), ContDiffAt ℝ ∞ u_lo w) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_lo) w = 0) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_lo w d| ≤ δw * Real.exp w.re * ‖d‖) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi), |u_lo w| ≤ Mh) := by
  intro Ψ_lo u_lo
  have hshift : ∀ w ∈ cm1LogBand r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ + 2 * Real.pi),
      w - logarithmicGraphStep ∈ cm1LogBand r₁ r₂ θ₁ θ₂ := by
    intro w hw
    have hre : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w - logarithmicGraphStep).im = w.im - 2 * Real.pi := by simp [logarithmicGraphStep]
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith only [hw.2.2.1], by rw [him]; linarith only [hw.2.2.2]⟩
  have hexp : ∀ w : ℂ, Complex.exp (w - logarithmicGraphStep) = Complex.exp w := fun w => by
    unfold logarithmicGraphStep; rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  refine ⟨fun w hw => ?_, fun w hw => (hsm _ (hshift w hw)).comp w (contDiffAt_id.sub contDiffAt_const),
    fun w hw => ?_, fun w hw d => ?_, fun w hw => hht _ (hshift w hw)⟩
  · change regularLocusCartesian ctx.Q (Ψ (w - logarithmicGraphStep)) = _
    rw [hgr _ (hshift w hw)]; ext j; fin_cases j <;> simp [logarithmicGraph, u_lo, hexp]
  · have hgerm : logarithmicGraph u_lo =ᶠ[𝓝 w]
        logarithmicGraph u ∘ (fun z => z - logarithmicGraphStep) :=
      Filter.Eventually.of_forall fun z => by ext j; fin_cases j <;> simp [logarithmicGraph, u_lo, hexp]
    rw [coordinateMeanCurvature_congr hgerm]
    exact minimal_surface_reparametrization (f := fun z => z - logarithmicGraphStep)
      ((logarithmicGraph_contDiffAt (hsm _ (hshift w hw))).of_le (by norm_num))
      ((contDiffAt_id (n := (2 : WithTop ℕ∞))).sub contDiffAt_const) (hmin _ (hshift w hw))
  · have hfd := (((hsm _ (hshift w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const logarithmicGraphStep)).fderiv
    change |fderiv ℝ (u ∘ fun x => id x - logarithmicGraphStep) w d| ≤ _
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have h1 := hsl _ (hshift w hw) d
    have hre : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rwa [hre] at h1

/-- Base turn index shifting `w.im > α_mid` into `(α_mid, α_mid + 2π + 1/4)`. -/
def cm1II38JOf (α_mid : ℝ) (w : ℂ) : ℕ :=
  ⌊max 0 ((w.im - (α_mid + 1 / 4)) / (2 * Real.pi))⌋₊

/-- Base point in `(α_mid, α_mid + 2π + 1/4)` obtained by subtracting `cm1II38JOf α_mid w` turns. -/
def cm1II38WBase (α_mid : ℝ) (w : ℂ) : ℂ :=
  (w.re : ℂ) + ((w.im - (cm1II38JOf α_mid w : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I

theorem cm1II38WBase_im {α_mid : ℝ} {w : ℂ} (hwim : α_mid < w.im) :
    α_mid < (cm1II38WBase α_mid w).im ∧ (cm1II38WBase α_mid w).im < α_mid + 2 * Real.pi + 1 / 4 := by
  have hwb : (cm1II38WBase α_mid w).im = w.im - (cm1II38JOf α_mid w : ℝ) * (2 * Real.pi) := by
    simp [cm1II38WBase]
  rw [hwb]
  by_cases hle : w.im ≤ α_mid + 1 / 4
  · have hmax : max 0 ((w.im - (α_mid + 1 / 4)) / (2 * Real.pi)) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by positivity))
    have hj0 : cm1II38JOf α_mid w = 0 := by dsimp only [cm1II38JOf]; rw [hmax, Nat.floor_zero]
    rw [hj0]; simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨hwim, by linarith only [hle, Real.pi_pos]⟩
  · push Not at hle
    have ht_pos : 0 < (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) :=
      div_pos (by linarith only [hle]) (by positivity)
    have hmax : max 0 ((w.im - (α_mid + 1 / 4)) / (2 * Real.pi)) =
        (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) := max_eq_right ht_pos.le
    have hfl1 : (cm1II38JOf α_mid w : ℝ) ≤ (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) := by
      dsimp only [cm1II38JOf]; rw [hmax]; exact Nat.floor_le ht_pos.le
    have hfl2 : (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) < (cm1II38JOf α_mid w : ℝ) + 1 := by
      dsimp only [cm1II38JOf]; rw [hmax]; exact Nat.lt_floor_add_one _
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl1
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩

theorem cm1II38JOf_le_N {N_tot : ℕ} {α_mid : ℝ} {w : ℂ}
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid) (hwim : w.im < (N_tot : ℝ) * Real.pi + 11 / 32) :
    cm1II38JOf α_mid w ≤ N_tot := by
  by_cases hle : w.im ≤ α_mid + 1 / 4
  · have hmax : max 0 ((w.im - (α_mid + 1 / 4)) / (2 * Real.pi)) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by positivity))
    have hj0 : cm1II38JOf α_mid w = 0 := by dsimp only [cm1II38JOf]; rw [hmax, Nat.floor_zero]
    omega
  · push Not at hle
    have ht_pos : 0 < (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) :=
      div_pos (by linarith only [hle]) (by positivity)
    have hlt : (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) < (N_tot : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [hwim, hα_lo, Real.pi_gt_three]
    have hfl : (cm1II38JOf α_mid w : ℝ) < (N_tot : ℝ) + 1 := by
      dsimp only [cm1II38JOf]; rw [max_eq_right ht_pos.le]
      exact (Nat.floor_le ht_pos.le).trans_lt hlt
    have : cm1II38JOf α_mid w < N_tot + 1 := by exact_mod_cast hfl
    omega

theorem cm1II38JOf_sub {α_mid : ℝ} {w : ℂ} (hwim : α_mid + 2 * Real.pi + 1 / 4 < w.im) :
    cm1II38JOf α_mid w = cm1II38JOf α_mid (w - logarithmicGraphStep) + 1 ∧
      cm1II38WBase α_mid w = cm1II38WBase α_mid (w - logarithmicGraphStep) := by
  have him' : (w - logarithmicGraphStep).im = w.im - 2 * Real.pi := by simp [logarithmicGraphStep]
  have ht' : 0 ≤ ((w - logarithmicGraphStep).im - (α_mid + 1 / 4)) / (2 * Real.pi) := by
    rw [him']; exact div_nonneg (by linarith only [hwim]) (by positivity)
  have hrel : (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) =
      ((w - logarithmicGraphStep).im - (α_mid + 1 / 4)) / (2 * Real.pi) + 1 := by
    rw [him']; field_simp [Real.pi_ne_zero]; ring
  have hj : cm1II38JOf α_mid w = cm1II38JOf α_mid (w - logarithmicGraphStep) + 1 := by
    dsimp only [cm1II38JOf]
    rw [max_eq_right ht', hrel, max_eq_right (by linarith only [ht']), Nat.floor_add_one ht']
  refine ⟨hj, ?_⟩
  dsimp only [cm1II38WBase]; rw [hj]
  apply Complex.ext
  · simp [logarithmicGraphStep]
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, Nat.cast_add, Nat.cast_one, him']; ring

/-- Factored Heinz slope-sharpening step for `cm1_spacer_single_pass_half`: given the base sheet
`u_M` and recovered chain sheet `u_log` with cumulative bound `hcum_on_ch`, sharpens `|∇u_log(w₀)|`
to `≤ (τ_known + 4 √(10 · 21504 · cm1II38C3 N_tot · δ₃)) · exp w₀.re`. -/
theorem cm1II38_step_sharpen_at
    {N_tot : ℕ} (hN_tot : 1 ≤ N_tot)
    {r₂ s s_cur r_in_prev r_in_cur r_out_cur α_mid θ_lo_ch θ_hi_ch δ₃ τ_known : ℝ}
    {u_M u_log : ℂ → ℝ} {w₀ : ℂ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (hs_cur_pos : 0 < s_cur) (hs_cur_lt : s_cur < s)
    (hrin_lo : 2 * s ≤ r_in_prev) (hrin_diff : r_in_cur - r_in_prev = s / (20 * (cm1II38KSteps N_tot : ℝ)))
    (hrout_pos : 0 < r_out_cur)
    (hrout_eq : r_out_cur = 3 * s_cur - s / (20 * (cm1II38KSteps N_tot : ℝ)))
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hδ0 : 0 ≤ δ₃) (hC3δ_small : cm1II38C3 N_tot * δ₃ ≤ 39 / 10 ^ 32)
    (hτ_le : τ_known ≤ 1 / 10 ^ 6)
    (hsm_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), ContDiffAt ℝ ∞ u_M w)
    (hmin_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_M) w = 0)
    (hsl_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ_known * Real.exp w.re * ‖d‖)
    (hgap_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧ u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * s)
    (hsm_log : ∀ w ∈ cm1LogBand (2 * s_cur) (3 * s_cur) θ_lo_ch θ_hi_ch, ContDiffAt ℝ ∞ u_log w)
    (hmin_log : ∀ w ∈ cm1LogBand (2 * s_cur) (3 * s_cur) θ_lo_ch θ_hi_ch,
      coordinateMeanCurvature (logarithmicGraph u_log) w = 0)
    (hsl_log : ∀ w ∈ cm1LogBand (2 * s_cur) (3 * s_cur) θ_lo_ch θ_hi_ch,
      ∀ d : ℂ, |fderiv ℝ u_log w d| ≤ spacerS1 * Real.exp w.re * ‖d‖)
    (hcum_on_ch : ∀ w ∈ cm1LogBand (2 * s_cur) (3 * s_cur) θ_lo_ch θ_hi_ch, r_in_prev < Real.exp w.re →
      0 ≤ u_log w - u_M (cm1II38WBase α_mid w) ∧
      u_log w - u_M (cm1II38WBase α_mid w) ≤
        (cm1II38JOf α_mid w : ℝ) *
          (cm1II38Ceil N_tot) ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1)) * (δ₃ * s))
    (hw₀_re_lo : Real.log r_in_cur < w₀.re) (hw₀_re_hi : w₀.re < Real.log r_out_cur)
    (hw₀_im_lo : α_mid + 1 / 4 < w₀.im) (hw₀_im_hi : w₀.im < (N_tot : ℝ) * Real.pi + 11 / 32)
    (hch_lo_margin : θ_lo_ch + 1 / 40 ≤ w₀.im) (hch_hi_margin : w₀.im + 1 / 40 ≤ θ_hi_ch) :
    ∀ d : ℂ, |fderiv ℝ u_log w₀ d| ≤
      (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)) * Real.exp w₀.re * ‖d‖ := by
  intro d
  set K := cm1II38KSteps N_tot
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  set s_H : ℝ := s / (4 * (K : ℝ))
  have hsH_pos : 0 < s_H := by positivity
  have hsH_div5 : s_H / 5 = s / (20 * (K : ℝ)) := by dsimp only [s_H]; ring
  have hsH5_le : s_H / 5 ≤ s / 40 := by
    rw [hsH_div5, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR]
  set C_step := (cm1II38Ceil N_tot) ^ (K * (cm1II38PStep + 1))
  have hCstep_ge1 : 1 ≤ C_step := one_le_pow₀ (cm1II38Ceil_ge_one N_tot)
  have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
  set w_tot := (K : ℝ) * C_step * (δ₃ * s)
  have hwtot_val : w_tot = cm1II38C3 N_tot * δ₃ * s_H := by
    have h := cm1II38_wtot_div_sH hN_tot (δ₃ := δ₃) hs.ne'
    simpa [K, C_step, s_H, w_tot] using (div_eq_iff hsH_pos.ne').mp h
  have hrin_pos : 0 < r_in_prev := by linarith only [hrin_lo, hs]
  have hrin_cur_ge : 2 * s < r_in_cur := by linarith only [hrin_lo, hrin_diff, hsH_div5, hsH_pos]
  set j₀ : ℕ := cm1II38JOf α_mid w₀
  have hj₀_le : j₀ ≤ N_tot := cm1II38JOf_le_N hα_lo hw₀_im_hi
  have hw₀_j0_bounds : α_mid + 1 / 4 + (j₀ : ℝ) * (2 * Real.pi) ≤ w₀.im ∧
      w₀.im < α_mid + 1 / 4 + 2 * Real.pi + (j₀ : ℝ) * (2 * Real.pi) := by
    have ht_pos : 0 < (w₀.im - (α_mid + 1 / 4)) / (2 * Real.pi) :=
      div_pos (by linarith only [hw₀_im_lo]) (by positivity)
    have hfl1 : (j₀ : ℝ) ≤ (w₀.im - (α_mid + 1 / 4)) / (2 * Real.pi) := by
      dsimp only [j₀, cm1II38JOf]; rw [max_eq_right ht_pos.le]; exact Nat.floor_le ht_pos.le
    have hfl2 : (w₀.im - (α_mid + 1 / 4)) / (2 * Real.pi) < (j₀ : ℝ) + 1 := by
      dsimp only [j₀, cm1II38JOf]; rw [max_eq_right ht_pos.le]; exact Nat.lt_floor_add_one _
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl1
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  set θ_lo_sh := max θ_lo_ch (α_mid + 1 / 8 + (j₀ : ℝ) * (2 * Real.pi))
  set θ_hi_sh := min θ_hi_ch (α_mid + 3 / 8 + 2 * Real.pi + (j₀ : ℝ) * (2 * Real.pi))
  set B_sh := cm1LogBand r_in_prev (3 * s_cur) θ_lo_sh θ_hi_sh
  let u₁ : ℂ → ℝ := fun w => u_M (w - (j₀ : ℂ) * logarithmicGraphStep)
  have hexp_j0 : ∀ w : ℂ, Complex.exp (w - (j₀ : ℂ) * logarithmicGraphStep) = Complex.exp w := fun w => by
    unfold logarithmicGraphStep
    rw [Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
  have hBsh_sub_M : ∀ w ∈ B_sh,
      w - (j₀ : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi) := by
    intro w hw
    have hre : (w - (j₀ : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w - (j₀ : ℂ) * logarithmicGraphStep).im = w.im - (j₀ : ℝ) * (2 * Real.pi) := by
      simp [logarithmicGraphStep]
    have h1 : α_mid + 1 / 8 + (j₀ : ℝ) * (2 * Real.pi) < w.im :=
      lt_of_le_of_lt (le_max_right _ _) hw.2.2.1
    have h2 : w.im < α_mid + 3 / 8 + 2 * Real.pi + (j₀ : ℝ) * (2 * Real.pi) :=
      lt_of_lt_of_le hw.2.2.2 (min_le_right _ _)
    exact ⟨by rw [hre]; exact lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hrin_lo, hs])) hw.1,
      by rw [hre]; exact hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hs_cur_lt])),
      by rw [him]; linarith only [h1], by rw [him]; linarith only [h2, Real.pi_gt_three]⟩
  have hBsh_sub_ch : B_sh ⊆ cm1LogBand (2 * s_cur) (3 * s_cur) θ_lo_ch θ_hi_ch := fun w hw =>
    ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hrin_lo, hs_cur_lt])) hw.1,
      hw.2.1, lt_of_le_of_lt (le_max_left _ _) hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (min_le_left _ _)⟩
  have hclose_sh : ∀ w ∈ B_sh, |u_log w - u₁ w| ≤ w_tot := by
    intro w hw
    have hre_gt : r_in_prev < Real.exp w.re := by
      rw [← Real.exp_log hrin_pos]; exact Real.exp_lt_exp.mpr hw.1
    have hcm := hcum_on_ch w (hBsh_sub_ch hw) hre_gt
    have hw_lo : α_mid + 1 / 8 + (j₀ : ℝ) * (2 * Real.pi) < w.im :=
      lt_of_le_of_lt (le_max_right _ _) hw.2.2.1
    have hw_hi : w.im < α_mid + 3 / 8 + 2 * Real.pi + (j₀ : ℝ) * (2 * Real.pi) :=
      lt_of_lt_of_le hw.2.2.2 (min_le_right _ _)
    have hjw_le : cm1II38JOf α_mid w ≤ j₀ + 1 := by
      have ht : (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) < (j₀ : ℝ) + 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith only [hw_hi, Real.pi_gt_three]
      by_cases h0 : (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) ≤ 0
      · have : cm1II38JOf α_mid w = 0 := by dsimp only [cm1II38JOf]; rw [max_eq_left h0, Nat.floor_zero]
        omega
      · push Not at h0
        have hfl : (cm1II38JOf α_mid w : ℝ) < (j₀ : ℝ) + 2 := by
          dsimp only [cm1II38JOf]; rw [max_eq_right h0.le]; exact (Nat.floor_le h0.le).trans_lt ht
        have : cm1II38JOf α_mid w < j₀ + 2 := by exact_mod_cast hfl
        omega
    have hjw_ge : j₀ ≤ cm1II38JOf α_mid w + 1 := by
      by_cases hj0z : j₀ = 0
      · omega
      · have hpos_t : 0 < (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) := by
          have hj01 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0z
          exact div_pos (by nlinarith only [hw_lo, hj01, Real.pi_gt_three]) (by positivity)
        have hge : ((j₀ - 1 : ℕ) : ℝ) ≤ (w.im - (α_mid + 1 / 4)) / (2 * Real.pi) := by
          have hcast : ((j₀ - 1 : ℕ) : ℝ) + 1 = (j₀ : ℝ) := by
            have : j₀ - 1 + 1 = j₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0z)
            exact_mod_cast this
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hw_lo, hcast, Real.pi_gt_three]
        have hfl : j₀ - 1 ≤ cm1II38JOf α_mid w := by
          dsimp only [cm1II38JOf]; rw [max_eq_right hpos_t.le]
          exact (Nat.le_floor_iff hpos_t.le).mpr hge
        omega
    have hj_K : ((j₀ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      have : j₀ + 1 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
      exact_mod_cast this
    have hjw_K : (cm1II38JOf α_mid w : ℝ) ≤ (K : ℝ) := by
      have : cm1II38JOf α_mid w ≤ K := by dsimp only [K, cm1II38KSteps]; omega
      exact_mod_cast this
    have h0 : 0 ≤ C_step * (δ₃ * s) := mul_nonneg (by linarith only [hCstep_ge1]) hδs0
    have h3cases : cm1II38JOf α_mid w = j₀ ∨ cm1II38JOf α_mid w + 1 = j₀ ∨ cm1II38JOf α_mid w = j₀ + 1 := by omega
    rcases h3cases with heq | hlo_j | hhi_j
    · have hwb : cm1II38WBase α_mid w = w - (j₀ : ℂ) * logarithmicGraphStep := by
        dsimp only [cm1II38WBase, logarithmicGraphStep]; rw [heq]; apply Complex.ext <;> simp
      change |u_log w - u_M (w - (j₀ : ℂ) * logarithmicGraphStep)| ≤ w_tot
      rw [← hwb, abs_of_nonneg hcm.1]
      dsimp only [w_tot, C_step] at hcm ⊢; nlinarith only [hcm.2, hjw_K, h0]
    · have hwb : cm1II38WBase α_mid w = (w - (j₀ : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by
        have hj0_cast : (j₀ : ℝ) = (cm1II38JOf α_mid w : ℝ) + 1 := by exact_mod_cast hlo_j.symm
        dsimp only [cm1II38WBase, logarithmicGraphStep]; apply Complex.ext
        · simp
        · simp [hj0_cast]; ring
      have hM_in : w - (j₀ : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) := by
        have hbm := hBsh_sub_M w hw
        refine ⟨hbm.1, hbm.2.1, hbm.2.2.1, ?_⟩
        have hwb_lt := (cm1II38WBase_im (α_mid := α_mid)
          (by nlinarith only [hw_lo, Real.pi_pos, (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ (j₀ : ℝ))] : α_mid < w.im)).2
        have hwb_im2 : (cm1II38WBase α_mid w).im = (w - (j₀ : ℂ) * logarithmicGraphStep).im + 2 * Real.pi := by
          rw [hwb]; simp [logarithmicGraphStep]
        linarith only [hwb_lt, hwb_im2, Real.pi_gt_three]
      have hgM := hgap_M _ hM_in
      rw [← hwb] at hgM
      change |u_log w - u_M (w - (j₀ : ℂ) * logarithmicGraphStep)| ≤ w_tot
      rw [abs_of_nonneg (by linarith only [hcm.1, hgM.1])]
      have hj_cast : (cm1II38JOf α_mid w : ℝ) + 1 = (j₀ : ℝ) := by exact_mod_cast hlo_j
      have hj0_K : (j₀ : ℝ) ≤ (K : ℝ) := by push_cast at hj_K; linarith only [hj_K]
      have hδ_le_C : δ₃ * s ≤ C_step * (δ₃ * s) := by nlinarith only [hCstep_ge1, hδs0]
      dsimp only [w_tot, C_step] at hcm ⊢
      nlinarith only [hcm.2, hgM.2, hδ_le_C, hj_cast, hj0_K, h0]
    · have hwb : cm1II38WBase α_mid w + logarithmicGraphStep = w - (j₀ : ℂ) * logarithmicGraphStep := by
        have hj_cast : (cm1II38JOf α_mid w : ℝ) = (j₀ : ℝ) + 1 := by exact_mod_cast hhi_j
        dsimp only [cm1II38WBase, logarithmicGraphStep]; apply Complex.ext
        · simp
        · simp [hj_cast]; ring
      have hwb_M : cm1II38WBase α_mid w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) := by
        have hbm := hBsh_sub_M w hw
        have hre_wb : (cm1II38WBase α_mid w).re = (w - (j₀ : ℂ) * logarithmicGraphStep).re := by
          simp [cm1II38WBase, logarithmicGraphStep]
        have him_wb : (cm1II38WBase α_mid w).im = (w - (j₀ : ℂ) * logarithmicGraphStep).im - 2 * Real.pi := by
          have h1 := congrArg Complex.im hwb
          rw [add_im] at h1
          have h2 : logarithmicGraphStep.im = 2 * Real.pi := by simp [logarithmicGraphStep]
          linarith only [h1, h2]
        refine ⟨by rw [hre_wb]; exact hbm.1, by rw [hre_wb]; exact hbm.2.1,
          (cm1II38WBase_im (α_mid := α_mid)
            (by nlinarith only [hw_lo, Real.pi_pos, (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ (j₀ : ℝ))] : α_mid < w.im)).1, ?_⟩
        rw [him_wb]
        have him2 : (w - (j₀ : ℂ) * logarithmicGraphStep).im = w.im - (j₀ : ℝ) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]
        linarith only [him2, hw_hi, Real.pi_gt_three]
      have hgM := hgap_M _ hwb_M
      rw [hwb] at hgM
      change |u_log w - u_M (w - (j₀ : ℂ) * logarithmicGraphStep)| ≤ w_tot
      have hKC_ge1 : 1 ≤ (K : ℝ) * C_step := by nlinarith only [hKR, hCstep_ge1]
      have hδ_le_w : δ₃ * s ≤ w_tot := by dsimp only [w_tot]; nlinarith only [hKC_ge1, hδs0]
      rw [abs_le]; constructor
      · linarith only [hcm.1, hgM.2, hδ_le_w]
      · dsimp only [w_tot, C_step] at hcm ⊢; nlinarith only [hcm.2, hgM.1, hjw_K, h0]
  have hexp_w0_lo : r_in_cur < Real.exp w₀.re := by
    rw [← Real.exp_log (by linarith only [hrin_cur_ge, hs] : 0 < r_in_cur)]
    exact Real.exp_lt_exp.mpr hw₀_re_lo
  have hexp_w0_hi : Real.exp w₀.re < r_out_cur := by
    rw [← Real.exp_log hrout_pos]; exact Real.exp_lt_exp.mpr hw₀_re_hi
  have hang_step_small : 2 * ((s_H / 5) / Real.exp w₀.re) ≤ 1 / 40 := by
    have h2s_lt : 2 * s < Real.exp w₀.re := hrin_cur_ge.trans hexp_w0_lo
    have h1 : (s_H / 5) / Real.exp w₀.re ≤ (s / 40) / (2 * s) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; nlinarith only [hsH5_le, h2s_lt, hs]
    have h2 : (s / 40) / (2 * s) = 1 / 80 := by field_simp [hs.ne']; ring
    linarith only [h1, h2]
  have hw₀_Bsh : w₀ ∈ B_sh :=
    ⟨lt_trans (Real.log_lt_log hrin_pos (by linarith only [hrin_diff, hsH_div5, hsH_pos])) hw₀_re_lo,
      hw₀_re_hi.trans (Real.log_lt_log hrout_pos (by rw [hrout_eq]; linarith only [hsH_div5, hsH_pos])),
      max_lt (by linarith only [hch_lo_margin]) (by linarith only [hw₀_j0_bounds.1]),
      lt_min (by linarith only [hch_hi_margin]) (by linarith only [hw₀_j0_bounds.2])⟩
  have hsharp := cm1_spacer_sharpen_logBand (u₁ := u₁) (u₂ := u_log) (w₀ := w₀) hrin_pos hsH_pos
    (by dsimp only [w_tot]; positivity)
    (by rw [hwtot_val]; nlinarith only [hC3δ_small, hsH_pos])
    (by linarith only [hsH5_le, hexp_w0_lo, hrin_cur_ge, hs])
    (by linarith only [hexp_w0_lo, hrin_diff, hsH_div5])
    (by linarith only [hexp_w0_hi, hrout_eq, hsH_div5])
    (by dsimp only [θ_lo_sh]
        rcases max_cases θ_lo_ch (α_mid + 1 / 8 + (j₀ : ℝ) * (2 * Real.pi)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith only [hch_lo_margin, hang_step_small]
        · rw [hm]; linarith only [hw₀_j0_bounds.1, hang_step_small])
    (by dsimp only [θ_hi_sh]
        exact le_min (by linarith only [hch_hi_margin, hang_step_small])
          (by linarith only [hw₀_j0_bounds.2, hang_step_small]))
    (fun w hw => (hsm_M _ (hBsh_sub_M w hw)).comp w (contDiffAt_id.sub contDiffAt_const))
    (fun w hw => hsm_log w (hBsh_sub_ch hw))
    (fun w hw => by
      have hgerm1 : logarithmicGraph u₁ =ᶠ[𝓝 w]
          logarithmicGraph u_M ∘ (fun z => z - (j₀ : ℂ) * logarithmicGraphStep) :=
        Filter.Eventually.of_forall fun z => by ext j; fin_cases j <;> simp [logarithmicGraph, u₁, hexp_j0]
      change coordinateMeanCurvature (logarithmicGraph u₁) w = 0
      rw [coordinateMeanCurvature_congr hgerm1]
      exact minimal_surface_reparametrization (f := fun z => z - (j₀ : ℂ) * logarithmicGraphStep)
        ((logarithmicGraph_contDiffAt (hsm_M _ (hBsh_sub_M w hw))).of_le (by norm_num))
        ((contDiffAt_id (n := (2 : WithTop ℕ∞))).sub contDiffAt_const) (hmin_M _ (hBsh_sub_M w hw)))
    (fun w hw => hmin_log w (hBsh_sub_ch hw))
    (fun w hw d' => by
      have hfd := (((hsm_M _ (hBsh_sub_M w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub_const _)).fderiv
      change |fderiv ℝ (u_M ∘ fun x => id x - (j₀ : ℂ) * logarithmicGraphStep) w d'| ≤ _
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have h1 := hsl_M _ (hBsh_sub_M w hw) d'
      have hre : (w - (j₀ : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
      rw [hre] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hτ_le]) (Real.exp_pos _).le) (norm_nonneg d')))
    (fun w hw d' => (hsl_log w (hBsh_sub_ch hw) d').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num [spacerS1, spacerKappa, spacerRho] :
        spacerS1 ≤ 1 / 4) (Real.exp_pos _).le) (norm_nonneg d')))
    (fun d' => by
      have hfd := (((hsm_M _ (hBsh_sub_M w₀ hw₀_Bsh)).differentiableAt (by simp)).hasFDerivAt.comp w₀
        ((hasFDerivAt_id w₀).sub_const _)).fderiv
      change |fderiv ℝ (u_M ∘ fun x => id x - (j₀ : ℂ) * logarithmicGraphStep) w₀ d'| ≤ _
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      have h1 := hsl_M _ (hBsh_sub_M w₀ hw₀_Bsh) d'
      have hre : (w₀ - (j₀ : ℂ) * logarithmicGraphStep).re = w₀.re := by simp [logarithmicGraphStep]
      rwa [hre] at h1)
    hclose_sh d
  have hdiv_eq : 10 * (7 * 3072) * w_tot / s_H = 10 * (7 * 3072) * cm1II38C3 N_tot * δ₃ := by
    rw [mul_div_assoc, show w_tot / s_H = cm1II38C3 N_tot * δ₃ by
      rw [hwtot_val, mul_div_cancel_right₀ _ hsH_pos.ne']]
    ring
  rwa [hdiv_eq] at hsharp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_strip_of_lift
#print axioms TwoAxisHelicoid.cm1_spacer_injOn_of_strictOrder
#print axioms TwoAxisHelicoid.cm1II38_step_sharpen_at
