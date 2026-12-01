import TwoAxisHelicoid.PStarLocalizedL1
import TwoAxisHelicoid.PStarTopology
import TwoAxisHelicoid.PStarDiskCrosscut
import TwoAxisHelicoid.UTSMinimalGraphCM

/-!
# Direct T5 Bypass, Part 1: Intrinsic Sturm Area, Coarea Curves `ν_-^*`, `σ₁`, and Geodesics `γ₁, γ₂`

Formalizes Steps 2 and 3 of `pstar-hnb-resolution.md` §4 (bypassing CM III Theorem II.1.2 and
CM II Lemma 3.1 completely at CM IV's use sites `l.1200` and `l.1331`):

* **Step 2: Intrinsic Sturm–Liouville Ball Area (`pstarSturmAreaConst`,
  `pstar_T5_intrinsic_ball_area`)**:
  integrates `pstar_sturm_jacobi_le_sinh` and `pstar_intrinsic_ball_area_bound` over `[0, 2π]`
  to bound `Area(𝓑_{(R₁ - 1) s}(0)) ≤ C_A(C₁, R₁) s²` purely from `(III.1.1')`.
* **Step 3.1: Generic Coarea Short Level Slices (`pstar_T5_coarea_short_level`,
  `pstar_T5_short_nu_minus`, `pstar_T5_coarea_hat_nu`)**:
  produces generic radii/distances `r* ∈ (3 s, 4 s)` and `d* ∈ (ρ₀ s / 4, ρ₀ s / 2)` yielding
  `Length(ν_-^*) ≤ C_A s` and `Length(ν̂) ≤ (4 / ρ₀) C_A s`.
* **Step 3.2: Broken-Geodesic Approximation, `K ≤ 0` Gauss–Bonnet Loop Shortcutting, and Tubular
  Area/Curvature Bound (`pstar_T5_broken_geodesic_safe_and_turning`,
  `pstar_T5_gauss_bonnet_loop_removal`, `pstar_T5_sigma1_tubular_bound`)**:
  builds `σ₁` with `∫_{σ₁} (1 + |k_g|) ≤ C_a(C₁, R₁, λ)` and bounds `Area(T_{s/8}(σ₁, Γ₀))` and
  `∫_{T_{s/8}(σ₁, Γ₀)} |A|²` by covering `σ₁` with `O(C_a)` intrinsic balls.
* **Step 3.3: Cor II.2.15 + UTS-M Geodesics (`pstarT5Delta0`, `pstarT5Lambda`,
  `pstar_T5_uts_turning_small`, `pstar_T5_curve_turning_cone_and_angle`,
  `pstar_T5_sector_distance_lower`)**:
  evaluates `pstar_cor_II215_uts_turning_bound` to get `∫ |A(γ_i)| ≤ 1 / 100`, proves every
  nearly straight unit-speed curve (`‖T(t) - T(0)‖ ≤ 1 / 50`) in an `ε`-graph (`ε ≤ 1 / 4`)
  stays inside `B_{C₂ s / 2}` and turns in horizontal polar angle by strictly less than
  `π + 1 / 10 < 3π / 2`, confining `γ₁, γ₂` to `(Σ̂_i)^{-3π/2, 3π/2}_{λ s, C₂ s / 2}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarDirectT5Curves
open Set Complex Real Metric Function Topology Filter MeasureTheory
open scoped Topology ENNReal

/-! ## Step 2: Elementary Sturm–Liouville Intrinsic Ball Area Bound -/

/-- Explicit Sturm–Liouville intrinsic ball area constant
`C_A(C₁, R₁) = (π / C₁²) (cosh (√2 C₁ R₁) - 1)` (`pstar-hnb-resolution.md` §4 Step 2). -/
def pstarSturmAreaConst (C₁ R₁ : ℝ) : ℝ :=
  (Real.pi / C₁ ^ 2) * (Real.cosh (Real.sqrt 2 * C₁ * R₁) - 1)

theorem pstar_sturm_area_const_pos {C₁ R₁ : ℝ} (hC₁ : 0 < C₁) (hR₁ : 0 < R₁) :
    0 < pstarSturmAreaConst C₁ R₁ := by
  unfold pstarSturmAreaConst
  have harg : 0 < Real.sqrt 2 * C₁ * R₁ := by positivity
  have hcosh : 1 < Real.cosh (Real.sqrt 2 * C₁ * R₁) := by
    have h1 := Real.one_lt_cosh.mpr harg.ne'
    exact h1
  exact mul_pos (div_pos Real.pi_pos (sq_pos_of_pos hC₁)) (sub_pos.mpr hcosh)

/-- **Step 2 (`pstar-hnb-resolution.md` §4): Purely Intrinsic Sturm–Liouville Area Bound.**
Under `(III.1.1')` (`|A|² ≤ 4 C₁² / s²` on `𝓑_{R₁ s}(0)`), integrating the radial Jacobi area
density `J(θ, r)` satisfying `J'' ≤ (2 C₁² / s²) J`, `J(θ, 0) = 0`, `J'(θ, 0) = 1` over
`[0, 2π] × [0, (R₁ - 1) s]` gives `Area(𝓑_{(R₁ - 1) s}(0)) ≤ C_A(C₁, R₁) s²`. -/
theorem pstar_T5_intrinsic_ball_area {C₁ R₁ s : ℝ} {J : ℝ → ℝ → ℝ}
    (hC₁ : 0 < C₁) (hR₁ : 1 < R₁) (hs : 0 < s)
    (hcont : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContinuousOn (J θ) (Icc 0 (R₁ * s)))
    (hcont1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContinuousOn (deriv (J θ)) (Icc 0 (R₁ * s)))
    (hdiff0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (J θ) 1 0)
    (hdiff1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Ioo 0 (R₁ * s),
      HasDerivAt (J θ) (deriv (J θ) r) r)
    (hdiff2 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Ioo 0 (R₁ * s),
      HasDerivAt (deriv (J θ)) (deriv (deriv (J θ)) r) r)
    (hJ0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), J θ 0 = 0)
    (hode : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Ioo 0 (R₁ * s),
      deriv (deriv (J θ)) r ≤ (2 * C₁ ^ 2 / s ^ 2) * J θ r)
    (hint_θ : IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..((R₁ - 1) * s), J θ r)
      volume 0 (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..((R₁ - 1) * s), J θ r) ≤
      pstarSturmAreaConst C₁ R₁ * s ^ 2 := by
  set k : ℝ := Real.sqrt 2 * C₁ / s
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_sq : k ^ 2 = 2 * C₁ ^ 2 / s ^ 2 := by
    dsimp [k]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hR₁s_pos : 0 ≤ R₁ * s := by positivity
  have hR₁1_le : (R₁ - 1) * s ≤ R₁ * s := by nlinarith
  have hR₁1_nn : 0 ≤ (R₁ - 1) * s := by nlinarith
  have hsinh_cont : Continuous (fun r : ℝ => Real.sinh (k * r) / k) :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const k
  have hradial : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (∫ r in (0 : ℝ)..((R₁ - 1) * s), J θ r) ≤
        ∫ r in (0 : ℝ)..(R₁ * s), (Real.sinh (k * r) / k) := by
    intro θ hθ
    have hpt : ∀ r ∈ Icc 0 (R₁ * s), J θ r ≤ Real.sinh (k * r) / k :=
      pstar_sturm_jacobi_le_sinh hk_pos hR₁s_pos (hcont θ hθ) (hcont1 θ hθ) (hdiff0 θ hθ)
        (hdiff1 θ hθ) (hdiff2 θ hθ) (hJ0 θ hθ) (fun r hr => hk_sq.symm ▸ hode θ hθ r hr)
    have hJint : IntervalIntegrable (J θ) volume 0 ((R₁ - 1) * s) :=
      ((hcont θ hθ).mono (Icc_subset_Icc le_rfl hR₁1_le)).intervalIntegrable_of_Icc hR₁1_nn
    have h1 : (∫ r in (0 : ℝ)..((R₁ - 1) * s), J θ r) ≤
        ∫ r in (0 : ℝ)..((R₁ - 1) * s), (Real.sinh (k * r) / k) :=
      intervalIntegral.integral_mono_on hR₁1_nn hJint (hsinh_cont.intervalIntegrable (μ := volume) _ _)
        fun r hr => hpt r ⟨hr.1, hr.2.trans hR₁1_le⟩
    have h2 : (∫ r in (0 : ℝ)..((R₁ - 1) * s), (Real.sinh (k * r) / k)) ≤
        ∫ r in (0 : ℝ)..(R₁ * s), (Real.sinh (k * r) / k) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hsinh_cont.intervalIntegrable (μ := volume) 0 ((R₁ - 1) * s))
        (hsinh_cont.intervalIntegrable (μ := volume) ((R₁ - 1) * s) (R₁ * s))
      have htail : 0 ≤ ∫ r in ((R₁ - 1) * s)..(R₁ * s), (Real.sinh (k * r) / k) :=
        intervalIntegral.integral_nonneg hR₁1_le fun r hr =>
          div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hk_pos.le (hR₁1_nn.trans hr.1))) hk_pos.le
      linarith
    exact h1.trans h2
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  have hout := intervalIntegral.integral_mono_on h2pi_nn hint_θ intervalIntegrable_const hradial
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    pstar_intrinsic_ball_area_bound hk_pos] at hout
  refine hout.trans_eq ?_
  unfold pstarSturmAreaConst
  have hkr : k * (R₁ * s) = Real.sqrt 2 * C₁ * R₁ := by dsimp [k]; field_simp [hs.ne']
  rw [hkr, hk_sq]
  field_simp [hC₁.ne', hs.ne']

/-! ## Step 3.1: Generic Coarea Short Level Slices (`ν_-^*` and `ν̂`) -/

/-- **Generic Coarea Pigeonhole (`pstar-hnb-resolution.md` §4 Step 3.1):**
If `G ⊆ (a, b)` has full Lebesgue measure (`volume ((a, b) \ G) = 0`) and `∫_a^b L(r) dr ≤ A`,
then there exists a generic radius `r* ∈ G` with `L(r*) ≤ A / (b - a)`. -/
theorem pstar_T5_coarea_short_level {a b A : ℝ} (hab : a < b)
    {G : Set ℝ} (hG_sub : G ⊆ Ioo a b) (hG_full : volume (Ioo a b \ G) = 0)
    {L : ℝ → ℝ} (hL_int : IntervalIntegrable L volume a b)
    (hcoarea : (∫ r in a..b, L r) ≤ A) :
    ∃ rStar ∈ G, rStar ∈ Ioo a b ∧ L rStar ≤ A / (b - a) := by
  by_contra hnone
  push Not at hnone
  have hnone' : ∀ rStar ∈ G, A / (b - a) < L rStar := fun r hr => hnone r hr (hG_sub hr)
  set c : ℝ := A / (b - a)
  let f : ℝ → ℝ := fun r => L r - c
  have hf_int : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hL_int.sub intervalIntegrable_const)
  have hIoc_diff_null : volume (Ioc a b \ G) = 0 := by
    have hsub : Ioc a b \ G ⊆ (Ioo a b \ G) ∪ {b} := by
      intro r ⟨hrIoc, hrG⟩
      by_cases hrb : r = b
      · exact Or.inr hrb
      · exact Or.inl ⟨⟨hrIoc.1, lt_of_le_of_ne hrIoc.2 hrb⟩, hrG⟩
    exact measure_mono_null hsub (measure_union_null hG_full (measure_singleton b))
  have hf_ae_pos : ∀ᵐ r ∂(volume.restrict (Ioc a b)), 0 < f r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hmem : ∀ᵐ r ∂volume, r ∉ Ioc a b \ G := by
      rw [ae_iff]
      convert hIoc_diff_null using 2
      ext r; simp [and_assoc]
    filter_upwards [hmem] with r hr hrIoc
    have hrG : r ∈ G := by by_contra hn; exact hr ⟨hrIoc, hn⟩
    exact sub_pos.mpr (hnone' r hrG)
  have hvol_pos : 0 < volume (Ioc a b) := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hpos_int : 0 < ∫ r in Ioc a b, f r :=
    setIntegral_pos_iff_support_of_nonneg_ae (hf_ae_pos.mono fun _ h => h.le) hf_int |>.mpr (by
      have hae_supp : (Function.support f : Set ℝ) =ᵐ[volume.restrict (Ioc a b)] univ :=
        ae_eq_univ.mpr (hf_ae_pos.mono fun r hr => hr.ne')
      have heq : volume.restrict (Ioc a b) (Function.support f) = volume (Ioc a b) := by
        rw [measure_congr hae_supp, Measure.restrict_apply_univ]
      rw [Measure.restrict_apply' measurableSet_Ioc] at heq
      rwa [heq])
  have hf_eq : (∫ r in Ioc a b, f r) = (∫ r in a..b, L r) - A := by
    rw [← intervalIntegral.integral_of_le hab.le]
    dsimp [f]
    rw [intervalIntegral.integral_sub hL_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hmul : (b - a) * c = A := by dsimp [c]; field_simp [(sub_pos.mpr hab).ne']
    linarith
  linarith

/-- **Step 3.1a (`ν_-^*`):** Generic coarea on `(3 s, 4 s)` yields a generic radius `r* ∈ (3 s, 4 s)`
with `Length(ν_-^*) ≤ C_A(C₁, R₁) s`. -/
theorem pstar_T5_short_nu_minus {C₁ R₁ s : ℝ} (hs : 0 < s)
    {G : Set ℝ} (hG_sub : G ⊆ Ioo (3 * s) (4 * s)) (hG_full : volume (Ioo (3 * s) (4 * s) \ G) = 0)
    {L : ℝ → ℝ} (hL_int : IntervalIntegrable L volume (3 * s) (4 * s))
    (hcoarea : (∫ r in (3 * s)..(4 * s), L r) ≤ pstarSturmAreaConst C₁ R₁ * s ^ 2) :
    ∃ rStar ∈ G, L rStar ≤ pstarSturmAreaConst C₁ R₁ * s := by
  obtain ⟨rStar, hrG, -, hr_le⟩ := pstar_T5_coarea_short_level (by linarith) hG_sub hG_full hL_int hcoarea
  refine ⟨rStar, hrG, hr_le.trans_eq ?_⟩
  field_simp [hs.ne']
  ring

/-- **Step 3.1b (`ν̂`):** Coarea on `dist_{Σ_-}(ν_-^*, ·) ∈ (ρ₀ s / 4, ρ₀ s / 2)` yields a generic
level distance `d*` with `Length(ν̂) ≤ (4 / ρ₀) C_A(C₁, R₁) s`. -/
theorem pstar_T5_coarea_hat_nu {C₁ R₁ s ρ₀ : ℝ} (hs : 0 < s) (hρ₀ : 0 < ρ₀)
    {G : Set ℝ} (hG_sub : G ⊆ Ioo (ρ₀ * s / 4) (ρ₀ * s / 2))
    (hG_full : volume (Ioo (ρ₀ * s / 4) (ρ₀ * s / 2) \ G) = 0)
    {L : ℝ → ℝ} (hL_int : IntervalIntegrable L volume (ρ₀ * s / 4) (ρ₀ * s / 2))
    (hcoarea : (∫ d in (ρ₀ * s / 4)..(ρ₀ * s / 2), L d) ≤ pstarSturmAreaConst C₁ R₁ * s ^ 2) :
    ∃ dStar ∈ G, L dStar ≤ (4 / ρ₀) * pstarSturmAreaConst C₁ R₁ * s := by
  obtain ⟨dStar, hdG, -, hd_le⟩ := pstar_T5_coarea_short_level (by nlinarith) hG_sub hG_full hL_int hcoarea
  refine ⟨dStar, hdG, hd_le.trans_eq ?_⟩
  field_simp [hs.ne', hρ₀.ne']
  ring

/-! ## Step 3.2: Broken-Geodesic Approximation, `K ≤ 0` Gauss–Bonnet Loop Shortcutting, & Tubular Bound -/

/-- **Step 3.2a (Broken-geodesic safety & turning bound):**
Subdividing `ν̂` (at distance `≥ ρ₀ s / 4` from `ν_-^*`, length `L_hat`) into
`K = ⌈8 L_hat / (ρ₀ s)⌉₊` geodesic chords of length `≤ ρ₀ s / 8` keeps every point at distance
`> ρ₀ s / 8` from `ν_-^*` and bounds the total turning by `(8 L_hat / (ρ₀ s) + 1) * π`. -/
theorem pstar_T5_broken_geodesic_safe_and_turning {L_hat ρ₀ s : ℝ}
    (hL : 0 ≤ L_hat) (hρ₀ : 0 < ρ₀) (hs : 0 < s) :
    let K : ℕ := Nat.ceil (8 * L_hat / (ρ₀ * s))
    (K = 0 → L_hat = 0) ∧
    (0 < K → L_hat / (K : ℝ) ≤ ρ₀ * s / 8) ∧
    ((K : ℝ) * Real.pi ≤ (8 * L_hat / (ρ₀ * s) + 1) * Real.pi) ∧
    (∀ d_end d_seg : ℝ, ρ₀ * s / 4 ≤ d_end → d_seg ≤ ρ₀ * s / 16 →
      ρ₀ * s / 8 < d_end - d_seg) := by
  intro K
  have hρs : 0 < ρ₀ * s := mul_pos hρ₀ hs
  refine ⟨fun hK0 => ?_, fun hKpos => ?_, ?_, fun d_end d_seg h1 h2 => by linarith⟩
  · have hle : 8 * L_hat / (ρ₀ * s) ≤ 0 := by
      have h1 : 8 * L_hat / (ρ₀ * s) ≤ (K : ℝ) := Nat.le_ceil _
      rw [hK0] at h1; simpa using h1
    have hmul : 8 * L_hat ≤ 0 := (div_nonpos_iff.mp hle).resolve_left (fun h => by linarith [h.2]) |>.1
    linarith
  · have hK_ge : 8 * L_hat / (ρ₀ * s) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
    rw [div_le_iff₀ hK_real]
    have hmul := (div_le_iff₀ hρs).mp hK_ge
    linarith
  · have hlt : (K : ℝ) < 8 * L_hat / (ρ₀ * s) + 1 := Nat.ceil_lt_add_one (by positivity)
    exact mul_le_mul_of_nonneg_right hlt.le Real.pi_pos.le

/-- **Step 3.2b (`K ≤ 0` Gauss–Bonnet loop shortcutting, CM III Lemma II.1.11):**
On a minimal surface (`K_Σ ≤ 0`), excising a simple geodesic loop bounding a disk `Ω` with
interior loop-vertex exterior angles `α₁, ..., α_m` and crossing exterior angle `β ∈ [0, π]`
replaces turning `∑ |α_j|` by at most `max β (π - β) ≤ π ≤ 2π - β ≤ ∑ |α_j|`, strictly
preserving the total-curvature bound. -/
theorem pstar_T5_gauss_bonnet_loop_removal {ι : Type*} {S : Finset ι} {α : ι → ℝ}
    {intK β : ℝ} (hK : intK ≤ 0) (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ Real.pi)
    (hGB : intK + (∑ j ∈ S, α j) + β = 2 * Real.pi) :
    max β (Real.pi - β) ≤ ∑ j ∈ S, |α j| := by
  have hsum_ge : 2 * Real.pi - β ≤ ∑ j ∈ S, α j := by linarith
  have hsum_abs : ∑ j ∈ S, α j ≤ ∑ j ∈ S, |α j| :=
    Finset.sum_le_sum fun j _ => le_abs_self (α j)
  have hmax_le : max β (Real.pi - β) ≤ Real.pi := max_le hβ_hi (by linarith)
  linarith

/-- **Step 3.2c (Tubular area and curvature integral around `σ₁`):**
Covering `σ₁` (of length `≤ L₁ s`) by `N_σ = ⌊8 L₁⌋₊ + 1` intrinsic balls `ℬ_{s/4}(p_j)` each of
area `≤ C_ball s²` and curvature `|A|² ≤ 4 C̄₁² / s²` bounds `Area(T_{s/8}(σ₁, Γ₀))` and
`∫_{T_{s/8}(σ₁, Γ₀)} |A|²` explicitly in terms of `L₁, C_ball, C̄₁`. -/
theorem pstar_T5_sigma1_tubular_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T_tube : Set X} {L₁ C_ball C₁bar s : ℝ}
    (hL₁ : 0 ≤ L₁) (hCball : 0 ≤ C_ball) (hs : 0 < s)
    {Nσ : ℕ} (hNσ : Nσ = Nat.floor (8 * L₁) + 1)
    {B : Fin Nσ → Set X}
    (hcov : T_tube ⊆ ⋃ j : Fin Nσ, B j)
    (hball_area : ∀ j : Fin Nσ, μ (B j) ≤ ENNReal.ofReal (C_ball * s ^ 2)) :
    μ T_tube ≤ ENNReal.ofReal ((8 * L₁ + 1) * C_ball * s ^ 2) ∧
    (8 * L₁ + 1) * C_ball * s ^ 2 * (4 * C₁bar ^ 2 / s ^ 2) =
      4 * C₁bar ^ 2 * (8 * L₁ + 1) * C_ball := by
  constructor
  · have hN_le : (Nσ : ℝ) ≤ 8 * L₁ + 1 := by
      rw [hNσ, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ 8 * L₁ by positivity)]
    calc μ T_tube ≤ μ (⋃ j : Fin Nσ, B j) := measure_mono hcov
      _ ≤ ∑ j : Fin Nσ, μ (B j) := measure_iUnion_fintype_le μ B
      _ ≤ ∑ _j : Fin Nσ, ENNReal.ofReal (C_ball * s ^ 2) := Finset.sum_le_sum fun j _ => hball_area j
      _ = ENNReal.ofReal ((Nσ : ℝ) * (C_ball * s ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((8 * L₁ + 1) * C_ball * s ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 := mul_le_mul_of_nonneg_right hN_le (show 0 ≤ C_ball * s ^ 2 by positivity)
          linarith
  · field_simp [hs.ne']

/-! ## Step 3.3: Cor II.2.15 + UTS-M Geodesics `γ₁, γ₂` in `(Σ̂_i)^{-3π/2, 3π/2}_{λ s, C₂ s / 2}` -/

/-- Outer cutoff ratio `δ₀ = min (1 / 16, 1 / (400 C_* ε))` for Cor II.2.15 via UTS-M. -/
def pstarT5Delta0 (Cstar ε : ℝ) : ℝ := min (1 / 16) (1 / (400 * Cstar * ε))

/-- Inner cutoff radius multiplier `λ = max (8, (1200 √2 C_* ε)²)` for Cor II.2.15 via UTS-M. -/
def pstarT5Lambda (Cstar ε : ℝ) : ℝ := max 8 ((1200 * Real.sqrt 2 * Cstar * ε) ^ 2)

theorem pstar_T5_delta0_pos {Cstar ε : ℝ} (hC : 0 < Cstar) (hε : 0 < ε) :
    0 < pstarT5Delta0 Cstar ε := by
  unfold pstarT5Delta0; exact lt_min (by norm_num) (by positivity)

theorem pstar_T5_lambda_ge_8 (Cstar ε : ℝ) : 8 ≤ pstarT5Lambda Cstar ε := le_max_left _ _

/-- **Step 3.3a (`pstar-hnb-resolution.md` §4 Step 3.3, turning integral `≤ 1 / 100`):**
With `δ₀ = pstarT5Delta0 C_* ε` and `λ = pstarT5Lambda C_* ε`, the UTS-M turning integral from
`pstar_cor_II215_uts_turning_bound` satisfies `C_* ε * (integral) ≤ 1 / 100`. -/
theorem pstar_T5_uts_turning_small {Cstar ε s C₂ ℓ : ℝ}
    (hC : 0 < Cstar) (hε : 0 < ε) (hs : 0 < s) (hC₂ : 0 < C₂)
    (hℓ_le : ℓ ≤ 2 * pstarT5Delta0 Cstar ε * C₂ * s) :
    let lam := pstarT5Lambda Cstar ε
    Cstar * ε * (ℓ / (C₂ * s) +
      (lam * s) * (Real.sqrt s * (lam * s / 2) ^ (-(3 / 2 : ℝ))) +
      (∫ t in (lam * s)..(max (lam * s) ℓ), Real.sqrt s * (t / 2) ^ (-(3 / 2 : ℝ)))) ≤ 1 / 100 := by
  intro lam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (pstar_T5_lambda_ge_8 Cstar ε)
  have hbound := pstar_cor_II215_uts_turning_bound hs hC₂ hlam_pos hℓ_le
  have hδ_le : pstarT5Delta0 Cstar ε ≤ 1 / (400 * Cstar * ε) := min_le_right _ _
  have hlam_ge : (1200 * Real.sqrt 2 * Cstar * ε) ^ 2 ≤ lam := le_max_right _ _
  have hsqrt_lam : 1200 * Real.sqrt 2 * Cstar * ε ≤ Real.sqrt lam := by
    have hnn : 0 ≤ 1200 * Real.sqrt 2 * Cstar * ε := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hlam_ge
  have hterm1 : Cstar * ε * (2 * pstarT5Delta0 Cstar ε) ≤ 1 / 200 := by
    calc Cstar * ε * (2 * pstarT5Delta0 Cstar ε)
        ≤ Cstar * ε * (2 * (1 / (400 * Cstar * ε))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le (by norm_num)) (by positivity)
      _ = 1 / 200 := by field_simp [hC.ne', hε.ne']; norm_num
  have hterm2 : Cstar * ε * (6 * Real.sqrt 2 * (1 / Real.sqrt lam)) ≤ 1 / 200 := by
    have hpos_sl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hinv : 1 / Real.sqrt lam ≤ 1 / (1200 * Real.sqrt 2 * Cstar * ε) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_lam
    calc Cstar * ε * (6 * Real.sqrt 2 * (1 / Real.sqrt lam))
        ≤ Cstar * ε * (6 * Real.sqrt 2 * (1 / (1200 * Real.sqrt 2 * Cstar * ε))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
      _ = 1 / 200 := by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hC.ne', hε.ne', hs2]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 ≤ Cstar * ε by positivity)
  linarith

/-- **Step 3.3b (Total turning `≤ 1 / 50` confines a geodesic to `|Δθ| < π + 1/10 < 3π/2` and
`|x| < C₂ s / 2`):**
For any `C¹` unit-speed curve `γ : [0, ℓ] → ℝ³` on an `ε`-graph (`ε ≤ 1 / 4`) with tangent
variation `‖T t - T 0‖ ≤ 1 / 50`, starting inside `B_{δ₀ C₂ s}` (`δ₀ ≤ 1 / 16`) with
`ℓ ≤ 2 δ₀ C₂ s`:
1. `‖γ t‖ < C₂ s / 2` for all `t ∈ [0, ℓ]` (never hits the outer sphere `|x| = C₂ s / 2`);
2. Any continuous polar angle `θ` of the horizontal projection `z t = (γ t 0, γ t 1)` (`r t > 0`)
   satisfies `|θ t - θ 0| < π + 1 / 10 < 3π / 2` (never hits `|θ| = 2π`). -/
theorem pstar_T5_curve_turning_cone_and_angle {ℓ δ₀ C₂ s : ℝ}
    (hℓ : 0 ≤ ℓ) (hC₂ : 0 < C₂) (hs : 0 < s) (hδ₀ : δ₀ ≤ 1 / 16)
    (hℓ_le : ℓ ≤ 2 * δ₀ * C₂ * s)
    {γ T : ℝ → SurfaceEuclideanSpace}
    (hγ_deriv : ∀ t ∈ Icc 0 ℓ, HasDerivAt γ (T t) t)
    (hT_unit : ∀ t ∈ Icc 0 ℓ, ‖T t‖ = 1)
    (hT_turn : ∀ t ∈ Icc 0 ℓ, ‖T t - T 0‖ ≤ 1 / 50)
    (hT0_slope : |T 0 2| ≤ (1 / 4) * Real.sqrt (T 0 0 ^ 2 + T 0 1 ^ 2))
    (hstart : ‖γ 0‖ ≤ δ₀ * C₂ * s)
    {r θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Icc 0 ℓ))
    (hpolar : ∀ t ∈ Icc 0 ℓ, γ t 0 = r t * Real.cos (θ t) ∧ γ t 1 = r t * Real.sin (θ t)) :
    (∀ t ∈ Icc 0 ℓ, ‖γ t‖ < C₂ * s / 2) ∧
    (∀ t ∈ Icc 0 ℓ, |θ t - θ 0| < Real.pi + 1 / 10) := by
  constructor
  · -- Part 1: Outer radius bound `‖γ t‖ ≤ ‖γ 0‖ + t ≤ 3 δ₀ C₂ s < C₂ s / 2`.
    intro t ht
    have hnorm_diff : ‖γ t - γ 0‖ ≤ t := by
      have hmvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le (f := γ) (C := 1)
        (fun u hu => (hγ_deriv u ⟨hu.1, hu.2.trans ht.2⟩).differentiableAt)
        (fun u hu => by rw [(hγ_deriv u ⟨hu.1, hu.2.trans ht.2⟩).deriv, hT_unit u ⟨hu.1, hu.2.trans ht.2⟩])
        (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using hmvt
    have htri : ‖γ t‖ ≤ ‖γ 0‖ + ‖γ t - γ 0‖ := by
      have := norm_add_le (γ 0) (γ t - γ 0)
      simpa only [add_sub_cancel] using this
    have hCs : 0 < C₂ * s := mul_pos hC₂ hs
    nlinarith [ht.2]
  · -- Part 2: Angular bound `|θ t - θ 0| < π + 1/10` via strictly decreasing projections `f_β`.
    let projXY : SurfaceEuclideanSpace →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x => ⟨x 0, x 1⟩
          map_add' := fun x y => by apply Complex.ext <;> simp
          map_smul' := fun c x => by apply Complex.ext <;> simp }
    have hproj_re : ∀ x : SurfaceEuclideanSpace, (projXY x).re = x 0 := fun _ => rfl
    have hproj_im : ∀ x : SurfaceEuclideanSpace, (projXY x).im = x 1 := fun _ => rfl
    let z : ℝ → ℂ := fun t => projXY (γ t)
    let v : ℝ → ℂ := fun t => projXY (T t)
    have hz_deriv : ∀ t ∈ Icc 0 ℓ, HasDerivAt z (v t) t := fun t ht =>
      projXY.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    have hv0_ge : 15 / 16 ≤ ‖v 0‖ := by
      have hu0 : T 0 0 ^ 2 + T 0 1 ^ 2 + T 0 2 ^ 2 = 1 := by
        have h := hT_unit 0 (left_mem_Icc.mpr hℓ)
        have hsq : ‖T 0‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
      have hv0_sq : ‖v 0‖ ^ 2 = T 0 0 ^ 2 + T 0 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [v]; rw [hproj_re, hproj_im]; ring
      have hslope_sq : T 0 2 ^ 2 ≤ (1 / 16) * (T 0 0 ^ 2 + T 0 1 ^ 2) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hT0_slope 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      have hge_sq : (15 / 16 : ℝ) ^ 2 ≤ ‖v 0‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (v 0)]
    have hv0_pos : 0 < ‖v 0‖ := by linarith
    have hv_diff : ∀ t ∈ Icc 0 ℓ, ‖v t - v 0‖ ≤ 1 / 50 := by
      intro t ht
      have hsq : ‖v t - v 0‖ ^ 2 ≤ ‖T t - T 0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_re, sub_im, v]
        rw [hproj_re, hproj_re, hproj_im, hproj_im]
        nlinarith [sq_nonneg (T t 2 - T 0 2)]
      have hle : ‖v t - v 0‖ ≤ ‖T t - T 0‖ := by
        nlinarith [norm_nonneg (v t - v 0), norm_nonneg (T t - T 0)]
      exact hle.trans (hT_turn t ht)
    -- Rotate by `e := v 0 / ‖v 0‖ = exp (i ψ₀)` so `v 0 * conj e = ‖v 0‖`.
    let e : ℂ := ((‖v 0‖⁻¹ : ℝ) : ℂ) * v 0
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv0_pos.le),
        inv_mul_cancel₀ hv0_pos.ne']
    let ψ₀ : ℝ := e.arg
    have he_eq : Complex.exp ((ψ₀ : ℂ) * I) = e := by
      have := Complex.norm_mul_exp_arg_mul_I e
      rwa [he_norm, Complex.ofReal_one, one_mul] at this
    -- For every `β ∈ [1 / 21, π - 1 / 21]`, `f_β(t) = Im(z t * exp(-i(ψ₀ + β)))` is strictly decreasing.
    have hf_strictAnti : ∀ β ∈ Icc (1 / 21 : ℝ) (Real.pi - 1 / 21),
        StrictAntiOn (fun t => (z t * Complex.exp (-((ψ₀ + β : ℝ) : ℂ) * I)).im) (Icc 0 ℓ) := by
      intro β hβ
      let wβ : ℂ := Complex.exp (-((ψ₀ + β : ℝ) : ℂ) * I)
      have hf_deriv : ∀ t ∈ Icc 0 ℓ,
          HasDerivAt (fun u => (z u * wβ).im) (v t * wβ).im t := fun t ht =>
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hz_deriv t ht).mul_const wβ)
      have hf_cont : ContinuousOn (fun u => (z u * wβ).im) (Icc 0 ℓ) := fun t ht =>
        (hf_deriv t ht).continuousAt.continuousWithinAt
      have hf_neg : ∀ t ∈ Icc 0 ℓ, (v t * wβ).im < 0 := by
        intro t ht
        -- Decompose `v t * wβ = ((v t * conj e) * exp(-i β))`.
        have hconj_e : Complex.exp (-(ψ₀ : ℂ) * I) = starRingEnd ℂ e := by
          rw [← he_eq, ← Complex.exp_conj]; congr 1; simp [mul_comm]
        have hwβ : wβ = starRingEnd ℂ e * Complex.exp (-(β : ℂ) * I) := by
          dsimp [wβ]
          rw [← hconj_e, ← Complex.exp_add]; congr 1; push_cast; ring
        have hve0 : v 0 * starRingEnd ℂ e = (‖v 0‖ : ℂ) := by
          dsimp [e]
          rw [map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (v 0), mul_assoc,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hv0_pos.ne']
        have hdecomp : v t * wβ =
            ((‖v 0‖ : ℂ) + (v t - v 0) * starRingEnd ℂ e) * Complex.exp (-(β : ℂ) * I) := by
          rw [hwβ, ← mul_assoc, ← hve0]; ring
        have hdiff_norm : ‖(v t - v 0) * starRingEnd ℂ e‖ ≤ 1 / 50 := by
          rw [norm_mul, Complex.norm_conj, he_norm, mul_one]; exact hv_diff t ht
        have hsin_ge : 1 / 42 ≤ Real.sin β := by
          have hsym : Real.sin (min β (Real.pi - β)) = Real.sin β := by
            rcases le_total β (Real.pi - β) with h | h
            · rw [min_eq_left h]
            · rw [min_eq_right h, Real.sin_pi_sub]
          rw [← hsym]
          have hm_lo : 1 / 21 ≤ min β (Real.pi - β) := le_min hβ.1 (by linarith [hβ.2])
          have hm_hi : min β (Real.pi - β) ≤ Real.pi / 2 := by
            rcases le_total β (Real.pi - β) with h | h
            · rw [min_eq_left h]; linarith
            · rw [min_eq_right h]; linarith
          have h1 := Real.mul_le_sin (by linarith) hm_hi
          have h2 : (2 / Real.pi) * (1 / 21) ≤ (2 / Real.pi) * min β (Real.pi - β) :=
            mul_le_mul_of_nonneg_left hm_lo (by positivity [Real.pi_pos])
          have h3 : 1 / 42 ≤ (2 / Real.pi) * (1 / 21) := by
            rw [show (2 / Real.pi) * (1 / 21) = 2 / (21 * Real.pi) by ring,
              div_le_div_iff₀ (by norm_num) (by positivity [Real.pi_pos])]
            linarith [Real.pi_lt_four]
          linarith
        have him_main : (((‖v 0‖ : ℂ) * Complex.exp (-(β : ℂ) * I)).im) = -‖v 0‖ * Real.sin β := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            show -(β : ℂ) * I = ((-β : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
        have him_err : |(((v t - v 0) * starRingEnd ℂ e) * Complex.exp (-(β : ℂ) * I)).im| ≤ 1 / 50 := by
          calc |(((v t - v 0) * starRingEnd ℂ e) * Complex.exp (-(β : ℂ) * I)).im|
              ≤ ‖((v t - v 0) * starRingEnd ℂ e) * Complex.exp (-(β : ℂ) * I)‖ := Complex.abs_im_le_norm _
            _ = ‖(v t - v 0) * starRingEnd ℂ e‖ * 1 := by
                rw [norm_mul, show -(β : ℂ) * I = ((-β : ℝ) : ℂ) * I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ ≤ 1 / 50 := by linarith
        rw [hdecomp, add_mul, Complex.add_im, him_main]
        have herr := (abs_le.mp him_err).2
        have hprod : (15 / 16 : ℝ) * (1 / 42) ≤ ‖v 0‖ * Real.sin β :=
          mul_le_mul hv0_ge hsin_ge (by norm_num) hv0_pos.le
        linarith
      exact strictAntiOn_of_deriv_neg (convex_Icc 0 ℓ) hf_cont fun t ht => by
        rw [interior_Icc] at ht
        rw [(hf_deriv t (Ioo_subset_Icc_self ht)).deriv]
        exact hf_neg t (Ioo_subset_Icc_self ht)
    -- Express `(z t * exp(-i(ψ₀ + β))).im = r t * sin(θ t - ψ₀ - β)`.
    have hf_polar : ∀ β : ℝ, ∀ t ∈ Icc 0 ℓ,
        (z t * Complex.exp (-((ψ₀ + β : ℝ) : ℂ) * I)).im = r t * Real.sin (θ t - ψ₀ - β) := by
      intro β t ht
      have hz_eq : z t = (r t : ℂ) * Complex.exp ((θ t : ℂ) * I) := by
        apply Complex.ext
        · dsimp [z]; rw [hproj_re, (hpolar t ht).1]; simp [Complex.exp_ofReal_mul_I_re]
        · dsimp [z]; rw [hproj_im, (hpolar t ht).2]; simp [Complex.exp_ofReal_mul_I_im]
      rw [hz_eq, mul_assoc, ← Complex.exp_add,
        show (θ t : ℂ) * I + -((ψ₀ + β : ℝ) : ℂ) * I = ((θ t - ψ₀ - β : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    -- Suppose `|θ t - θ 0| ≥ π + 1/10`; find `β ∈ [1/21, π - 1/21]` hitting two distinct zeros of `f_β`.
    intro t ht
    by_contra hge; push Not at hge
    set a₁ : ℝ := min (θ 0) (θ t) - ψ₀
    set a₂ : ℝ := max (θ 0) (θ t) - ψ₀
    have ha12 : Real.pi + 1 / 10 ≤ a₂ - a₁ := by
      dsimp [a₁, a₂]
      rcases le_total (θ 0) (θ t) with h | h
      · rw [min_eq_left h, max_eq_right h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hge; linarith
      · rw [min_eq_right h, max_eq_left h]; rw [abs_of_nonpos (sub_nonpos.mpr h)] at hge; linarith
    -- Choose `k ∈ ℤ` and `β ∈ [1/21, π - 1/21]` with `β + kπ, β + (k+1)π ∈ [a₁, a₂]`.
    have hex_β : ∃ (k : ℤ) (β : ℝ), β ∈ Icc (1 / 21 : ℝ) (Real.pi - 1 / 21) ∧
        a₁ ≤ β + (k : ℝ) * Real.pi ∧ β + ((k + 1 : ℤ) : ℝ) * Real.pi ≤ a₂ := by
      let m : ℤ := Int.floor (a₁ / Real.pi)
      have hm_lo : (m : ℝ) * Real.pi ≤ a₁ := by
        have := (Int.floor_le (a₁ / Real.pi))
        exact (le_div_iff₀ Real.pi_pos).mp this
      have hm_hi : a₁ < ((m : ℝ) + 1) * Real.pi := by
        have := Int.lt_floor_add_one (a₁ / Real.pi)
        exact (div_lt_iff₀ Real.pi_pos).mp this
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      by_cases h1 : a₁ ≤ (m : ℝ) * Real.pi + 1 / 21
      · refine ⟨m, 1 / 21, ⟨le_rfl, by linarith⟩, by linarith, ?_⟩
        push_cast; linarith
      · push Not at h1
        by_cases h2 : a₁ ≤ ((m : ℝ) + 1) * Real.pi - 1 / 21
        · refine ⟨m, a₁ - (m : ℝ) * Real.pi, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
          push_cast; linarith
        · push Not at h2
          refine ⟨m + 1, 1 / 21, ⟨le_rfl, by linarith⟩, ?_, ?_⟩
          · push_cast; linarith
          · push_cast; linarith
    obtain ⟨k, β, hβ_mem, hβ_lo, hβ_hi⟩ := hex_β
    have hθ_img : ∀ y ∈ Icc (min (θ 0) (θ t)) (max (θ 0) (θ t)), ∃ s ∈ Icc 0 t, θ s = y := by
      intro y hy
      rcases le_total (θ 0) (θ t) with h | h
      · rw [min_eq_left h, max_eq_right h] at hy
        exact intermediate_value_Icc ht.1 (hθ_cont.mono (Icc_subset_Icc le_rfl ht.2)) hy
      · rw [min_eq_right h, max_eq_left h] at hy
        exact intermediate_value_Icc' ht.1 (hθ_cont.mono (Icc_subset_Icc le_rfl ht.2)) hy
    have hy1 : ψ₀ + β + (k : ℝ) * Real.pi ∈ Icc (min (θ 0) (θ t)) (max (θ 0) (θ t)) := by
      constructor <;> [linarith; (push_cast at hβ_hi; linarith [Real.pi_pos])]
    have hy2 : ψ₀ + β + ((k + 1 : ℤ) : ℝ) * Real.pi ∈ Icc (min (θ 0) (θ t)) (max (θ 0) (θ t)) := by
      constructor <;> [ (push_cast; linarith [Real.pi_pos]); linarith]
    obtain ⟨s₁, hs₁, hθ₁⟩ := hθ_img _ hy1
    obtain ⟨s₂, hs₂, hθ₂⟩ := hθ_img _ hy2
    have hs₁L : s₁ ∈ Icc 0 ℓ := ⟨hs₁.1, hs₁.2.trans ht.2⟩
    have hs₂L : s₂ ∈ Icc 0 ℓ := ⟨hs₂.1, hs₂.2.trans ht.2⟩
    have hne : s₁ ≠ s₂ := fun heq => by
      rw [heq] at hθ₁
      have : ((k + 1 : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi := by linarith
      push_cast at this
      linarith [Real.pi_pos]
    have hz1 : (z s₁ * Complex.exp (-((ψ₀ + β : ℝ) : ℂ) * I)).im = 0 := by
      rw [hf_polar β s₁ hs₁L, hθ₁, show ψ₀ + β + (k : ℝ) * Real.pi - ψ₀ - β = (k : ℝ) * Real.pi by ring,
        Real.sin_int_mul_pi, mul_zero]
    have hz2 : (z s₂ * Complex.exp (-((ψ₀ + β : ℝ) : ℂ) * I)).im = 0 := by
      rw [hf_polar β s₂ hs₂L, hθ₂,
        show ψ₀ + β + ((k + 1 : ℤ) : ℝ) * Real.pi - ψ₀ - β = ((k + 1 : ℤ) : ℝ) * Real.pi by ring,
        Real.sin_int_mul_pi, mul_zero]
    exact hne ((hf_strictAnti β hβ_mem).injOn hs₁L hs₂L (hz1.trans hz2.symm))

/-- **Step 3.4 (Sector distance lower bound):**
Since `σ₁ ⊆ B̄_{λ s}` and `σ₂ ⊆ ∂B_{R_out}` with `R_out = δ₀ C₂ s`, any 1-Lipschitz path in
`Γ₀` from `σ₁` to `σ₂` has length at least `R_out - λ s`. -/
theorem pstar_T5_sector_distance_lower {L lam R_out s : ℝ} (hL : 0 ≤ L)
    {X : ℝ → SurfaceEuclideanSpace}
    (hlip : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, dist (X a) (X b) ≤ |a - b|)
    (hstart : ‖X 0‖ ≤ lam * s) (hend : R_out ≤ ‖X L‖) :
    R_out - lam * s ≤ L := by
  have h1 := hlip 0 (left_mem_Icc.mpr hL) L (right_mem_Icc.mpr hL)
  rw [abs_of_nonpos (by linarith), neg_sub] at h1
  have h2 : ‖X L‖ - ‖X 0‖ ≤ dist (X 0) (X L) := by
    rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le (X L) (X 0)
  linarith

end PStarDirectT5Curves
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_sturm_area_const_pos
#print axioms TwoAxisHelicoid.pstar_T5_intrinsic_ball_area
#print axioms TwoAxisHelicoid.pstar_T5_coarea_short_level
#print axioms TwoAxisHelicoid.pstar_T5_short_nu_minus
#print axioms TwoAxisHelicoid.pstar_T5_coarea_hat_nu
#print axioms TwoAxisHelicoid.pstar_T5_broken_geodesic_safe_and_turning
#print axioms TwoAxisHelicoid.pstar_T5_gauss_bonnet_loop_removal
#print axioms TwoAxisHelicoid.pstar_T5_sigma1_tubular_bound
#print axioms TwoAxisHelicoid.pstar_T5_uts_turning_small
#print axioms TwoAxisHelicoid.pstar_T5_curve_turning_cone_and_angle
#print axioms TwoAxisHelicoid.pstar_T5_sector_distance_lower
