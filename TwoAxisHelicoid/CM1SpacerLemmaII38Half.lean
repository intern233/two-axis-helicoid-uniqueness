import TwoAxisHelicoid.CM1SpacerLemmaII38Anchor
import TwoAxisHelicoid.CM1SpacerLemmaII38Step

/-!
# Node H7 (Part 2B-1): Upward Half-Turn Spiral Pass (`cm1_spacer_single_pass_half`)

Uses `CM1SpacerLemmaII38Step` (`cm1II38_step_next_anchor`, `cm1II38_half_step_paste`) and
`CM1SpacerLemmaII38Tools` (`cm1II38_step_sharpen_at`) to prove:
- `cm1_spacer_single_pass_half`: half-turn (`+π`) upward spiral induction over
  `K_steps = 2 * N_tot` steps recovering all sheets from `[α_mid, α_mid + 3π]` out to
  `N_tot π + 11 / 32` on `((205 / 100) * s, (29 / 10) * s)` with sharpened slope
  `≤ τ_known + 4 * √(10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Factored active induction step (`cm1II38_half_step_active`) -/

/-- Completes the inductive invariants (gap, cumulative bound, Heinz slope sharpening, height,
local injectivity, agreements, and next-anchor transfer) on top of `cm1II38_half_step_paste`. -/
private theorem cm1II38_half_step_active
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot m : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot) (hmK : m + 1 ≤ cm1II38KSteps N_tot)
    {r₂ R_cur s α_mid δ₃ τ_known Mh_base Mh_wall : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hR_lt : R_cur < (29 / 10 : ℝ) * s)
    (haBound : ctx.a_slab < s)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hα_hi : α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hC3δ_small : cm1II38C3 N_tot * δ₃ ≤ 39 / 10 ^ 32)
    (hτ_le : τ_known ≤ 1 / 10 ^ 6)
    (hτ_sharp_le : τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃) ≤ spacerDeltaW)
    (hMh_le : Mh_base + cm1II38C3 N_tot * δ₃ * s ≤ Mh_wall)
    (hRf : 3 * s + Mh_wall + cm1II38C3 N_tot * δ₃ * s + s / 4 < ctx.Rf)
    {φstrip : ℝ × ℝ → ℂ}
    (strip : param_disk_minp_strip ctx.F φstrip ((39 / 40 : ℝ) * s) (2 * s)
      (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s) (φstrip ((39 / 40 : ℝ) * s, θη)))
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hgr_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w)
    (hsm_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4), ContDiffAt ℝ ∞ u_g w)
    (hmin_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0)
    (hsl_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      ∀ d : ℂ, |fderiv ℝ u_g w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖)
    (hht_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4), |u_g w| ≤ Mh_wall)
    (hloc_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hstrip_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      Real.log ((39 / 40 : ℝ) * s) ≤ w.re → w.re ≤ Real.log (2 * s) → w.im ≤ (N_tot : ℝ) * Real.pi →
      (Ψ_g w : ℂ) = φstrip (Real.exp w.re, w.im))
    {Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_M : ℂ → ℝ}
    (hsm_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), ContDiffAt ℝ ∞ u_M w)
    (hmin_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_M) w = 0)
    (hsl_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ_known * Real.exp w.re * ‖d‖)
    (hht_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ Mh_base)
    (hgap_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧ u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * s)
    (hdone : α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi < (N_tot : ℝ) * Real.pi + 11 / 32)
    {Φ_m : ℂ → barrierRegularLocus ctx.Q} {u_m : ℂ → ℝ}
    (hcont_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ContinuousOn Φ_m (cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
        cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))))
    (hprops_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
          cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)),
        regularLocusCartesian ctx.Q (Φ_m w) = logarithmicGraph u_m w ∧
        ContDiffAt ℝ ∞ u_m w ∧
        coordinateMeanCurvature (logarithmicGraph u_m) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_m w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
        |u_m w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Φ_m w))
    (hsl_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m),
        ∀ d : ℂ, |fderiv ℝ u_m w d| ≤
          (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)) * Real.exp w.re * ‖d‖)
    (hagree_mM : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      ∀ w ∈ cm1LogBand r₂ (r_out m) α_mid (α_mid + 3 * Real.pi), Φ_m w = Ψ_M w ∧ u_m w = u_M w)
    (hagree_mg : let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand r₂ R_cur α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)),
        Φ_m w = Ψ_g w ∧ u_m w = u_g w)
    (hgap_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m),
        w + logarithmicGraphStep ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) →
        0 < u_m (w + logarithmicGraphStep) - u_m w ∧
        u_m (w + logarithmicGraphStep) - u_m w ≤
          (cm1II38Ceil N_tot) ^ (m * (cm1II38PStep + 1)) * (δ₃ * s))
    (hcum_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m),
        0 ≤ u_m w - u_M (cm1II38WBase α_mid w) ∧
        u_m w - u_M (cm1II38WBase α_mid w) ≤
          (cm1II38JOf α_mid w : ℝ) * (cm1II38Ceil N_tot) ^ (m * (cm1II38PStep + 1)) * (δ₃ * s))
    (hgap0_m : let K := cm1II38KSteps N_tot
      let s_cur := s * (1 - ((m + 1 : ℕ) : ℝ) / (40 * (K : ℝ)))
      let θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
      ∀ u ∈ spacerRecoveryWedge s_cur θ_start ∩
          closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64),
        0 < u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ∧
        u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ≤
          (cm1II38Ceil N_tot) ^ (m * (cm1II38PStep + 1)) * (δ₃ * s))
    (hpres0_m : let K := cm1II38KSteps N_tot
      let s_cur := s * (1 - ((m + 1 : ℕ) : ℝ) / (40 * (K : ℝ)))
      let θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
      ∃ y : M, ctx.Y y ∈ trappedRegion
        (spacerRecoveryWedge s_cur θ_start ∩
          closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64))
        (fun z => u_m (cm1SectorLog θ_start z - logarithmicGraphStep))
        (fun z => regularLocusCartesian ctx.Q (Φ_m (cm1SectorLog θ_start z)) 2)) :
    let K := cm1II38KSteps N_tot
    let C_ceil := cm1II38Ceil N_tot
    let τ_sharp := τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)
    let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
    let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
    let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
    let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
    ∃ (Φ_new : ℂ → barrierRegularLocus ctx.Q) (u_new : ℂ → ℝ),
      let B_out := cm1LogBand (r_in (m + 1)) (r_out (m + 1)) α_mid (θ_hi (m + 1))
      let B_in := cm1LogBand r₂ (r_out (m + 1)) α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))
      ContinuousOn Φ_new (B_out ∪ B_in) ∧
      (∀ w ∈ B_out ∪ B_in,
        regularLocusCartesian ctx.Q (Φ_new w) = logarithmicGraph u_new w ∧
        ContDiffAt ℝ ∞ u_new w ∧
        coordinateMeanCurvature (logarithmicGraph u_new) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_new w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
        |u_new w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Φ_new w)) ∧
      (∀ w ∈ B_out, ∀ d : ℂ, |fderiv ℝ u_new w d| ≤ τ_sharp * Real.exp w.re * ‖d‖) ∧
      (∀ w ∈ cm1LogBand r₂ (r_out (m + 1)) α_mid (α_mid + 3 * Real.pi), Φ_new w = Ψ_M w ∧ u_new w = u_M w) ∧
      (∀ w ∈ cm1LogBand r₂ R_cur α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4)),
        Φ_new w = Ψ_g w ∧ u_new w = u_g w) ∧
      (∀ w ∈ B_out, w + logarithmicGraphStep ∈ B_out →
        0 < u_new (w + logarithmicGraphStep) - u_new w ∧
        u_new (w + logarithmicGraphStep) - u_new w ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
      (∀ w ∈ B_out,
        0 ≤ u_new w - u_M (cm1II38WBase α_mid w) ∧
        u_new w - u_M (cm1II38WBase α_mid w) ≤
          (cm1II38JOf α_mid w : ℝ) * C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
      (α_mid + ((m + 1 + 3 : ℕ) : ℝ) * Real.pi < (N_tot : ℝ) * Real.pi + 11 / 32 →
        let s_next := s_of (m + 2)
        let θ_next := α_mid + ((m + 1 + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
        (∀ u ∈ spacerRecoveryWedge s_next θ_next ∩
            closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64),
          0 < u_new (cm1SectorLog θ_next u) - u_new (cm1SectorLog θ_next u - logarithmicGraphStep) ∧
          u_new (cm1SectorLog θ_next u) - u_new (cm1SectorLog θ_next u - logarithmicGraphStep) ≤
            C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
        ∃ y : M, ctx.Y y ∈ trappedRegion
          (spacerRecoveryWedge s_next θ_next ∩
            closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64))
          (fun z => u_new (cm1SectorLog θ_next z - logarithmicGraphStep))
          (fun z => regularLocusCartesian ctx.Q (Φ_new (cm1SectorLog θ_next z)) 2)) := by
  intro K C_ceil τ_sharp s_of r_in r_out θ_hi
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  have hC_ge1 : 1 ≤ C_ceil := cm1II38Ceil_ge_one N_tot
  have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
  have hC3δs0 : 0 ≤ cm1II38C3 N_tot * δ₃ * s := mul_nonneg (mul_nonneg (cm1II38C3_pos hN_tot).le hδ0) hs.le
  set C_step := C_ceil ^ (K * (cm1II38PStep + 1))
  have hm_le : m ≤ K := Nat.le_of_succ_le hmK
  have hs_of_bounds : ∀ k ≤ K, (39 / 40 : ℝ) * s ≤ s_of k ∧ s_of k ≤ s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdiv_le : (k : ℝ) / (40 * (K : ℝ)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hkR]
    have hdiv_0 : 0 ≤ (k : ℝ) / (40 * (K : ℝ)) := by positivity
    dsimp only [s_of]; exact ⟨by nlinarith only [hs, hdiv_le], by nlinarith only [hs, hdiv_0]⟩
  have hr_in_bounds : ∀ k ≤ K, 2 * s ≤ r_in k ∧ r_in k ≤ (205 / 100 : ℝ) * s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiv_pos : 0 < s / (20 * (K : ℝ)) := by positivity
    have hK_eq : (K : ℝ) * (s / (20 * (K : ℝ))) = s / 20 := by field_simp [hKpos.ne']
    dsimp only [r_in]
    exact ⟨by nlinarith only [hdiv_pos, hk0], by nlinarith only [hdiv_pos, hkR, hK_eq]⟩
  have hr_out_ge : ∀ k ≤ K, (29 / 10 : ℝ) * s ≤ r_out k := fun k hk => by
    have hdiv_le : s / (20 * (K : ℝ)) ≤ s / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR]
    dsimp only [r_out]; linarith only [(hs_of_bounds k hk).1, hdiv_le, hs]
  have hwtot_le_C3 : (K : ℝ) * C_step * (δ₃ * s) ≤ cm1II38C3 N_tot * δ₃ * s := by
    have hsH_pos : 0 < s / (4 * (K : ℝ)) := by positivity
    have hval : (K : ℝ) * C_step * (δ₃ * s) = cm1II38C3 N_tot * δ₃ * (s / (4 * (K : ℝ))) := by
      simpa [K, C_step] using (div_eq_iff hsH_pos.ne').mp (cm1II38_wtot_div_sH hN_tot (δ₃ := δ₃) hs.ne')
    rw [hval]
    have hsH_le_s : s / (4 * (K : ℝ)) ≤ s := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hs, hKR]
    have hC3δ : 0 ≤ cm1II38C3 N_tot * δ₃ := mul_nonneg (cm1II38C3_pos hN_tot).le hδ0
    nlinarith only [hsH_le_s, hC3δ]
  have hs_cur_b := hs_of_bounds (m + 1) hmK
  set s_cur := s_of (m + 1)
  have hs_cur_pos : 0 < s_cur := by linarith only [hs, hs_cur_b.1]
  have hs_cur_lt : s_cur < s := by
    dsimp only [s_cur, s_of]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have : 0 < ((m + 1 : ℕ) : ℝ) / (40 * (K : ℝ)) := by positivity
    nlinarith only [hs, this]
  have hs_step_diff : s_of m - s_cur = s / (40 * (K : ℝ)) := by dsimp only [s_cur, s_of]; push_cast; ring
  have hrin_lt : r_in m < r_in (m + 1) := by
    have hpos : 0 < s / (20 * (K : ℝ)) := by positivity
    dsimp only [r_in]; push_cast; linarith only [hpos]
  have hrin_diff : r_in (m + 1) - r_in m = s / (20 * (K : ℝ)) := by dsimp only [r_in]; push_cast; ring
  have hrout_lt : r_out (m + 1) < r_out m := by
    have hpos : 0 < s / (40 * (K : ℝ)) := by positivity
    dsimp only [r_out]; change 3 * s_cur - s / (20 * (K : ℝ)) < 3 * s_of m - s / (20 * (K : ℝ))
    linarith only [hs_step_diff, hpos]
  have hrout_pos : 0 < r_out (m + 1) := by linarith only [hr_out_ge (m + 1) hmK, hs]
  have hrin_pos : 0 < r_in m := by linarith only [(hr_in_bounds m hm_le).1, hs]
  have hpow_mono : C_ceil ^ (m * (cm1II38PStep + 1)) ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) :=
    pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ (Nat.le_succ m))
  set θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
  set θ_target := θ_hi (m + 1)
  have hθ_start_ge : α_mid + 3 * Real.pi - 1 / 2 ≤ θ_start := by
    dsimp only [θ_start]; have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; nlinarith only [hm0, Real.pi_pos]
  have hθ_m_eq : θ_hi m = α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi := min_eq_left hdone.le
  have hθ_target_ge : θ_start + 1 / 2 ≤ θ_target := by
    dsimp only [θ_target, θ_hi, θ_start]
    exact le_min (by push_cast; linarith only [Real.pi_pos]) (by linarith only [hdone])
  have hθ_target_le_pi : θ_target ≤ θ_start + Real.pi + 1 / 2 := by
    dsimp only [θ_target, θ_hi, θ_start]; exact (min_le_left _ _).trans (by push_cast; linarith)
  set p : ℕ := ⌊(θ_target + 1 / 32 - θ_start) * 16⌋₊
  have hspan_pos : 0 < (θ_target + 1 / 32 - θ_start) * 16 := by linarith only [hθ_target_ge]
  have hp_le_real : (p : ℝ) ≤ (θ_target + 1 / 32 - θ_start) * 16 := Nat.floor_le hspan_pos.le
  have hp_gt_real : (θ_target + 1 / 32 - θ_start) * 16 < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_le_step : p ≤ cm1II38PStep := by
    have h1 : (p : ℝ) < 64 := by linarith only [hp_le_real, hθ_target_le_pi, Real.pi_lt_d2]
    have h2 : p < 64 := by exact_mod_cast h1
    unfold cm1II38PStep; omega
  set w_start := C_ceil ^ (m * (cm1II38PStep + 1)) * (δ₃ * s)
  have hpow_next_le : C_ceil ^ (p + 1) * w_start ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by
    dsimp only [w_start]; rw [← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 ?_) hδs0
    have : (m + 1) * (cm1II38PStep + 1) = (cm1II38PStep + 1) + m * (cm1II38PStep + 1) := by ring
    omega
  have hch_hi_gt : θ_target + 1 / 32 < θ_start + (p : ℝ) * (1 / 16) + 1 / 16 := by linarith only [hp_gt_real]
  have h3scur_lt_routm : 3 * s_cur < r_out m := by
    have hpos : 0 < s / (40 * (K : ℝ)) := by positivity
    have hr_diff : r_out m - 3 * s_cur = s / (40 * (K : ℝ)) := by
      dsimp only [r_out]
      have : s / (20 * (K : ℝ)) = 2 * (s / (40 * (K : ℝ))) := by ring
      linarith only [hs_step_diff, this]
    linarith only [hr_diff, hpos]
  -- Call `cm1II38_half_step_paste`!
  obtain ⟨Φ_ch, Φ_log, Φ_new, u_log, u_new, hprops_ch, hagree_log_i, hlog_props,
    hcont_new, hnew_core, hnew_U1, hnew_U2, hnew_ch⟩ :=
    cm1II38_half_step_paste ctx hN_tot oddN hmK hr₂ h4r₂ h2sR hR_lt haBound hα_lo hδ0 hδ_le hRf
      strip hθη eta hcont_g hgr_g hsm_g hmin_g hloc_g hstrip_g hdone
      hcont_m hprops_m hagree_mg hgap0_m hpres0_m
  set B_ch := cm1LogBand (2 * s_cur) (3 * s_cur)
    (θ_start - 1 / 16) (θ_start + (p : ℝ) * (1 / 16) + 1 / 16)
  set U₁ := cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
    cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))
  set U₂ := cm1LogBand r₂ R_cur α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))
  have hU₁_open : IsOpen U₁ := (cm1LogBand_isOpen _ _ _ _).union (cm1LogBand_isOpen _ _ _ _)
  have hU₂_open : IsOpen U₂ := cm1LogBand_isOpen _ _ _ _
  have hU₂_sub_g : U₂ ⊆ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (min_le_right _ _)⟩
  set B_out_new := cm1LogBand (r_in (m + 1)) (r_out (m + 1)) α_mid (θ_hi (m + 1))
  set B_in_new := cm1LogBand r₂ (r_out (m + 1)) α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))
  have hBout_cover : ∀ w ∈ B_out_new, w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∨ w ∈ B_ch := by
    intro w hw
    by_cases hlt : w.im < θ_hi m
    · exact Or.inl ⟨lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw.1,
        hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2.1, hlt⟩
    · push Not at hlt
      exact Or.inr ⟨lt_of_le_of_lt (Real.log_le_log (by positivity)
          (by linarith only [(hr_in_bounds (m + 1) hmK).1, hs_cur_b.2])) hw.1,
        hw.2.1.trans (Real.log_lt_log hrout_pos (by
          have hpos : 0 < s / (20 * (K : ℝ)) := by positivity
          dsimp only [r_out]; change 3 * s_cur - s / (20 * (K : ℝ)) < 3 * s_cur; linarith only [hpos])),
        by rw [hθ_m_eq] at hlt; dsimp only [θ_start]; linarith only [hlt],
        lt_trans hw.2.2.2 (by linarith only [hch_hi_gt])⟩
  have hBin_cover : ∀ w ∈ B_in_new, w ∈ U₁ ∪ U₂ ∨ w ∈ B_out_new := by
    intro w hw
    by_cases hr : w.re < Real.log R_cur
    · exact Or.inl (Or.inr ⟨hw.1, hr, hw.2.2⟩)
    · push Not at hr
      exact Or.inr ⟨lt_of_lt_of_le (Real.log_lt_log (by linarith only [(hr_in_bounds (m + 1) hmK).1, hs])
          (by linarith only [(hr_in_bounds (m + 1) hmK).2, h2sR, hs])) hr,
        hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (min_le_left _ _)⟩
  have hcov_all : B_out_new ∪ B_in_new ⊆ (U₁ ∪ U₂) ∪ B_ch := by
    rintro w (hw | hw)
    · rcases hBout_cover w hw with h1 | h2
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inr h2
    · rcases hBin_cover w hw with h1 | h2
      · exact Or.inl h1
      · rcases hBout_cover w h2 with h3 | h4
        · exact Or.inl (Or.inl (Or.inl h3))
        · exact Or.inr h4
  have hgap_new : ∀ w ∈ B_out_new, w + logarithmicGraphStep ∈ B_out_new →
      0 < u_new (w + logarithmicGraphStep) - u_new w ∧
      u_new (w + logarithmicGraphStep) - u_new w ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by
    intro w hw hw'
    have him_add : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    rcases hBout_cover (w + logarithmicGraphStep) hw' with h1 | h2
    · have hw_m : w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) :=
        ⟨lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw.1,
          hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2.1,
          by linarith only [him_add, h1.2.2.2, Real.pi_pos]⟩
      rw [(hnew_U1 _ (Or.inl h1)).2, (hnew_U1 _ (Or.inl hw_m)).2]
      have hg := hgap_m w hw_m h1; exact ⟨hg.1, hg.2.trans (mul_le_mul_of_nonneg_right hpow_mono hδs0)⟩
    · have hw_m : w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) := by
        refine ⟨lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw.1,
          hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2.1, ?_⟩
        rw [hθ_m_eq]; have h1 : θ_hi (m + 1) ≤ α_mid + ((m + 4 : ℕ) : ℝ) * Real.pi := min_le_left _ _
        push_cast at h1 ⊢; linarith only [him_add, hw'.2.2.2, h1, Real.pi_pos]
      rw [(hnew_ch _ h2).2, (hnew_U1 _ (Or.inl hw_m)).2]
      have hgl := (hlog_props (w + logarithmicGraphStep) h2).2.2.2.2; dsimp only at hgl; rw [add_sub_cancel_right] at hgl
      exact ⟨by linarith only [hgl.1], hgl.2.trans hpow_next_le⟩
  have hcum_on_ch : ∀ w ∈ B_ch, r_in m < Real.exp w.re →
      0 ≤ u_log w - u_M (cm1II38WBase α_mid w) ∧
      u_log w - u_M (cm1II38WBase α_mid w) ≤
        (cm1II38JOf α_mid w : ℝ) * C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by
    intro w hw hre_gt
    have hwim_big : α_mid + 2 * Real.pi + 1 / 4 < w.im := by
      linarith only [hw.2.2.1, hθ_start_ge, Real.pi_gt_three]
    obtain ⟨hj_eq, hwb_eq⟩ := cm1II38JOf_sub hwim_big
    have hw'_m : w - logarithmicGraphStep ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) := by
      have hre_s : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
      have him_s : (w - logarithmicGraphStep).im = w.im - 2 * Real.pi := by simp [logarithmicGraphStep]
      refine ⟨by rw [hre_s, ← Real.log_exp w.re]; exact Real.log_lt_log hrin_pos hre_gt,
        by rw [hre_s]; exact hw.2.1.trans (Real.log_lt_log (by positivity) h3scur_lt_routm),
        by rw [him_s]; linarith only [hwim_big],
        by rw [him_s, hθ_m_eq]
           have h1 : θ_start + (p : ℝ) * (1 / 16) + 1 / 16 ≤ θ_target + 3 / 32 := by linarith only [hp_le_real]
           have h2 : θ_target ≤ α_mid + ((m + 4 : ℕ) : ℝ) * Real.pi := min_le_left _ _
           push_cast at h2 ⊢; linarith only [hw.2.2.2, h1, h2, Real.pi_gt_three]⟩
    have hgl := (hlog_props w hw).2.2.2.2; have hcm := hcum_m (w - logarithmicGraphStep) hw'_m
    rw [hwb_eq]
    refine ⟨by linarith only [hgl.1, hcm.1], ?_⟩
    have hstep1 := hgl.2.trans hpow_next_le
    have hstep2 := hcm.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)) hδs0)
    rw [hj_eq, Nat.cast_add, Nat.cast_one]
    have hring : ((cm1II38JOf α_mid (w - logarithmicGraphStep) : ℝ) + 1) *
        C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) =
        C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) +
        (cm1II38JOf α_mid (w - logarithmicGraphStep) : ℝ) *
        C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by ring
    linarith only [hstep1, hstep2, hring]
  have hcum_new : ∀ w ∈ B_out_new,
      0 ≤ u_new w - u_M (cm1II38WBase α_mid w) ∧
      u_new w - u_M (cm1II38WBase α_mid w) ≤
        (cm1II38JOf α_mid w : ℝ) * C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by
    intro w hw
    rcases hBout_cover w hw with h1 | h2
    · rw [(hnew_U1 _ (Or.inl h1)).2]
      have hc := hcum_m w h1
      exact ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)) hδs0)⟩
    · rw [(hnew_ch _ h2).2]
      exact hcum_on_ch w h2 (by
        rw [← Real.exp_log hrin_pos]
        exact Real.exp_lt_exp.mpr (lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw.1))
  have hsl_new : ∀ w₀ ∈ B_out_new, ∀ d : ℂ, |fderiv ℝ u_new w₀ d| ≤ τ_sharp * Real.exp w₀.re * ‖d‖ := by
    intro w₀ hw₀ d
    by_cases hlt : w₀.im < θ_hi m
    · have hw₀_m : w₀ ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) :=
        ⟨lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw₀.1,
          hw₀.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw₀.2.2.1, hlt⟩
      have hgerm : u_new =ᶠ[𝓝 w₀] u_m :=
        Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hw₀_m) fun w hw => (hnew_U1 w (Or.inl hw)).2
      rw [hgerm.fderiv_eq]; exact hsl_m w₀ hw₀_m d
    · push Not at hlt
      have hw₀_ch : w₀ ∈ B_ch :=
        ⟨lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith only [(hr_in_bounds (m + 1) hmK).1, hs_cur_b.2])) hw₀.1,
          hw₀.2.1.trans (Real.log_lt_log hrout_pos (by
            have hpos : 0 < s / (20 * (K : ℝ)) := by positivity
            dsimp only [r_out]; change 3 * s_cur - s / (20 * (K : ℝ)) < 3 * s_cur; linarith only [hpos])),
          by rw [hθ_m_eq] at hlt; dsimp only [θ_start]; linarith only [hlt],
          lt_trans hw₀.2.2.2 (by linarith only [hch_hi_gt])⟩
      have hgerm : u_new =ᶠ[𝓝 w₀] u_log :=
        Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hw₀_ch) fun w hw => (hnew_ch w hw).2
      rw [hgerm.fderiv_eq]
      exact cm1II38_step_sharpen_at hN_tot hr₂ h4r₂ hs_cur_pos hs_cur_lt (hr_in_bounds m hm_le).1
        hrin_diff hrout_pos rfl hα_lo hδ0 hC3δ_small hτ_le
        hsm_M hmin_M hsl_M hgap_M
        (fun w hw => (hlog_props w hw).1) (fun w hw => (hlog_props w hw).2.1) (fun w hw => (hlog_props w hw).2.2.1)
        (fun w hw hre => by
          have hc := hcum_on_ch w hw hre
          have hpow_C : C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) ≤ C_step :=
            pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ hmK)
          exact ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_C (Nat.cast_nonneg _)) hδs0)⟩)
        hw₀.1 hw₀.2.1
        (by
          rw [hθ_m_eq] at hlt; push_cast at hlt
          nlinarith only [hlt, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)), Real.pi_gt_three])
        (lt_of_lt_of_le hw₀.2.2.2 (min_le_right _ _))
        (by rw [hθ_m_eq] at hlt; dsimp only [θ_start]; linarith only [hlt])
        (by linarith only [hw₀.2.2.2, hch_hi_gt]) d
  refine ⟨Φ_new, u_new, hcont_new.mono hcov_all, ?_, hsl_new, ?_, ?_, hgap_new, hcum_new, ?_⟩
  · intro w hw; have hcov := hcov_all hw
    refine ⟨(hnew_core w hcov).1, (hnew_core w hcov).2.1, (hnew_core w hcov).2.2, ?_, ?_, ?_⟩
    · intro d
      rcases hw with hw_out | hw_in
      · exact (hsl_new w hw_out d).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hτ_sharp_le (Real.exp_pos _).le) (norm_nonneg d))
      · rcases hBin_cover w hw_in with (hw1 | hw2) | hw_out
        · have hgerm : u_new =ᶠ[𝓝 w] u_m :=
            Filter.eventually_of_mem (hU₁_open.mem_nhds hw1) fun z hz => (hnew_U1 z hz).2
          rw [hgerm.fderiv_eq]; exact (hprops_m w hw1).2.2.2.1 d
        · have hgerm : u_new =ᶠ[𝓝 w] u_g :=
            Filter.eventually_of_mem (hU₂_open.mem_nhds hw2) fun z hz => (hnew_U2 z hz).2
          rw [hgerm.fderiv_eq]; exact hsl_g w (hU₂_sub_g hw2) d
        · exact (hsl_new w hw_out d).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_sharp_le (Real.exp_pos _).le) (norm_nonneg d))
    · have hht_out : ∀ z ∈ B_out_new, |u_new z| ≤ Mh_wall := fun z hz => by
        have hc := hcum_new z hz
        have hwb_M : cm1II38WBase α_mid z ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi) := by
          have hre : (cm1II38WBase α_mid z).re = z.re := by simp [cm1II38WBase]
          have him := cm1II38WBase_im hz.2.2.1
          have hpos_div : 0 < s / (20 * (K : ℝ)) := by positivity
          exact ⟨by rw [hre]; exact lt_trans (Real.log_lt_log hr₂
              (by linarith only [h4r₂, (hr_in_bounds (m + 1) hmK).1, hs])) hz.1,
            by rw [hre]; exact hz.2.1.trans (Real.log_lt_log hrout_pos
              (by dsimp only [r_out]; change 3 * s_cur - s / (20 * (K : ℝ)) < 3 * s
                  linarith only [hs_cur_b.2, hpos_div])),
            him.1, by linarith only [him.2, Real.pi_gt_three]⟩
        have hj_K : (cm1II38JOf α_mid z : ℝ) ≤ (K : ℝ) := by
          have := cm1II38JOf_le_N hα_lo (lt_of_lt_of_le hz.2.2.2 (min_le_right _ _))
          have : cm1II38JOf α_mid z ≤ K := by dsimp only [K, cm1II38KSteps]; omega
          exact_mod_cast this
        have hpow_C : C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) ≤ C_step :=
          pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ hmK)
        have hdiff_le : u_new z - u_M (cm1II38WBase α_mid z) ≤ cm1II38C3 N_tot * δ₃ * s :=
          hc.2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hj_K hpow_C
            (pow_nonneg (by linarith only [hC_ge1]) _) hKpos.le) hδs0).trans hwtot_le_C3)
        have hM_ht := abs_le.mp (hht_M _ hwb_M)
        rw [abs_le]; constructor <;> linarith only [hc.1, hdiff_le, hM_ht.1, hM_ht.2, hMh_le, hC3δs0]
      rcases hw with hw_out | hw_in
      · exact hht_out w hw_out
      · rcases hBin_cover w hw_in with (hw1 | hw2) | hw_out
        · rw [(hnew_U1 w hw1).2]; exact (hprops_m w hw1).2.2.2.2.1
        · rw [(hnew_U2 w hw2).2]; exact hht_g w (hU₂_sub_g hw2)
        · exact hht_out w hw_out
    · rcases hcov with (hw1 | hw2) | hwc
      · rw [(hnew_U1 w hw1).1]; exact (hprops_m w hw1).2.2.2.2.2
      · rw [(hnew_U2 w hw2).1]; exact hloc_g w (hU₂_sub_g hw2)
      · rw [(hnew_ch w hwc).1]; exact cm1_spacer_locallyInjective_of_tilt ctx (hlog_props w hwc).2.2.2.1
  · intro w hw
    have hw_Binm : w ∈ cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)) :=
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2.1,
        lt_min (lt_of_lt_of_le hw.2.2.2 (by
          rw [hθ_m_eq]; push_cast
          nlinarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)), Real.pi_pos]))
          (lt_of_lt_of_le hw.2.2.2 (by linarith only [hα_hi]))⟩
    rw [(hnew_U1 w (Or.inr hw_Binm)).1, (hnew_U1 w (Or.inr hw_Binm)).2]
    exact hagree_mM w ⟨hw.1, hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2⟩
  · intro w hw; exact hnew_U2 w hw
  · intro hlt_next
    have hm2_le : m + 2 ≤ K := by
      by_contra hgt; push Not at hgt
      have hm_eq : m + 1 = K := le_antisymm hmK (by omega)
      have hK_big : (N_tot : ℝ) * Real.pi + 11 / 32 ≤ α_mid + ((m + 1 + 3 : ℕ) : ℝ) * Real.pi := by
        rw [hm_eq]; dsimp only [K, cm1II38KSteps]; push_cast; linarith only [hα_lo, Real.pi_gt_three]
      linarith only [hlt_next, hK_big]
    have hs_next_b := hs_of_bounds (m + 2) hm2_le
    have hs_next_ratio : (195 / 200 : ℝ) * s_cur ≤ s_of (m + 2) ∧ s_of (m + 2) ≤ s_cur := by
      have hdiff : s_cur - s_of (m + 2) = s / (40 * (K : ℝ)) := by
        dsimp only [s_cur, s_of]; push_cast; ring
      have hle_s80 : s / (40 * (K : ℝ)) ≤ s / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR]
      have hpos_div : 0 < s / (40 * (K : ℝ)) := by positivity
      exact ⟨by linarith only [hdiff, hle_s80, hs_cur_b.1, hs], by linarith only [hdiff, hpos_div]⟩
    exact cm1II38_step_next_anchor (r_out_m := r_out m) (θ_hi_m := θ_hi m)
      (u_lo := fun w => u_m (w - logarithmicGraphStep))
      ctx hN_tot hr₂ h4r₂ h2sR (by linarith only [hR_lt, hr_out_ge m hm_le, hs])
      hs_cur_b.1 hs_cur_b.2 hs_next_b.1 hs_next_ratio.2 hs_next_ratio.1
      hθ_start_ge (by dsimp only [θ_start]; push_cast; ring)
      (by rw [show θ_target = α_mid + ((m + 1 + 3 : ℕ) : ℝ) * Real.pi from min_eq_left hlt_next.le]; ring)
      (by rw [show θ_target = α_mid + ((m + 1 + 3 : ℕ) : ℝ) * Real.pi from min_eq_left hlt_next.le]; exact hlt_next)
      (by rw [hθ_m_eq]; push_cast; linarith) rfl
      (mul_nonneg (pow_nonneg (by linarith only [hC_ge1]) _) hδs0) hpow_next_le
      rfl rfl rfl hprops_ch
      (hcont_new.mono (fun w hw => Or.inl (Or.inr hw)))
      (fun w hw => (hnew_core w (Or.inl (Or.inr hw))).1)
      (fun i w hw hdist => by rw [(hnew_ch w hw).1, hagree_log_i i w hw hdist])
      (fun w hw => by rw [add_sub_cancel_right, (hnew_U1 w (Or.inr hw)).2])

/-! ## 2. Half-turn (`+π`) upward spiral recovery (`cm1_spacer_single_pass_half`) -/

/-- **Upward half-turn spiral pass**: starting from the reset base sheet `(Ψ_M, u_M)` on
`cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * π)` and inner multigraph `(Ψ_g, u_g)` on
`cm1LogBand r₂ R_cur α_mid (N_tot π + 1 / 4)`, recovers and sharpens all sheets upward from
`α_mid` to `N_tot π + 11 / 32` on `((205 / 100) * s, (29 / 10) * s)` with sharpened slope
`≤ τ_known + 4 * √(10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)` and step gap
`≤ C_ceil ^ (K_steps * 65) * (δ₃ * s)`. -/
theorem cm1_spacer_single_pass_half
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot)
    {r₂ R_cur s α_mid δ₃ τ_known Mh_base Mh_wall : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hR_lt : R_cur < (29 / 10 : ℝ) * s)
    (haBound : ctx.a_slab < s)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hα_hi : α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (_hτ0 : 0 ≤ τ_known) (hτ_le : τ_known ≤ 1 / 10 ^ 6)
    (_hMh0 : 0 ≤ Mh_base) (hMh_le : Mh_base + cm1II38C3 N_tot * δ₃ * s ≤ Mh_wall)
    (hRf : 3 * s + Mh_wall + cm1II38C3 N_tot * δ₃ * s + s / 4 < ctx.Rf)
    {φstrip : ℝ × ℝ → ℂ}
    (strip : param_disk_minp_strip ctx.F φstrip ((39 / 40 : ℝ) * s) (2 * s)
      (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s) (φstrip ((39 / 40 : ℝ) * s, θη)))
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hgr_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w)
    (hsm_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4), ContDiffAt ℝ ∞ u_g w)
    (hmin_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0)
    (hsl_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      ∀ d : ℂ, |fderiv ℝ u_g w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖)
    (hht_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4), |u_g w| ≤ Mh_wall)
    (hloc_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hstrip_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      Real.log ((39 / 40 : ℝ) * s) ≤ w.re → w.re ≤ Real.log (2 * s) → w.im ≤ (N_tot : ℝ) * Real.pi →
      (Ψ_g w : ℂ) = φstrip (Real.exp w.re, w.im))
    {Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_M : ℂ → ℝ}
    (hcont_M : ContinuousOn Ψ_M (cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi)))
    (hgr_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      regularLocusCartesian ctx.Q (Ψ_M w) = logarithmicGraph u_M w)
    (hsm_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), ContDiffAt ℝ ∞ u_M w)
    (hmin_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_M) w = 0)
    (hsl_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ_known * Real.exp w.re * ‖d‖)
    (hht_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ Mh_base)
    (hagree_Mg : ∀ w ∈ cm1LogBand r₂ R_cur α_mid (α_mid + 3 * Real.pi), Ψ_M w = Ψ_g w)
    (hloc_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_M w))
    (hgap_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧ u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * s)
    (hpres_M : ∀ (r θ : ℝ), (3 / 2 : ℝ) * s ≤ r → r ≤ (5 / 2 : ℝ) * s →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
      ∃ y : M, ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
        u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
        ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)))) :
    let τ_sharp := τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)
    let C_step := (cm1II38Ceil N_tot) ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1))
    ∃ (Ψ_out : ℂ → barrierRegularLocus ctx.Q) (u_out : ℂ → ℝ),
      ContinuousOn Ψ_out (cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
        α_mid ((N_tot : ℝ) * Real.pi + 11 / 32)) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          α_mid ((N_tot : ℝ) * Real.pi + 11 / 32),
        regularLocusCartesian ctx.Q (Ψ_out w) = logarithmicGraph u_out w ∧
        ContDiffAt ℝ ∞ u_out w ∧
        coordinateMeanCurvature (logarithmicGraph u_out) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_out w d| ≤ τ_sharp * Real.exp w.re * ‖d‖) ∧
        |u_out w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y))
          (Ψ_out w)) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid (α_mid + 3 * Real.pi),
        Ψ_out w = Ψ_M w ∧ u_out w = u_M w) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          α_mid ((N_tot : ℝ) * Real.pi + 11 / 32),
        w + logarithmicGraphStep ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          α_mid ((N_tot : ℝ) * Real.pi + 11 / 32) →
        0 < u_out (w + logarithmicGraphStep) - u_out w ∧
        u_out (w + logarithmicGraphStep) - u_out w ≤ C_step * (δ₃ * s)) := by
  intro τ_sharp C_step
  set K := cm1II38KSteps N_tot
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  set C_ceil := cm1II38Ceil N_tot
  have hC_ge1 : 1 ≤ C_ceil := cm1II38Ceil_ge_one N_tot
  have hC3δ_small : cm1II38C3 N_tot * δ₃ ≤ 39 / 10 ^ 32 := by
    have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    have h1 : δ₃ ≤ (39 / 10 ^ 32 : ℝ) / (cm1II38C3 N_tot * universalStableCurvatureConstant) :=
      hδ_le.trans (min_le_right _ _)
    have hC3pos := cm1II38C3_pos hN_tot
    have hm := mul_le_mul_of_nonneg_left h1 hC3pos.le
    have hsimp : cm1II38C3 N_tot * ((39 / 10 ^ 32 : ℝ) /
        (cm1II38C3 N_tot * universalStableCurvatureConstant)) =
        (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
      field_simp [hC3pos.ne', (by linarith only [hCS] : universalStableCurvatureConstant ≠ 0)]
    have hdiv : (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤ 39 / 10 ^ 32 :=
      div_le_self (by norm_num) hCS
    linarith only [hm, hsimp, hdiv]
  have hτ_sharp_le : τ_sharp ≤ spacerDeltaW := by
    have hbud := spacer_aposteriori_within_known_budget (s := 1) one_pos hτ_le
      (by simpa using hC3δ_small : cm1II38C3 N_tot * δ₃ ≤ (39 / 10 ^ 32 : ℝ) * 1)
    have hsq_eq : 10 * (7 * 3072) * cm1II38C3 N_tot * δ₃ = 10 * (7 * 3072) * (cm1II38C3 N_tot * δ₃) / 1 := by ring
    dsimp only [τ_sharp]; rw [hsq_eq]; exact hbud
  have hτ_le_sharp : τ_known ≤ τ_sharp := by
    dsimp only [τ_sharp]; linarith only [Real.sqrt_nonneg (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)]
  have hτ_le_dw : τ_known ≤ spacerDeltaW := hτ_le_sharp.trans hτ_sharp_le
  let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
  let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
  let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
  let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
  have hs_of_bounds : ∀ k ≤ K, (39 / 40 : ℝ) * s ≤ s_of k ∧ s_of k ≤ s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdiv_le : (k : ℝ) / (40 * (K : ℝ)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hkR]
    have hdiv_0 : 0 ≤ (k : ℝ) / (40 * (K : ℝ)) := by positivity
    dsimp only [s_of]; exact ⟨by nlinarith only [hs, hdiv_le], by nlinarith only [hs, hdiv_0]⟩
  have hr_in_bounds : ∀ k ≤ K, 2 * s ≤ r_in k ∧ r_in k ≤ (205 / 100 : ℝ) * s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiv_pos : 0 < s / (20 * (K : ℝ)) := by positivity
    have hK_eq : (K : ℝ) * (s / (20 * (K : ℝ))) = s / 20 := by field_simp [hKpos.ne']
    dsimp only [r_in]
    exact ⟨by nlinarith only [hdiv_pos, hk0], by nlinarith only [hdiv_pos, hkR, hK_eq]⟩
  have hr_out_ge : ∀ k ≤ K, (29 / 10 : ℝ) * s ≤ r_out k := fun k hk => by
    have hdiv_le : s / (20 * (K : ℝ)) ≤ s / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR]
    dsimp only [r_out]; linarith only [(hs_of_bounds k hk).1, hdiv_le, hs]
  have hC3δs0 : 0 ≤ cm1II38C3 N_tot * δ₃ * s := mul_nonneg (mul_nonneg (cm1II38C3_pos hN_tot).le hδ0) hs.le
  have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
  -- Main half-turn induction over `k ≤ K`
  have hind : ∀ k : ℕ, (hk : k ≤ K) →
      ∃ (Φ_k : ℂ → barrierRegularLocus ctx.Q) (u_k : ℂ → ℝ),
        let B_out := cm1LogBand (r_in k) (r_out k) α_mid (θ_hi k)
        let B_in := cm1LogBand r₂ (r_out k) α_mid (min (θ_hi k) ((N_tot : ℝ) * Real.pi + 1 / 4))
        ContinuousOn Φ_k (B_out ∪ B_in) ∧
        (∀ w ∈ B_out ∪ B_in,
          regularLocusCartesian ctx.Q (Φ_k w) = logarithmicGraph u_k w ∧
          ContDiffAt ℝ ∞ u_k w ∧
          coordinateMeanCurvature (logarithmicGraph u_k) w = 0 ∧
          (∀ d : ℂ, |fderiv ℝ u_k w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
          |u_k w| ≤ Mh_wall ∧
          LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Φ_k w)) ∧
        (∀ w ∈ B_out, ∀ d : ℂ, |fderiv ℝ u_k w d| ≤ τ_sharp * Real.exp w.re * ‖d‖) ∧
        (∀ w ∈ cm1LogBand r₂ (r_out k) α_mid (α_mid + 3 * Real.pi), Φ_k w = Ψ_M w ∧ u_k w = u_M w) ∧
        (∀ w ∈ cm1LogBand r₂ R_cur α_mid (min (θ_hi k) ((N_tot : ℝ) * Real.pi + 1 / 4)),
          Φ_k w = Ψ_g w ∧ u_k w = u_g w) ∧
        (∀ w ∈ B_out, w + logarithmicGraphStep ∈ B_out →
          0 < u_k (w + logarithmicGraphStep) - u_k w ∧
          u_k (w + logarithmicGraphStep) - u_k w ≤ C_ceil ^ (k * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
        (∀ w ∈ B_out,
          0 ≤ u_k w - u_M (cm1II38WBase α_mid w) ∧
          u_k w - u_M (cm1II38WBase α_mid w) ≤
            (cm1II38JOf α_mid w : ℝ) * C_ceil ^ (k * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
        (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi < (N_tot : ℝ) * Real.pi + 11 / 32 →
          let s_next := s_of (k + 1)
          let θ_next := α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
          (∀ u ∈ spacerRecoveryWedge s_next θ_next ∩
              closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64),
            0 < u_k (cm1SectorLog θ_next u) - u_k (cm1SectorLog θ_next u - logarithmicGraphStep) ∧
            u_k (cm1SectorLog θ_next u) - u_k (cm1SectorLog θ_next u - logarithmicGraphStep) ≤
              C_ceil ^ (k * (cm1II38PStep + 1)) * (δ₃ * s)) ∧
          ∃ y : M, ctx.Y y ∈ trappedRegion
            (spacerRecoveryWedge s_next θ_next ∩
              closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64))
            (fun z => u_k (cm1SectorLog θ_next z - logarithmicGraphStep))
            (fun z => regularLocusCartesian ctx.Q (Φ_k (cm1SectorLog θ_next z)) 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hs0_eq : s_of 0 = s := by simp [s_of]
      have hr0_lt : r_out 0 < 3 * s := by
        have hpos : 0 < s / (20 * (K : ℝ)) := by positivity
        dsimp only [r_out]; rw [hs0_eq]; linarith only [hpos]
      have hr0_ge := hr_out_ge 0 (Nat.zero_le K)
      have hθ0_eq : θ_hi 0 = α_mid + 3 * Real.pi := by
        dsimp only [θ_hi]; simp only [zero_add, Nat.cast_ofNat]; exact min_eq_left (by linarith only [hα_hi])
      have hθ0_in : min (θ_hi 0) ((N_tot : ℝ) * Real.pi + 1 / 4) = α_mid + 3 * Real.pi := by
        rw [hθ0_eq]; exact min_eq_left (by linarith only [hα_hi])
      have hsub_M : cm1LogBand (r_in 0) (r_out 0) α_mid (θ_hi 0) ∪
          cm1LogBand r₂ (r_out 0) α_mid (min (θ_hi 0) ((N_tot : ℝ) * Real.pi + 1 / 4)) ⊆
          cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi) := by
        rintro w (hw | hw)
        · rw [hθ0_eq, show r_in 0 = 2 * s by simp [r_in]] at hw
          exact ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hs])) hw.1,
            hw.2.1.trans (Real.log_lt_log (by linarith only [hr0_ge, hs]) hr0_lt), hw.2.2⟩
        · rw [hθ0_in] at hw
          exact ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by linarith only [hr0_ge, hs]) hr0_lt), hw.2.2⟩
      refine ⟨Ψ_M, u_M, hcont_M.mono hsub_M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; have hwM := hsub_M hw
        refine ⟨hgr_M w hwM, hsm_M w hwM, hmin_M w hwM, fun d => ?_, ?_, hloc_M w hwM⟩
        · exact (hsl_M w hwM d).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_le_dw (Real.exp_pos _).le) (norm_nonneg d))
        · linarith only [hht_M w hwM, hMh_le, hC3δs0]
      · intro w hw d
        exact (hsl_M w (hsub_M (Or.inl hw)) d).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hτ_le_sharp (Real.exp_pos _).le) (norm_nonneg d))
      · intro _ _; exact ⟨rfl, rfl⟩
      · intro w hw; rw [hθ0_in] at hw
        have hΨeq := hagree_Mg w hw
        have hwg : w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4) :=
          ⟨hw.1, hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (by linarith only [hα_hi])⟩
        have hwM : w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi) :=
          ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by linarith only [hs, h2sR])
            (by linarith only [hR_lt, hs])), hw.2.2⟩
        exact ⟨hΨeq, by
          have hg1 := hgr_g w hwg; have hm1 := hgr_M w hwM; rw [← hΨeq] at hg1
          simpa [logarithmicGraph] using congrFun (hm1.symm.trans hg1) 2⟩
      · intro w hw hw'; rw [hθ0_eq] at hw hw'
        have him2 : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
        have hwM : w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) :=
          ⟨(hsub_M (Or.inl (by rwa [hθ0_eq]))).1, (hsub_M (Or.inl (by rwa [hθ0_eq]))).2.1, hw.2.2.1,
            by linarith only [him2, hw'.2.2.2]⟩
        simpa only [zero_mul, pow_zero, one_mul] using hgap_M w hwM
      · intro w hw; rw [hθ0_eq] at hw
        have hlt2 : max 0 ((w.im - (α_mid + 1 / 4)) / (2 * Real.pi)) < 2 :=
          max_lt (by norm_num) (by rw [div_lt_iff₀ (by positivity)]; linarith only [hw.2.2.2, Real.pi_pos])
        have hj_lt2 : cm1II38JOf α_mid w < 2 := by
          have hfl : (cm1II38JOf α_mid w : ℝ) < 2 := (Nat.floor_le (le_max_left _ _)).trans_lt hlt2
          exact_mod_cast hfl
        have hj_cases : cm1II38JOf α_mid w = 0 ∨ cm1II38JOf α_mid w = 1 := by omega
        rcases hj_cases with hj0 | hj1
        · have hwbase_eq : cm1II38WBase α_mid w = w := by
            dsimp only [cm1II38WBase]; rw [hj0]; apply Complex.ext <;> simp
          rw [hwbase_eq, hj0]; simp
        · have hwb_step : cm1II38WBase α_mid w + logarithmicGraphStep = w := by
            dsimp only [cm1II38WBase, logarithmicGraphStep]; rw [hj1]; apply Complex.ext <;> simp
          have hwb_M : cm1II38WBase α_mid w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) := by
            have hre : (cm1II38WBase α_mid w).re = w.re := by simp [cm1II38WBase]
            have hwM := hsub_M (Or.inl (by rwa [hθ0_eq]))
            refine ⟨by rw [hre]; exact hwM.1, by rw [hre]; exact hwM.2.1,
              (cm1II38WBase_im hw.2.2.1).1, ?_⟩
            have him : (cm1II38WBase α_mid w).im = w.im - 2 * Real.pi := by
              dsimp only [cm1II38WBase]; rw [hj1]; simp
            linarith only [him, hw.2.2.2]
          have hg := hgap_M _ hwb_M; rw [hwb_step] at hg
          refine ⟨hg.1.le, ?_⟩; rw [hj1]; simpa using hg.2
      · intro _
        set s1 := s_of 1; set θ1 := α_mid + 3 * Real.pi - 1 / 2
        have hθ1_cast : α_mid + ((0 + 3 : ℕ) : ℝ) * Real.pi - 1 / 2 = θ1 := by dsimp only [θ1]; norm_num
        have hs1_b := hs_of_bounds 1 hK1
        have hs1_pos : 0 < s1 := by linarith only [hs, hs1_b.1]
        have hu_log_M : ∀ u ∈ spacerRecoveryWedge s1 θ1 ∩
            closedBall (spacerRecoveryCenter s1 θ1) (s1 / 64),
            cm1SectorLog θ1 u ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi) ∧
            cm1SectorLog θ1 u - logarithmicGraphStep ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) := by
          intro u hu
          have hsec := cm1_wedge_thickening_subset_polarSector hs1_pos
            (cm1_spacer_R_bounds hs1_pos hK1).1 (cm1_spacer_R_bounds hs1_pos hK1).2
            (self_subset_thickening (spacerRS_pos (cm1_spacer_R_bounds hs1_pos hK1).1) _ hu.1)
          have hre_eq : (cm1SectorLog θ1 u).re = Real.log ‖u‖ := by
            unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
          have him_eq : (cm1SectorLog θ1 u).im = θ1 + Complex.arg (u * Complex.exp (-((θ1 : ℂ) * I))) := by
            unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
          have hnorm_pos : 0 < ‖u‖ := lt_trans (by positivity) hsec.1
          have hnorm_lt : ‖u‖ < 3 * s := by
            have hdist : ‖u - spacerRecoveryCenter s1 θ1‖ ≤ s1 / 64 := by
              have := mem_closedBall.mp hu.2; rwa [dist_eq_norm] at this
            have hkn : ‖spacerRecoveryCenter s1 θ1‖ = 2 * s1 := by
              unfold spacerRecoveryCenter
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (by linarith only [hs1_pos])]
            have htri := norm_add_le (u - spacerRecoveryCenter s1 θ1) (spacerRecoveryCenter s1 θ1)
            simp only [sub_add_cancel] at htri; linarith only [htri, hdist, hkn, hs1_b.2, hs]
          have harg := abs_lt.mp hsec.2.2.2
          have hr1 : Real.log r₂ < (cm1SectorLog θ1 u).re := by
            rw [hre_eq]; exact Real.log_lt_log hr₂ (by linarith only [h4r₂, hs1_b.1, hsec.1, hs])
          have hr2 : (cm1SectorLog θ1 u).re < Real.log (3 * s) := by
            rw [hre_eq]; exact Real.log_lt_log hnorm_pos hnorm_lt
          have him_lo : α_mid < (cm1SectorLog θ1 u).im - 2 * Real.pi := by
            rw [him_eq]; dsimp only [θ1]; linarith only [harg.1, Real.pi_gt_three]
          have him_hi : (cm1SectorLog θ1 u).im < α_mid + 3 * Real.pi := by
            rw [him_eq]; dsimp only [θ1]; linarith only [harg.2]
          refine ⟨⟨hr1, hr2, by linarith only [him_lo, Real.pi_pos], him_hi⟩, ?_⟩
          have hre_s : (cm1SectorLog θ1 u - logarithmicGraphStep).re = (cm1SectorLog θ1 u).re := by
            simp [logarithmicGraphStep]
          have him_s : (cm1SectorLog θ1 u - logarithmicGraphStep).im = (cm1SectorLog θ1 u).im - 2 * Real.pi := by
            simp [logarithmicGraphStep]
          exact ⟨by rw [hre_s]; exact hr1, by rw [hre_s]; exact hr2,
            by rw [him_s]; exact him_lo, by rw [him_s]; linarith only [him_hi]⟩
        dsimp only
        rw [hθ1_cast]
        refine ⟨fun u hu => ?_, ?_⟩
        · simpa only [sub_add_cancel, zero_mul, pow_zero, one_mul] using hgap_M _ (hu_log_M u hu).2
        · obtain ⟨y, hy_dist, hy_lo, hy_hi⟩ := hpres_M (2 * s1) θ1
            (by linarith only [hs, hs1_b.1]) (by linarith only [hs, hs1_b.2])
            (by dsimp only [θ1]; linarith only [Real.pi_gt_three]) (by dsimp only [θ1]; linarith)
          have hcenter_eq : param_disk_minp_polar (2 * s1, θ1) = spacerRecoveryCenter s1 θ1 := rfl
          rw [hcenter_eq] at hy_dist
          have hy_ball : spatialGraphProjection 0 1 (ctx.Y y) ∈ closedBall (spacerRecoveryCenter s1 θ1) (s1 / 64) := by
            rw [mem_closedBall, dist_eq_norm]; linarith only [hy_dist]
          have hy_wedge : spatialGraphProjection 0 1 (ctx.Y y) ∈ spacerRecoveryWedge s1 θ1 :=
            cm1_spacerRecoveryWedge_anchor_ball_subset hs1_pos (by simp : |θ1 - θ1| ≤ 1 / 32) hy_ball
          refine ⟨y, ⟨hy_wedge, hy_ball⟩, hy_lo, ?_⟩
          dsimp only; rw [hgr_M _ (hu_log_M _ ⟨hy_wedge, hy_ball⟩).1]; exact hy_hi
    | succ m ih =>
      intro hmK
      have hm_le : m ≤ K := Nat.le_of_succ_le hmK
      obtain ⟨Φ_m, u_m, hcont_m, hprops_m, hsl_m, hagree_mM, hagree_mg, hgap_m, hcum_m, hpres_m⟩ := ih hm_le
      by_cases hdone : (N_tot : ℝ) * Real.pi + 11 / 32 ≤ α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi
      · have hdone_p : (N_tot : ℝ) * Real.pi + 11 / 32 ≤ α_mid + ((m : ℝ) + 3) * Real.pi := by
          push_cast at hdone; exact hdone
        have hrin_lt : r_in m < r_in (m + 1) := by
          have hpos : 0 < s / (20 * (K : ℝ)) := by positivity
          dsimp only [r_in]; push_cast; linarith only [hpos]
        have hrout_lt : r_out (m + 1) < r_out m := by
          have hdiff : s_of m - s_of (m + 1) = s / (40 * (K : ℝ)) := by dsimp only [s_of]; push_cast; ring
          have hpos : 0 < s / (40 * (K : ℝ)) := by positivity
          dsimp only [r_out]; linarith only [hdiff, hpos]
        have hrout_pos : 0 < r_out (m + 1) := by linarith only [hr_out_ge (m + 1) hmK, hs]
        have hrin_pos : 0 < r_in m := by linarith only [(hr_in_bounds m hm_le).1, hs]
        have hpow_mono : C_ceil ^ (m * (cm1II38PStep + 1)) ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) :=
          pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ (Nat.le_succ m))
        have hθ_eq : θ_hi (m + 1) = θ_hi m := by
          dsimp only [θ_hi]
          rw [min_eq_right hdone, min_eq_right (by push_cast; linarith only [hdone_p, Real.pi_pos])]
        have hBout_sub : cm1LogBand (r_in (m + 1)) (r_out (m + 1)) α_mid (θ_hi (m + 1)) ⊆
            cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) := fun w hw => by
          rw [hθ_eq] at hw
          exact ⟨lt_trans (Real.log_lt_log hrin_pos hrin_lt) hw.1,
            hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2⟩
        have hBin_sub : cm1LogBand r₂ (r_out (m + 1)) α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4)) ⊆
            cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)) := fun w hw => by
          rw [hθ_eq] at hw; exact ⟨hw.1, hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2⟩
        refine ⟨Φ_m, u_m, hcont_m.mono (union_subset_union hBout_sub hBin_sub),
          fun w hw => hprops_m w (union_subset_union hBout_sub hBin_sub hw),
          fun w hw => hsl_m w (hBout_sub hw),
          fun w hw => hagree_mM w ⟨hw.1, hw.2.1.trans (Real.log_lt_log hrout_pos hrout_lt), hw.2.2⟩,
          fun w hw => hagree_mg w (by rwa [hθ_eq] at hw),
          fun w hw hw' => by
            have hg := hgap_m w (hBout_sub hw) (hBout_sub hw')
            exact ⟨hg.1, hg.2.trans (mul_le_mul_of_nonneg_right hpow_mono hδs0)⟩,
          fun w hw => by
            have hc := hcum_m w (hBout_sub hw)
            exact ⟨hc.1, hc.2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)) hδs0)⟩,
          fun hlt => by push_cast at hlt; linarith only [hdone_p, hlt, Real.pi_pos]⟩
      · push Not at hdone
        obtain ⟨hgap0_m, hpres0_m⟩ := hpres_m hdone
        exact cm1II38_half_step_active ctx hN_tot oddN hmK hr₂ h4r₂ h2sR hR_lt haBound hα_lo hα_hi
          hδ0 hδ_le hC3δ_small hτ_le hτ_sharp_le hMh_le hRf strip hθη eta
          hcont_g hgr_g hsm_g hmin_g hsl_g hht_g hloc_g hstrip_g
          hsm_M hmin_M hsl_M hht_M hgap_M hdone
          hcont_m hprops_m hsl_m hagree_mM hagree_mg hgap_m hcum_m hgap0_m hpres0_m
  -- Evaluate `hind K le_rfl`
  obtain ⟨Φ_K, u_K, hcont_K, hprops_K, hsl_K, hagree_KM, _, hgap_K, _, _⟩ := hind K le_rfl
  have hrinK_eq : r_in K = (205 / 100 : ℝ) * s := by dsimp only [r_in]; field_simp [hKpos.ne']; ring
  have hθK_eq : θ_hi K = (N_tot : ℝ) * Real.pi + 11 / 32 := by
    dsimp only [θ_hi]; apply min_eq_right; dsimp only [K, cm1II38KSteps]; push_cast; linarith only [hα_lo, Real.pi_gt_three]
  have hsub_out : cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
      α_mid ((N_tot : ℝ) * Real.pi + 11 / 32) ⊆ cm1LogBand (r_in K) (r_out K) α_mid (θ_hi K) := fun w hw => by
    rw [hrinK_eq, hθK_eq]
    exact ⟨hw.1, hw.2.1.trans_le (Real.log_le_log (by positivity) (hr_out_ge K le_rfl)), hw.2.2⟩
  refine ⟨Φ_K, u_K, hcont_K.mono (hsub_out.trans subset_union_left),
    fun w hw => by
      have hp := hprops_K w (Or.inl (hsub_out hw))
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hsl_K w (hsub_out hw), hp.2.2.2.2.1, hp.2.2.2.2.2⟩,
    fun w hw => hagree_KM w ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hs])) hw.1,
      hw.2.1.trans_le (Real.log_le_log (by positivity) (hr_out_ge K le_rfl)), hw.2.2⟩,
    fun w hw hw' => hgap_K w (hsub_out hw) (hsub_out hw')⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_single_pass_half
