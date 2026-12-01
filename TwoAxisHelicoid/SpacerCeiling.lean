import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.OrderedGraphNormalSolutionThin
import TwoAxisHelicoid.StableUniversalCurvatureScale

/-!
# Nodes H11 & H13: Master constants (`cfix` §1), recovery `ceiling`, and a-posteriori slope sharpening

This module formalizes:
1. The absolute master constants of `spacer-route-constants.md` §1.3 and `spacer-route-constants-fix.md`
   §1 (`spacerKappa`, `spacerRho`, `spacerS1`, `spacerDeltaW`, `spacerRS`, `spacerR1`, `spacerRhoH`,
   `spacerSex`, `spacerT`, `spacerM`, `spacerW0Star`) and verifies every Lean constraint `(L1)`–`(L7)`
   of `f6_sheet_stays_between_walls` and `f6_sheet_recovery`.
2. **Node H11 (`spacer_recovery_ceiling`, `spacer_recovery_ceiling_scale_invariant`)**: discharges
   the `ceiling` hypothesis of `f6_sheet_recovery` (`TubeSheetRecovery.lean:122–129`) directly from
   `sector_harnack_segment` and `minimal_graph_separation_harnack`, with a scale-invariant ceiling
   factor `spacerCeilingFactor λ_K` depending only on the dimensionless piece diameter `λ_K`,
   `universalStableCurvatureConstant`, and `minimalGraphSeparationHarnackConstant`.
3. **Node H13 (`cfix` §1 constant chain)**: formalizes `C₃ = N · C_ceil^(N p)`,
   `δ₂ := min{1, 3.9e-31 / (C₃ C_S)}`, Theorem II.0.21-R1's `(ε5)` and `(ε8)` bounds, and
   Theorem 0.3's `τ₂ := min{δ₂ / 8, τ₁ / (1 + 8 C₃), τ₁² / (4.2e7 C₃)}` with `δ₃ = 8 τ₂`.
4. **A-posteriori slope sharpening (`spacer_aposteriori_slope_sharpening`)**: proves via
   `planar_directional_derivative_interpolation` and `minimal_graph_second_derivative_heinz` that a
   recovered sheet `v` within `w_tot` of a known sheet `u₁` of slope `≤ τ_known` over `B(x, s/5)`
   satisfies `|∇v(x)| ≤ τ_known + 4 √(10 · 21504 · w_tot / s)`, keeping recovered sheets within
   `spacerDeltaW = 2.1e-6` so they can serve as the known sheet in subsequent recovery steps.
5. **Multivalued Harnack + normal graph bridge (`spacer_multivalued_harnack_normal_bound`)**:
   packages `sector_harnack_multivalued` and `ordered_graph_normal_thin_chart_solution` for
   Corollary II.3.7-R1.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology InnerProductSpace
open scoped ContDiff Topology

/-! ## Master constants (`spacer-route-constants.md` §1.3) -/

/-- Master tilt budget `κ = 8 × 10⁻⁶`. -/
def spacerKappa : ℝ := 8 / 10 ^ 6

/-- Master S1 parameter `ρ = 10⁻¹¹`. -/
def spacerRho : ℝ := 1 / 10 ^ 11

/-- Master S1 slope `s₁ = 74 κ + 2555904 ρ = 6.1755904 × 10⁻⁴`. -/
def spacerS1 : ℝ :=
  2 * (spacerKappa * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * spacerRho)))

/-- Master wall / known-sheet slope budget `δ_w* = 2.1 × 10⁻⁶`. -/
def spacerDeltaW : ℝ := 21 / 10 ^ 7

/-- S1 graph radius `r_S(R) = (R / C_S) · (ρ / 16)`. -/
def spacerRS (R : ℝ) : ℝ := R / universalStableCurvatureConstant * (spacerRho / 16)

/-- R1 scale `r₁(R) = r_S(R) / 10`. -/
def spacerR1 (R : ℝ) : ℝ := spacerRS R / 10

/-- Heinz disk radius `ρ_H(R) = r_S(R) / 10`. -/
def spacerRhoH (R : ℝ) : ℝ := spacerRS R / 10

/-- Exhaustion step `s_ex(R) = r_S(R) / 20`. -/
def spacerSex (R : ℝ) : ℝ := spacerRS R / 20

/-- S3 segment length `t(R) = 8 × 10⁻¹² · r_S(R)`. -/
def spacerT (R : ℝ) : ℝ := (8 / 10 ^ 12) * spacerRS R

/-- Recovery ceiling margin `m(R) = r_S(R) / 40`. -/
def spacerM (R : ℝ) : ℝ := spacerRS R / 40

/-- Master admissible gap budget `w₀*(R) = 10⁻¹⁷ · r_S(R)`. -/
def spacerW0Star (R : ℝ) : ℝ := (1 / 10 ^ 17) * spacerRS R

theorem spacerKappa_nonneg : 0 ≤ spacerKappa := by norm_num [spacerKappa]
theorem spacerRho_pos : 0 < spacerRho := by norm_num [spacerRho]
theorem spacerDeltaW_nonneg : 0 ≤ spacerDeltaW := by norm_num [spacerDeltaW]

theorem spacerRS_pos {R : ℝ} (hR : 0 < R) : 0 < spacerRS R := by
  have hC : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  unfold spacerRS spacerRho
  positivity

theorem spacerR1_pos {R : ℝ} (hR : 0 < R) : 0 < spacerR1 R := by
  unfold spacerR1; linarith [spacerRS_pos hR]

theorem spacerRhoH_pos {R : ℝ} (hR : 0 < R) : 0 < spacerRhoH R := by
  unfold spacerRhoH; linarith [spacerRS_pos hR]

theorem spacerSex_pos {R : ℝ} (hR : 0 < R) : 0 < spacerSex R := by
  unfold spacerSex; linarith [spacerRS_pos hR]

theorem spacerT_pos {R : ℝ} (hR : 0 < R) : 0 < spacerT R := by
  unfold spacerT
  have := spacerRS_pos hR
  positivity

theorem spacerM_pos {R : ℝ} (hR : 0 < R) : 0 < spacerM R := by
  unfold spacerM; linarith [spacerRS_pos hR]

theorem spacerW0Star_pos {R : ℝ} (hR : 0 < R) : 0 < spacerW0Star R := by
  unfold spacerW0Star
  have := spacerRS_pos hR
  positivity

/-- `(L1)`: `ρ ≤ 1 / 4096`. -/
theorem spacer_master_insideRho : spacerRho ≤ 1 / 4096 := by
  norm_num [spacerRho]

/-- `(L2)`: `s₁ ≤ 1 / 1600`. -/
theorem spacer_master_smallS1 : spacerS1 ≤ 1 / 1600 := by
  norm_num [spacerS1, spacerKappa, spacerRho]

/-- `(L5)`: `δ_w* ≤ 1 / 1600`. -/
theorem spacer_master_small : spacerDeltaW ≤ 1 / 1600 := by
  norm_num [spacerDeltaW]

/-- `(L4)` for R1′: `s_ex + t + ρ_H < r_S - 8 r₁`. -/
theorem spacer_master_fit_R1p {R : ℝ} (hR : 0 < R) :
    spacerSex R + spacerT R + spacerRhoH R < spacerRS R - 8 * spacerR1 R := by
  have hr := spacerRS_pos hR
  unfold spacerSex spacerT spacerRhoH spacerR1
  linarith

/-- `(L4)` for one-sided recovery: `s_ex + t + ρ_H + m < r_S - 8 r₁`. -/
theorem spacer_master_fit_recovery {R : ℝ} (hR : 0 < R) :
    spacerSex R + spacerT R + spacerRhoH R + spacerM R < spacerRS R - 8 * spacerR1 R := by
  have hr := spacerRS_pos hR
  unfold spacerSex spacerT spacerRhoH spacerM spacerR1
  linarith

/-- `(L6)` thinness: `w₀ + (s₁ + δ_w) r_S ≤ r₁ / 100` whenever `w₀ ≤ w₀*(R)` and `δ_w ≤ δ_w*`. -/
theorem spacer_master_thin {R w₀ δw : ℝ} (hR : 0 < R)
    (hw : w₀ ≤ spacerW0Star R) (hδ : δw ≤ spacerDeltaW) :
    w₀ + (spacerS1 + δw) * spacerRS R ≤ spacerR1 R / 100 := by
  have hr := spacerRS_pos hR
  have h1 : (spacerS1 + δw) * spacerRS R ≤ (spacerS1 + spacerDeltaW) * spacerRS R :=
    mul_le_mul_of_nonneg_right (by linarith) hr.le
  dsimp only [spacerW0Star, spacerR1, spacerS1, spacerKappa, spacerRho, spacerDeltaW] at hw h1 ⊢
  linarith

/-- `(L7)` slope closure: `w₀ / t + 2 δ_w + 7 (3072 / ρ_H) t ≤ κ`. -/
theorem spacer_master_slope {R w₀ δw : ℝ} (hR : 0 < R)
    (hw : w₀ ≤ spacerW0Star R) (hδ : δw ≤ spacerDeltaW) :
    w₀ / spacerT R + 2 * δw + 7 * (3072 / spacerRhoH R) * spacerT R ≤ spacerKappa := by
  have hr := spacerRS_pos hR
  have ht := spacerT_pos hR
  have h1 : w₀ / spacerT R ≤ spacerW0Star R / spacerT R := div_le_div_of_nonneg_right hw ht.le
  have h2 : spacerW0Star R / spacerT R = 125 / 10 ^ 8 := by
    unfold spacerW0Star spacerT
    field_simp [hr.ne']
    norm_num
  have h3 : 7 * (3072 / spacerRhoH R) * spacerT R = 172032 / 10 ^ 11 := by
    unfold spacerRhoH spacerT
    field_simp [hr.ne']
    norm_num
  rw [h2] at h1
  rw [h3]
  dsimp only [spacerDeltaW, spacerKappa] at hδ ⊢
  linarith

/-- Exact scale formula for `w₀*(s / 16)` in Lemma II.3.8-R1. -/
theorem spacer_master_w0Star_recovery_scale (s : ℝ) :
    spacerW0Star (s / 16) = (390625 / 10 ^ 36) * s / universalStableCurvatureConstant := by
  unfold spacerW0Star spacerRS spacerRho
  ring

/-! ## Node H11: Discharging `f6_sheet_recovery`'s `ceiling` hypothesis -/

/-- If `V` is convex, the set of centers `c` with `closedBall c r ⊆ V` is convex. -/
theorem spacer_convex_inward_balls {V : Set ℂ} (hV : Convex ℝ V) (r : ℝ) :
    Convex ℝ {c : ℂ | closedBall c r ⊆ V} := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  set d : ℂ := z - (a • c₁ + b • c₂) with hddef
  have hdn : ‖d‖ ≤ r := hz
  have hz1 : c₁ + d ∈ closedBall c₁ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdn
  have hz2 : c₂ + d ∈ closedBall c₂ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdn
  have hcomb : a • (c₁ + d) + b • (c₂ + d) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    simp [hddef]
  rw [← hcomb]
  exact hV (hc₁ hz1) (hc₂ hz2) ha hb hab

/-- Converting an operator-norm slope bound `|fderiv v w d| ≤ s * ‖d‖` (with `s ≤ 1 / 4`) into
the squared-partial bound `∂₁ v² + ∂_I v² ≤ 1 / 4`. -/
theorem spacer_gradSq_le_quarter_of_slope {v : ℂ → ℝ} {w : ℂ} {s : ℝ}
    (hs : s ≤ 1 / 4) (hslope : ∀ d : ℂ, |fderiv ℝ v w d| ≤ s * ‖d‖) :
    fderiv ℝ v w 1 ^ 2 + fderiv ℝ v w Complex.I ^ 2 ≤ 1 / 4 := by
  have h1 : |fderiv ℝ v w 1| ≤ s := by simpa using hslope 1
  have h2 : |fderiv ℝ v w Complex.I| ≤ s := by simpa using hslope Complex.I
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h1
  have q1 : fderiv ℝ v w 1 ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have q2 : fderiv ℝ v w Complex.I ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

/-- **Node H11 (`spacer_recovery_ceiling`)**: discharges the `ceiling` hypothesis of
`f6_sheet_recovery` (`TubeSheetRecovery.lean:122–129`) via a Harnack chain (`sector_harnack_segment`
+ `minimal_graph_separation_harnack`) on `{c | closedBall c (m / 2) ⊆ V}`. -/
theorem spacer_recovery_ceiling
    {Ω K : Set ℂ} {u₁ : ℂ → ℝ}
    (smooth₁ : ∀ z ∈ Ω, ContDiffAt ℝ 2 u₁ z)
    (minimal₁ : ∀ z ∈ Ω, MinimalGraphEquation u₁ z)
    (gradient₁ : ∀ z ∈ Ω, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    {R ρ κ m winit w₀ D_K : ℝ} (positiveM : 0 < m)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀)
    (diamK : ∀ w ∈ thickening (R / universalStableCurvatureConstant * (ρ / 16)) K,
      ‖k₀ - w‖ ≤ D_K)
    {n : ℕ} (hsteps : 4 * D_K < (n : ℝ) * m)
    (hw : minimalGraphSeparationHarnackConstant ^ n * winit ≤ w₀) :
    ∀ (V : Set ℂ) (v : ℂ → ℝ), Convex ℝ V → IsOpen V →
      thickening m (K ∩ closedBall k₀ ρ₀) ⊆ V →
      V ⊆ thickening (R / universalStableCurvatureConstant * (ρ / 16)) K →
      (∀ w ∈ V, ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
        ∀ d, |fderiv ℝ v w d| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖d‖) →
      (∀ w ∈ V, u₁ w < v w) → (∀ w ∈ K ∩ closedBall k₀ ρ₀, v w - u₁ w ≤ winit) →
      ∀ w, closedBall w m ⊆ V → v w - u₁ w ≤ w₀ := by
  intro V v convexV openV initSub subThick facts orderedV initGap w hwBall
  have hVΩ : V ⊆ Ω := subThick.trans marginK
  have hC0 : 0 ≤ minimalGraphSeparationHarnackConstant :=
    (lt_of_lt_of_le one_pos sector_harnack_constant_one_le).le
  set Rin : Set ℂ := {c : ℂ | closedBall c (m / 2) ⊆ V}
  have convRin : Convex ℝ Rin := spacer_convex_inward_balls convexV (m / 2)
  have hk₀A₀ : k₀ ∈ K ∩ closedBall k₀ ρ₀ := ⟨hk₀, mem_closedBall_self nonnegativeρ₀⟩
  have hk₀Rin : k₀ ∈ Rin := by
    intro z hz
    apply initSub
    rw [mem_thickening_iff]
    refine ⟨k₀, hk₀A₀, ?_⟩
    have h1 : dist z k₀ ≤ m / 2 := hz
    linarith
  have hwRin : w ∈ Rin := (closedBall_subset_closedBall (by linarith)).trans hwBall
  have harnackStep : ∀ c ∈ Rin, ∀ z ∈ ball c ((m / 2) / 2), ∀ y ∈ ball c ((m / 2) / 2),
      v z - u₁ z ≤ minimalGraphSeparationHarnackConstant * (v y - u₁ y) := by
    intro c hc z hz y hy
    exact minimal_graph_separation_harnack openV (half_pos positiveM) hc
      (fun x hx => smooth₁ x (hVΩ hx)) (fun x hx => (facts x hx).1.of_le (by simp))
      (fun x hx => minimal₁ x (hVΩ hx)) (fun x hx => (facts x hx).2.1)
      (fun x hx => gradient₁ x (hVΩ hx))
      (fun x hx => spacer_gradSq_le_quarter_of_slope (by linarith) (facts x hx).2.2)
      (fun x hx => orderedV x (hc (ball_subset_closedBall hx))) hz hy
  have hwV : w ∈ V := hwBall (mem_closedBall_self positiveM.le)
  have hdist : ‖k₀ - w‖ ≤ D_K := diamK w (subThick hwV)
  have hchain := sector_harnack_segment (v := fun z => v z - u₁ z) hC0 (half_pos positiveM)
    convRin harnackStep hwRin hk₀Rin (n := n) (by linarith)
  have hinit : v k₀ - u₁ k₀ ≤ winit := initGap k₀ hk₀A₀
  calc v w - u₁ w
      ≤ minimalGraphSeparationHarnackConstant ^ n * (v k₀ - u₁ k₀) := hchain
    _ ≤ minimalGraphSeparationHarnackConstant ^ n * winit :=
        mul_le_mul_of_nonneg_left hinit (pow_nonneg hC0 n)
    _ ≤ w₀ := hw

/-- Scale-invariant Harnack chain step count for a recovery piece of dimensionless diameter
`diamRatio` at `R = s / 16` and `m = spacerM (s / 16)`. Independent of `s`. -/
def spacerCeilingSteps (diamRatio : ℝ) : ℕ :=
  ⌈4 * diamRatio * (10240 * universalStableCurvatureConstant * (10 ^ 11 : ℝ))⌉₊ + 1

/-- Scale-invariant Harnack ceiling factor `C_ceil(diamRatio) = C_H ^ spacerCeilingSteps diamRatio`. -/
def spacerCeilingFactor (diamRatio : ℝ) : ℝ :=
  minimalGraphSeparationHarnackConstant ^ spacerCeilingSteps diamRatio

theorem spacerCeilingFactor_ge_one (diamRatio : ℝ) : 1 ≤ spacerCeilingFactor diamRatio :=
  one_le_pow₀ sector_harnack_constant_one_le

theorem spacerCeilingFactor_pos (diamRatio : ℝ) : 0 < spacerCeilingFactor diamRatio :=
  lt_of_lt_of_le one_pos (spacerCeilingFactor_ge_one diamRatio)

/-- Scale-invariant `ceiling` discharge at recovery scale `R = s / 16` with master constants. -/
theorem spacer_recovery_ceiling_scale_invariant
    {Ω K : Set ℂ} {u₁ : ℂ → ℝ}
    (smooth₁ : ∀ z ∈ Ω, ContDiffAt ℝ 2 u₁ z)
    (minimal₁ : ∀ z ∈ Ω, MinimalGraphEquation u₁ z)
    (gradient₁ : ∀ z ∈ Ω, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    {s winit w₀ diamRatio : ℝ} (hs : 0 < s)
    (marginK : thickening (spacerRS (s / 16)) K ⊆ Ω)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀)
    (diamK : ∀ w ∈ thickening (spacerRS (s / 16)) K, ‖k₀ - w‖ ≤ diamRatio * s)
    (hw : spacerCeilingFactor diamRatio * winit ≤ w₀) :
    ∀ (V : Set ℂ) (v : ℂ → ℝ), Convex ℝ V → IsOpen V →
      thickening (spacerM (s / 16)) (K ∩ closedBall k₀ ρ₀) ⊆ V →
      V ⊆ thickening (spacerRS (s / 16)) K →
      (∀ w ∈ V, ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
        ∀ d, |fderiv ℝ v w d| ≤ spacerS1 * ‖d‖) →
      (∀ w ∈ V, u₁ w < v w) → (∀ w ∈ K ∩ closedBall k₀ ρ₀, v w - u₁ w ≤ winit) →
      ∀ w, closedBall w (spacerM (s / 16)) ⊆ V → v w - u₁ w ≤ w₀ := by
  have hR : 0 < s / 16 := by positivity
  have hm := spacerM_pos hR
  have hC : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  have hmEq : spacerM (s / 16) = s / (10240 * universalStableCurvatureConstant * (10 ^ 11 : ℝ)) := by
    unfold spacerM spacerRS spacerRho
    field_simp [hC.ne']
    ring
  have hsteps : 4 * (diamRatio * s) < (spacerCeilingSteps diamRatio : ℝ) * spacerM (s / 16) := by
    have hceil := Nat.le_ceil
      (4 * diamRatio * (10240 * universalStableCurvatureConstant * (10 ^ 11 : ℝ)))
    have hmul : (4 * diamRatio * (10240 * universalStableCurvatureConstant * (10 ^ 11 : ℝ))) *
          spacerM (s / 16) = 4 * (diamRatio * s) := by
      rw [hmEq]
      field_simp [hC.ne']
    have h1 : 4 * (diamRatio * s) ≤
        (⌈4 * diamRatio * (10240 * universalStableCurvatureConstant * (10 ^ 11 : ℝ))⌉₊ : ℝ) *
          spacerM (s / 16) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hceil hm.le
    unfold spacerCeilingSteps
    push_cast
    linarith
  exact spacer_recovery_ceiling smooth₁ minimal₁ gradient₁ hm spacer_master_smallS1 marginK
    hk₀ nonnegativeρ₀ diamK hsteps hw

/-! ## Node H13 (`cfix` §1): `C₃`, `δ₂`, `(ε5)`, `(ε8)`, and Theorem 0.3 `τ₂` -/

/-- The `C₃` factor of `cfix` §1.2: `C₃ := N · C_ceil^(N · p)`. -/
def spacerC3 (N p : ℕ) (C_ceil : ℝ) : ℝ := (N : ℝ) * C_ceil ^ (N * p)

theorem spacerC3_ge_one {N p : ℕ} {C_ceil : ℝ} (hN : 1 ≤ N) (hC : 1 ≤ C_ceil) :
    1 ≤ spacerC3 N p C_ceil := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : 1 ≤ C_ceil ^ (N * p) := one_le_pow₀ hC
  unfold spacerC3
  nlinarith

theorem spacerC3_pos {N p : ℕ} {C_ceil : ℝ} (hN : 1 ≤ N) (hC : 1 ≤ C_ceil) :
    0 < spacerC3 N p C_ceil :=
  lt_of_lt_of_le one_pos (spacerC3_ge_one hN hC)

/-- **Fix (1) (`cfix` §1.3)**: `δ₂ := min{1, 3.9 × 10⁻³¹ / (C₃ C_S)}`. -/
def spacerDelta2 (C₃ : ℝ) : ℝ :=
  min 1 ((39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant))

theorem spacerDelta2_pos {C₃ : ℝ} (hC₃ : 0 < C₃) : 0 < spacerDelta2 C₃ := by
  have hCS : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  unfold spacerDelta2
  exact lt_min one_pos (div_pos (by norm_num) (mul_pos hC₃ hCS))

theorem spacerDelta2_le_one (C₃ : ℝ) : spacerDelta2 C₃ ≤ 1 := min_le_left _ _

/-- Under `δ₃ ≤ spacerDelta2 C₃`, every recovery gap `C₃ δ₃ s` lies below `w₀*(s / 16)`. -/
theorem spacer_delta2_recovery_gap_le_w0Star {C₃ δ₃ s : ℝ} (hC₃ : 0 < C₃) (hs : 0 < s)
    (hδ : δ₃ ≤ spacerDelta2 C₃) :
    C₃ * δ₃ * s ≤ spacerW0Star (s / 16) := by
  have hCS : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  have h1 : δ₃ ≤ (39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant) :=
    hδ.trans (min_le_right _ _)
  have h2 : C₃ * δ₃ ≤ (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
    have hmul := mul_le_mul_of_nonneg_left h1 hC₃.le
    calc C₃ * δ₃ ≤ C₃ * ((39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant)) := hmul
      _ = (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by field_simp [hC₃.ne', hCS.ne']
  rw [spacer_master_w0Star_recovery_scale]
  have h3 : (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant * s ≤
      (390625 / 10 ^ 36 : ℝ) * s / universalStableCurvatureConstant := by
    have hnum : (39 / 10 ^ 32 : ℝ) ≤ 390625 / 10 ^ 36 := by norm_num
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hs.le) hCS.le
  exact (mul_le_mul_of_nonneg_right h2 hs.le).trans h3

/-- **`cfix` §1.4 (`(ε5)` implies recovery gap `< w₀*(s/16)`)**. -/
theorem spacer_cfix_eps5_implies_w0Star {C₃ ε s : ℝ} (hC₃ : 0 < C₃) (hs : 0 < s)
    (hε : ε < spacerDelta2 C₃ / (4 * Real.pi * Real.sqrt 2)) :
    C₃ * (4 * Real.pi * Real.sqrt 2 * ε) * s ≤ spacerW0Star (s / 16) := by
  have hfac : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
  have hδ : 4 * Real.pi * Real.sqrt 2 * ε ≤ spacerDelta2 C₃ := by
    have h := (lt_div_iff₀ hfac).mp hε
    linarith
  exact spacer_delta2_recovery_gap_le_w0Star hC₃ hs hδ

/-- **`cfix` §1.4 (`(ε8)` gives `4 √(10 H₀ C₃ · 4π√2 · ε) < τ₀`)**. -/
theorem spacer_cfix_eps8_sharpening {C₃ τ₀ ε : ℝ} (hC₃ : 0 < C₃) (hτ₀ : 0 < τ₀) (hε0 : 0 ≤ ε)
    (hε : ε < τ₀ ^ 2 / (62000000 * C₃)) :
    4 * Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε)) < τ₀ := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfac : 4 * Real.pi * Real.sqrt 2 < 17.7727 := by
    have h1 : 4 * Real.pi < 4 * 3.1416 := by linarith
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith [Real.sqrt_nonneg 2]
  have hCε : 62000000 * C₃ * ε < τ₀ ^ 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 62000000 * C₃)).mp hε
    linarith
  have hinner : 16 * (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε)) < τ₀ ^ 2 := by
    have hnonneg : 0 ≤ C₃ * ε := mul_nonneg hC₃.le hε0
    nlinarith
  have hroot : Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε)) < τ₀ / 4 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  calc 4 * Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε))
      < 4 * (τ₀ / 4) := mul_lt_mul_of_pos_left hroot (by norm_num)
    _ = τ₀ := by ring

/-- **Fix (1) (`cfix` §1.5)**: Theorem 0.3's `τ₂ := min{δ₂ / 8, τ₁ / (1 + 8 C₃), τ₁² / (4.2e7 C₃)}`. -/
def spacerTau2 (C₃ τ₁ : ℝ) : ℝ :=
  min (spacerDelta2 C₃ / 8) (min (τ₁ / (1 + 8 * C₃)) (τ₁ ^ 2 / (42000000 * C₃)))

theorem spacerTau2_pos {C₃ τ₁ : ℝ} (hC₃ : 0 < C₃) (hτ₁ : 0 < τ₁) : 0 < spacerTau2 C₃ τ₁ := by
  unfold spacerTau2
  exact lt_min (div_pos (spacerDelta2_pos hC₃) (by norm_num))
    (lt_min (div_pos hτ₁ (by linarith)) (div_pos (pow_pos hτ₁ 2) (by positivity)))

/-- With `δ₃ = 8 τ₂`, Theorem 0.3 satisfies `δ₃ ≤ δ₂` and `C₃ δ₃ s ≤ w₀*(s/16)`. -/
theorem spacer_tau2_recovery_gap_le_w0Star {C₃ τ₁ s : ℝ} (hC₃ : 0 < C₃) (hs : 0 < s) :
    C₃ * (8 * spacerTau2 C₃ τ₁) * s ≤ spacerW0Star (s / 16) := by
  have h1 : 8 * spacerTau2 C₃ τ₁ ≤ spacerDelta2 C₃ := by
    have hle : spacerTau2 C₃ τ₁ ≤ spacerDelta2 C₃ / 8 := min_le_left _ _
    linarith
  exact spacer_delta2_recovery_gap_le_w0Star hC₃ hs h1

/-- Theorem 0.3's `τ₂ ≤ τ₁ / 9` for `C₃ ≥ 1`. -/
theorem spacer_tau2_le_div_nine {C₃ τ₁ : ℝ} (hC₃ : 1 ≤ C₃) (hτ₁ : 0 ≤ τ₁) :
    spacerTau2 C₃ τ₁ ≤ τ₁ / 9 := by
  have h1 : spacerTau2 C₃ τ₁ ≤ τ₁ / (1 + 8 * C₃) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2 : τ₁ / (1 + 8 * C₃) ≤ τ₁ / 9 :=
    div_le_div_of_nonneg_left hτ₁ (by norm_num) (by linarith)
  exact h1.trans h2

/-- **`cfix` §1.5 square-root sharpening**: `τ₂ + 4 √(10 H₀ · 8 C₃ τ₂) ≤ τ₁`. -/
theorem spacer_tau2_sharpening_le_tau1 {C₃ τ₁ : ℝ} (hC₃ : 1 ≤ C₃) (hτ₁ : 0 < τ₁) :
    spacerTau2 C₃ τ₁ + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * (8 * spacerTau2 C₃ τ₁)) ≤ τ₁ := by
  have hC₃pos : 0 < C₃ := lt_of_lt_of_le one_pos hC₃
  have hτ₂pos : 0 < spacerTau2 C₃ τ₁ := spacerTau2_pos hC₃pos hτ₁
  have h1 : spacerTau2 C₃ τ₁ ≤ τ₁ / 9 := spacer_tau2_le_div_nine hC₃ hτ₁.le
  have h2 : spacerTau2 C₃ τ₁ ≤ τ₁ ^ 2 / (42000000 * C₃) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h3 : 42000000 * C₃ * spacerTau2 C₃ τ₁ ≤ τ₁ ^ 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 42000000 * C₃)).mp h2
    linarith
  have hsq : 16 * (10 * (7 * 3072) * C₃ * (8 * spacerTau2 C₃ τ₁)) ≤ (8 / 9 * τ₁) ^ 2 := by
    nlinarith
  have hroot : Real.sqrt (10 * (7 * 3072) * C₃ * (8 * spacerTau2 C₃ τ₁)) ≤ (2 / 9) * τ₁ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc spacerTau2 C₃ τ₁ + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * (8 * spacerTau2 C₃ τ₁))
      ≤ τ₁ / 9 + 4 * ((2 / 9) * τ₁) := add_le_add h1 (mul_le_mul_of_nonneg_left hroot (by norm_num))
    _ = τ₁ := by ring

/-! ## A-posteriori slope sharpening (`cfix` §1.3 & `cst` §2.4 (A4)) -/

/-- **A-posteriori slope sharpening.** If `u₁` and `v` are smooth minimal graphs on `U ⊇ ball x (s / 5)`
with slopes `≤ 1 / 4`, `|∇u₁(x)| ≤ τ_known`, and `|v - u₁| ≤ w_tot` on `ball x (s / 10)` with
`w_tot ≤ (7 * 3072 / 10) * s`, then
`|∂_d v(x)| ≤ (τ_known + 4 √(10 · 21504 · w_tot / s)) · ‖d‖` for every `d : ℂ`. -/
theorem spacer_aposteriori_slope_sharpening
    {u₁ v : ℂ → ℝ} {U : Set ℂ} {x : ℂ} {s τ_known w_tot : ℝ}
    (hs : 0 < s) (hw0 : 0 ≤ w_tot)
    (hwSmall : w_tot ≤ (7 * 3072 / 10) * s)
    (subU : ball x (s / 5) ⊆ U)
    (smooth₁ : ∀ y ∈ U, ContDiffAt ℝ ∞ u₁ y) (smooth₂ : ∀ y ∈ U, ContDiffAt ℝ ∞ v y)
    (minimal₁ : ∀ y ∈ U, MinimalGraphEquation u₁ y)
    (minimal₂ : ∀ y ∈ U, MinimalGraphEquation v y)
    (grad₁ : ∀ y ∈ U, fderiv ℝ u₁ y 1 ^ 2 + fderiv ℝ u₁ y Complex.I ^ 2 ≤ 1 / 4)
    (grad₂ : ∀ y ∈ U, fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y Complex.I ^ 2 ≤ 1 / 4)
    (slope₁ : ∀ d : ℂ, |fderiv ℝ u₁ x d| ≤ τ_known * ‖d‖)
    (close : ∀ y ∈ closedBall x (s / 10), |v y - u₁ y| ≤ w_tot) :
    ∀ d : ℂ, |fderiv ℝ v x d| ≤
      (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * w_tot / s)) * ‖d‖ := by
  have hunit : ∀ d : ℂ, ‖d‖ = 1 →
      |fderiv ℝ v x d| ≤ τ_known + 4 * Real.sqrt (10 * (7 * 3072) * w_tot / s) := by
    intro d hd
    have hxU : x ∈ U := subU (mem_ball_self (by positivity))
    have hdiff₁ : DifferentiableAt ℝ u₁ x := (smooth₁ x hxU).differentiableAt (by simp)
    have hdiff₂ : DifferentiableAt ℝ v x := (smooth₂ x hxU).differentiableAt (by simp)
    have hsubFderiv : fderiv ℝ (fun y => v y - u₁ y) x d = fderiv ℝ v x d - fderiv ℝ u₁ x d := by
      rw [fderiv_fun_sub hdiff₂ hdiff₁, sub_apply]
    have hstepDiff : |fderiv ℝ (fun y => v y - u₁ y) x d| ≤
        4 * Real.sqrt (10 * (7 * 3072) * w_tot / s) := by
      rcases hw0.eq_or_lt with rfl | hwPos
      · -- `w_tot = 0`: `v - u₁ = 0` on `ball x (s / 10)`
        have hzero : (fun y => v y - u₁ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < s / 10))]
            with y hy
          have hle := close y (ball_subset_closedBall hy)
          exact abs_nonpos_iff.mp hle
        rw [hzero.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply,
          abs_zero]
        positivity
      · set t : ℝ := Real.sqrt (w_tot * s / (10 * (7 * 3072))) with htdef
        have htPos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have htLe : t ≤ s / 10 := by
          rw [htdef, Real.sqrt_le_left (by positivity)]
          have h1 : w_tot * s ≤ (7 * 3072 / 10) * s * s :=
            mul_le_mul_of_nonneg_right hwSmall hs.le
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hsegBall : ∀ r ∈ Icc (0 : ℝ) t, x + r • d ∈ closedBall x (s / 10) := by
          intro r hr
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one,
            Real.norm_of_nonneg hr.1]
          exact hr.2.trans htLe
        have hnearBall : ∀ y ∈ closedBall x (s / 10), ball y (s / 10) ⊆ U := by
          intro y hy z hz
          apply subU
          rw [mem_ball, dist_eq_norm] at hz ⊢
          rw [mem_closedBall, dist_eq_norm] at hy
          have htri := norm_sub_le_norm_sub_add_norm_sub z y x
          linarith
        have hsecond : ∀ r ∈ Icc (0 : ℝ) t,
            |fderiv ℝ (fun y => fderiv ℝ (fun z => v z - u₁ z) y d) (x + r • d) d| ≤
              2 * (7 * (3072 / (s / 10))) := by
          intro r hr
          set y := x + r • d
          have hyC : y ∈ closedBall x (s / 10) := hsegBall r hr
          have hyB : ball y (s / 10) ⊆ U := hnearBall y hyC
          have hyU : y ∈ U := hyB (mem_ball_self (by positivity))
          have hgerm : (fun z => fderiv ℝ (fun w => v w - u₁ w) z d) =ᶠ[𝓝 y]
              fun z => fderiv ℝ v z d - fderiv ℝ u₁ z d := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < s / 10))]
              with z hz
            rw [fderiv_fun_sub ((smooth₂ z (hyB hz)).differentiableAt (by simp))
              ((smooth₁ z (hyB hz)).differentiableAt (by simp)), sub_apply]
          have hs₁ : ContDiffAt ℝ 2 u₁ y := (smooth₁ y hyU).of_le (by simp)
          have hs₂ : ContDiffAt ℝ 2 v y := (smooth₂ y hyU).of_le (by simp)
          have hd₁ : DifferentiableAt ℝ (fun z => fderiv ℝ u₁ z d) y :=
            ((hs₁.fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiffAt_const).differentiableAt one_ne_zero
          have hd₂ : DifferentiableAt ℝ (fun z => fderiv ℝ v z d) y :=
            ((hs₂.fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiffAt_const).differentiableAt one_ne_zero
          rw [hgerm.fderiv_eq (𝕜 := ℝ), fderiv_fun_sub hd₂ hd₁, sub_apply]
          have hH1 := minimal_graph_second_derivative_heinz (by positivity : 0 < s / 10)
            (fun z hz => smooth₁ z (hyB hz)) (fun z hz => minimal₁ z (hyB hz)) (grad₁ y hyU) hd.le
          have hH2 := minimal_graph_second_derivative_heinz (by positivity : 0 < s / 10)
            (fun z hz => smooth₂ z (hyB hz)) (fun z hz => minimal₂ z (hyB hz)) (grad₂ y hyU) hd.le
          have habs := abs_sub (fderiv ℝ (fun z => fderiv ℝ v z d) y d)
            (fderiv ℝ (fun z => fderiv ℝ u₁ z d) y d)
          linarith
        have hinterp := planar_directional_derivative_interpolation
          (f := fun z => v z - u₁ z) (U := U)
          (fun y hy => ((smooth₂ y hy).sub (smooth₁ y hy)).of_le (by norm_num))
          htPos (fun r hr => hnearBall _ (hsegBall r hr) (mem_ball_self (by positivity)))
          (fun r hr => close _ (hsegBall r hr)) hsecond
        have halg : 2 * w_tot / t + 2 * (7 * (3072 / (s / 10))) * t =
            4 * Real.sqrt (10 * (7 * 3072) * w_tot / s) := by
          have htSq : t ^ 2 = w_tot * s / (10 * (7 * 3072)) := Real.sq_sqrt (by positivity)
          have hrSq : (Real.sqrt (10 * (7 * 3072) * w_tot / s)) ^ 2 =
              10 * (7 * 3072) * w_tot / s := Real.sq_sqrt (by positivity)
          have hprod : t * Real.sqrt (10 * (7 * 3072) * w_tot / s) = w_tot := by
            have h1 : (t * Real.sqrt (10 * (7 * 3072) * w_tot / s)) ^ 2 = w_tot ^ 2 := by
              rw [mul_pow, htSq, hrSq]
              field_simp [hs.ne']
            have h2 := congrArg Real.sqrt h1
            rwa [Real.sqrt_sq (mul_nonneg htPos.le (Real.sqrt_nonneg _)),
              Real.sqrt_sq hwPos.le] at h2
          have hdiv : 2 * w_tot / t = 2 * Real.sqrt (10 * (7 * 3072) * w_tot / s) := by
            rw [div_eq_iff htPos.ne']
            linarith
          have hmul : 2 * (7 * (3072 / (s / 10))) * t =
              2 * Real.sqrt (10 * (7 * 3072) * w_tot / s) := by
            have h1 : (2 * (7 * (3072 / (s / 10))) * t) ^ 2 =
                (2 * Real.sqrt (10 * (7 * 3072) * w_tot / s)) ^ 2 := by
              conv_lhs => rw [mul_pow, htSq]
              conv_rhs => rw [mul_pow, hrSq]
              field_simp [hs.ne']
            have h2 := congrArg Real.sqrt h1
            rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
          linarith
        linarith
    have h1 := slope₁ d
    rw [hd, mul_one] at h1
    have htri : |fderiv ℝ v x d| ≤ |fderiv ℝ u₁ x d| + |fderiv ℝ v x d - fderiv ℝ u₁ x d| := by
      have := abs_add_le (fderiv ℝ u₁ x d) (fderiv ℝ v x d - fderiv ℝ u₁ x d)
      simpa only [add_sub_cancel] using this
    rw [hsubFderiv] at hstepDiff
    linarith
  intro d
  by_cases h0 : d = 0
  · simp [h0]
  · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr h0
    set e : ℂ := (‖d‖⁻¹ : ℝ) • d with hedef
    have heUnit : ‖e‖ = 1 := by
      rw [hedef, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le),
        inv_mul_cancel₀ hdpos.ne']
    have hdEq : d = ‖d‖ • e := by
      rw [hedef, smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    have hval : fderiv ℝ v x d = ‖d‖ * fderiv ℝ v x e := by
      conv_lhs => rw [hdEq]
      rw [map_smul, smul_eq_mul]
    rw [hval, abs_mul, abs_norm]
    have hb := hunit e heUnit
    nlinarith

/-- Under `τ_known ≤ 10⁻⁶` and `w_tot ≤ 3.9 × 10⁻³¹ s`, the sharpened slope stays within the
known-sheet budget `spacerDeltaW = 2.1 × 10⁻⁶` (`cfix` §1.3). -/
theorem spacer_aposteriori_within_known_budget {τ_known w_tot s : ℝ} (hs : 0 < s)
    (hτ : τ_known ≤ 1 / 10 ^ 6) (hw : w_tot ≤ (39 / 10 ^ 32 : ℝ) * s) :
    τ_known + 4 * Real.sqrt (10 * (7 * 3072) * w_tot / s) ≤ spacerDeltaW := by
  have h1 : 10 * (7 * 3072) * w_tot / s ≤ 10 * (7 * 3072) * (39 / 10 ^ 32 : ℝ) := by
    rw [div_le_iff₀ hs]
    nlinarith
  have hroot : Real.sqrt (10 * (7 * 3072) * w_tot / s) ≤ 1 / 10 ^ 11 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  unfold spacerDeltaW
  linarith

/-! ## Multivalued Harnack + normal-graph solution bridge (Cor II.3.7-R1) -/

/-- Combines `sector_harnack_multivalued` with `ordered_graph_normal_thin_chart_solution`:
on the inner sheet region, a single-point separation bound at `ζ₀` yields a global Harnack bound
on all inner sheets and a positive normal-graph solution over any small-foot harmonic conformal
chart of a lower sheet. -/
theorem spacer_multivalued_harnack_separation_bound {R N : ℝ} {u : ℂ → ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N))
    (positive : ∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sectorHarnackInnerSheets R N) {δ₀ : ℝ}
    (hinit : sublinearSepSeparation u ζ₀ ≤ δ₀) :
    ∀ ζ ∈ sectorHarnackInnerSheets R N,
      sublinearSepSeparation u ζ ≤
        minimalGraphSeparationHarnackConstant ^ (⌈8 * (1 + Real.pi) * N⌉₊ + 1) * δ₀ := by
  intro ζ hζ
  have hC0 : 0 ≤ minimalGraphSeparationHarnackConstant :=
    (lt_of_lt_of_le one_pos sector_harnack_constant_one_le).le
  exact (sector_harnack_multivalued graph positive hζ hζ₀).trans
    (mul_le_mul_of_nonneg_left hinit (pow_nonneg hC0 _))

/-- Positive normal-graph solution over a lower minimal graph when the separation at the center
`c` is bounded by `ρ₀` and `16 C_H ρ₀ ≤ R` with the numerical smallness of
`ordered_graph_normal_thin_chart_solution`. -/
theorem spacer_ordered_normal_graph_of_separation
    {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} {c : ℂ} {R ρ₀ t B : ℝ}
    (openU : IsOpen U) (radius : 0 < R) (insideU : closedBall c (2 * R) ⊆ U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z Complex.I ^ 2 ≤ 1 / 4)
    (ordered : ∀ z ∈ ball c R, u₁ z < u₂ z) (close : u₂ c - u₁ c ≤ ρ₀)
    (ht : 0 < t) (htR : t ≤ R / 4)
    (thinR : 16 * (minimalGraphSeparationHarnackConstant * ρ₀) ≤ R) (hB : 0 ≤ B)
    (small : 2 * (2 * (minimalGraphSeparationHarnackConstant * ρ₀) / t +
        2 * (7 * (3072 / R)) * t) +
      2 * (2 * (7 * (3072 / R))) * (minimalGraphSeparationHarnackConstant * ρ₀) +
      6 * B * (minimalGraphSeparationHarnackConstant * ρ₀) ≤ 1 / 100)
    {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (upward : ∀ z ∈ Ω, 0 < harmonicChartNormal X z 2)
    (feet : ∀ z ∈ Ω, orderedGraphNormalFoot (X z) ∈ ball c (R / 8))
    (curvature : ∀ z ∈ Ω, jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧
      (∀ z ∈ Ω, u z ≤ 3 / 2 * (minimalGraphSeparationHarnackConstant * ρ₀)) ∧
      (∀ z ∈ Ω, (X z + u z • harmonicChartNormal X z) 2 =
        u₂ (orderedGraphNormalFoot (X z + u z • harmonicChartNormal X z))) ∧
      (∀ z ∈ Ω, |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z Complex.I) ^ 2) /
          normalGraphChartMetric X z) ≤ 1 / 100) ∧
      (∀ z ∈ Ω, coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z = 0) :=
  ordered_graph_normal_thin_chart_solution openU radius insideU smooth₁ smooth₂ minimal₁ minimal₂
    gradient₁ gradient₂ ordered close ht htR thinR hB small openΩ harmonic conformal regularX
    onGraph upward feet curvature

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacer_master_insideRho
#print axioms TwoAxisHelicoid.spacer_master_smallS1
#print axioms TwoAxisHelicoid.spacer_master_small
#print axioms TwoAxisHelicoid.spacer_master_fit_R1p
#print axioms TwoAxisHelicoid.spacer_master_fit_recovery
#print axioms TwoAxisHelicoid.spacer_master_thin
#print axioms TwoAxisHelicoid.spacer_master_slope
#print axioms TwoAxisHelicoid.spacer_recovery_ceiling
#print axioms TwoAxisHelicoid.spacer_recovery_ceiling_scale_invariant
#print axioms TwoAxisHelicoid.spacer_delta2_recovery_gap_le_w0Star
#print axioms TwoAxisHelicoid.spacer_cfix_eps5_implies_w0Star
#print axioms TwoAxisHelicoid.spacer_cfix_eps8_sharpening
#print axioms TwoAxisHelicoid.spacer_tau2_recovery_gap_le_w0Star
#print axioms TwoAxisHelicoid.spacer_tau2_sharpening_le_tau1
#print axioms TwoAxisHelicoid.spacer_aposteriori_slope_sharpening
#print axioms TwoAxisHelicoid.spacer_aposteriori_within_known_budget
#print axioms TwoAxisHelicoid.spacer_multivalued_harnack_separation_bound
#print axioms TwoAxisHelicoid.spacer_ordered_normal_graph_of_separation
