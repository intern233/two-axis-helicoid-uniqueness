import TwoAxisHelicoid.TubeSheetPresence
import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.AlmostFlatSubsectorUnconditional
import TwoAxisHelicoid.SpacerSwept
import TwoAxisHelicoid.SpacerCeiling

/-!
# Node H5: Corollary II.3.1-R1 (barrier walls from Cor II.1.23, Harnack gap, and R1′ middle sheet)

Formalizes `spacer-route-constants.md` §2.2–§2.6 and `spacer-route-constants-fix.md` §3 slip 6:
* `spacerCorII31HarnackSteps ω = ⌊100 log(5ω/4)⌋₊ + 1` (`cst` §2.5 `n_H(ω)`) and
  `spacerCorII31Delta ω = C_H^{-n_H(ω)} · (4.1 × 10⁻³¹ / C_S)` (`cst` §2.6 stability-alternative `δ`).
* `spacer_corII31_delta_w0Star`: verifies `C_H^{n_H(ω)} δ R₂ ≤ spacerW0Star (R₂ / 15)` (`(δ2)`).
* `spacer_corII31_wall_slope_conversion`: verifies `tan(arctan τ₁ + 2 arctan(ε/2)) ≤ spacerDeltaW`
  for `τ₁, ε ≤ 10⁻⁶` (`cst` §2.3).
* `spacer_corII31_radial_distortion_cover`: verifies `cfix` §3 slip 6 (`3.1 × 10⁻⁶` radial distortion
  contains `[2R₂/3, 3ωR₂/2]` inside `[R₂/2, 2ωR₂]`).
* `spacer_corII31_walls_harnack_gap`: Step (A1) + `cst` §2.5 Harnack gap via `f6_walls_pinch_free`
  and `sector_harnack_trapped_walls` (`λ = 1/25`).
* `spacer_corII31_middle_sheet_of_TI`: Step (A2) middle-sheet continuation over convex `K ⊆ Ω_P`
  via `f6_sheet_stays_between_walls_from` with `swept` discharged by unconditional `T_I` +
  `spacer_swept_of_crosscut_D`.
* `spacer_corII31_barrier_walls_from_corII123`: wires `canonical_domain_regular_stable_immersion`
  on `barrierRegularLocus Q` (with `PreconnectedSpace` from `hReg`) directly into unconditional
  CM I Corollary II.1.23 (`almost_flat_unconditional_subsector_graph`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance spacerCorII31LocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance spacerCorII31SigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-! ## Constants and wall-slope conversion (`cst` §2.3, §2.5, §2.6; `cfix` §3 slip 6) -/

/-- Radial Harnack chain step count `n_H(w) = ⌊100 log(1.25 w)⌋₊ + 1` of `cst` §2.5. -/
def spacerCorII31HarnackSteps (w : ℝ) : ℕ := ⌊100 * Real.log (5 / 4 * w)⌋₊ + 1

/-- Corollary II.3.1-R1 gap constant `δ(w) = C_H^{-n_H(w)} · (4.1 × 10⁻³¹ / C_S)` (`cst` §2.6). -/
def spacerCorII31Delta (w : ℝ) : ℝ :=
  minimalGraphSeparationHarnackConstant ^ (-(spacerCorII31HarnackSteps w : ℤ)) *
    ((41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant)

theorem spacerCorII31Delta_pos (w : ℝ) : 0 < spacerCorII31Delta w := by
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le one_pos sector_harnack_constant_one_le
  have hCS : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  unfold spacerCorII31Delta
  exact mul_pos (zpow_pos hCH _) (div_pos (by norm_num) hCS)

/-- `(δ2)` of `cst` §2.6: for any `δ ≤ spacerCorII31Delta w`, the Harnack-propagated wall gap
satisfies `C_H^{n_H(w)} · δ R₂ ≤ spacerW0Star (R₂ / 15)`. -/
theorem spacer_corII31_delta_w0Star {w δ R₂ : ℝ} (hR₂ : 0 < R₂)
    (hδ : δ ≤ spacerCorII31Delta w) :
    minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w * (δ * R₂) ≤
      spacerW0Star (R₂ / 15) := by
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le one_pos sector_harnack_constant_one_le
  have hCS : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
  have hpow0 : 0 ≤ minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w :=
    pow_nonneg hCH.le _
  have hcancel : minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w *
      minimalGraphSeparationHarnackConstant ^ (-(spacerCorII31HarnackSteps w : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hCH.ne', add_neg_cancel, zpow_zero]
  have hstep : minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w * δ ≤
      (41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
    calc minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w * δ
        ≤ minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w *
            spacerCorII31Delta w := mul_le_mul_of_nonneg_left hδ hpow0
      _ = (minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w *
            minimalGraphSeparationHarnackConstant ^ (-(spacerCorII31HarnackSteps w : ℤ))) *
            ((41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant) := by
          unfold spacerCorII31Delta; ring
      _ = (41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by rw [hcancel, one_mul]
  have hw0Eq : spacerW0Star (R₂ / 15) =
      (1 / (240 * 10 ^ 28 : ℝ)) / universalStableCurvatureConstant * R₂ := by
    unfold spacerW0Star spacerRS spacerRho
    field_simp [hCS.ne']
    norm_num
  rw [hw0Eq, ← mul_assoc]
  have hnum : (41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤
      (1 / (240 * 10 ^ 28 : ℝ)) / universalStableCurvatureConstant :=
    div_le_div_of_nonneg_right (by norm_num) hCS.le
  exact mul_le_mul_of_nonneg_right (hstep.trans hnum) hR₂.le

/-- `(δ1)` of `cst` §2.6: `spacerCorII31Delta w ≤ 595 / 10^7` and `2 * spacerCorII31Delta w ≤ 1 / 6400`. -/
theorem spacer_corII31_delta_thin_apriori (w : ℝ) :
    spacerCorII31Delta w ≤ 595 / 10 ^ 7 ∧ 2 * spacerCorII31Delta w ≤ 1 / 6400 := by
  have hCHge1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hCSge1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hzpow : minimalGraphSeparationHarnackConstant ^ (-(spacerCorII31HarnackSteps w : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hCHge1)
  have hdiv : (41 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤ 41 / 10 ^ 32 :=
    div_le_self (by norm_num) hCSge1
  have hle : spacerCorII31Delta w ≤ 41 / 10 ^ 32 := by
    unfold spacerCorII31Delta
    have h1 := mul_le_mul hzpow hdiv (div_nonneg (by norm_num) (by linarith only [hCSge1])) zero_le_one
    linarith only [h1]
  exact ⟨by linarith only [hle], by linarith only [hle]⟩

/-- Elementary tangent addition formula `tan (x + y) = (tan x + tan y) / (1 - tan x * tan y)`. -/
theorem spacer_tan_add_formula {x y : ℝ} (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0)
    (hxy : Real.cos (x + y) ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.cos_add]
  have hden : 1 - Real.sin x / Real.cos x * (Real.sin y / Real.cos y) ≠ 0 := by
    intro h0
    apply hxy
    have h1 : Real.cos x * Real.cos y - Real.sin x * Real.sin y =
        (1 - Real.sin x / Real.cos x * (Real.sin y / Real.cos y)) * (Real.cos x * Real.cos y) := by
      field_simp [hx, hy]
    rw [Real.cos_add, h1, h0, zero_mul]
  field_simp [hx, hy, hxy, hden]

/-- **Wall-slope conversion (`cst` §2.3)**: for `0 ≤ τ₁ ≤ 10⁻⁶` and `0 ≤ ε ≤ 10⁻⁶`,
`tan(arctan τ₁ + 2 arctan(ε / 2)) ≤ spacerDeltaW = 2.1 × 10⁻⁶`. -/
theorem spacer_corII31_wall_slope_conversion {τ₁ ε : ℝ}
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 6) :
    Real.tan (Real.arctan τ₁ + 2 * Real.arctan (ε / 2)) ≤ spacerDeltaW := by
  set a := Real.arctan τ₁
  set b := Real.arctan (ε / 2)
  have ha0 : 0 ≤ a := Real.arctan_nonneg.mpr hτ0
  have hb0 : 0 ≤ b := Real.arctan_nonneg.mpr (by linarith only [hε0])
  have haSmall : a < Real.pi / 4 := by
    calc a = Real.arctan τ₁ := rfl
      _ < Real.arctan 1 := Real.arctan_strictMono (by linarith only [hτ1])
      _ = Real.pi / 4 := Real.arctan_one
  have hbSmall : b < Real.pi / 8 := by
    have h1 : Real.tan (Real.pi / 8) > 1 / 10 ^ 6 := by
      have hpos : 0 < Real.pi / 8 := by positivity
      have hlt : Real.pi / 8 < Real.pi / 2 := by linarith only [Real.pi_pos]
      have hsin := Real.sin_gt_sub_cube hpos
      have hcosLe : Real.cos (Real.pi / 8) ≤ 1 := Real.cos_le_one _
      have hcosPos : 0 < Real.cos (Real.pi / 8) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], hlt⟩
      rw [Real.tan_eq_sin_div_cos, gt_iff_lt, lt_div_iff₀ hcosPos]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hcube : (Real.pi / 8) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hpos.le (by linarith only [hpi4]) 3
      linarith only [hsin, hcube, hcosLe, hpi3]
    have h2 : ε / 2 < Real.tan (Real.pi / 8) := by linarith only [hε1, h1]
    have h3 := Real.arctan_strictMono h2
    rwa [Real.arctan_tan (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at h3
  have hcosA : Real.cos a ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [ha0, Real.pi_pos], by linarith only [haSmall, Real.pi_pos]⟩).ne'
  have hcosB : Real.cos b ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hb0, Real.pi_pos], by linarith only [hbSmall, Real.pi_pos]⟩).ne'
  have hcos2B : Real.cos (b + b) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hb0, Real.pi_pos], by linarith only [hbSmall, Real.pi_pos]⟩).ne'
  have hcosSum : Real.cos (a + (b + b)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [ha0, hb0, Real.pi_pos], by linarith only [haSmall, hbSmall, Real.pi_pos]⟩).ne'
  have htanA : Real.tan a = τ₁ := Real.tan_arctan τ₁
  have htanB : Real.tan b = ε / 2 := Real.tan_arctan (ε / 2)
  have htan2B : Real.tan (b + b) = ε / (1 - (ε / 2) ^ 2) := by
    rw [spacer_tan_add_formula hcosB hcosB hcos2B, htanB]
    ring
  have h2Bbound : 0 ≤ Real.tan (b + b) ∧ Real.tan (b + b) ≤ 101 / 10 ^ 8 := by
    rw [htan2B]
    have hdenPos : 0 < 1 - (ε / 2) ^ 2 := by nlinarith only [hε0, hε1]
    refine ⟨div_nonneg hε0 hdenPos.le, ?_⟩
    rw [div_le_iff₀ hdenPos]
    nlinarith only [hε0, hε1]
  have hEq : a + 2 * b = a + (b + b) := by ring
  rw [hEq, spacer_tan_add_formula hcosA hcos2B hcosSum, htanA]
  have hden2 : 0 < 1 - τ₁ * Real.tan (b + b) := by
    nlinarith only [hτ0, hτ1, h2Bbound.1, h2Bbound.2]
  rw [div_le_iff₀ hden2]
  unfold spacerDeltaW
  nlinarith only [hτ0, hτ1, h2Bbound.1, h2Bbound.2]

/-- **`cfix` §3 slip 6 radial distortion containment**: with relative radial distortion `≤ 3.1 × 10⁻⁶`,
the distorted image of `[R₂/2, 2 w R₂]` contains `[2R₂/3, 3 w R₂/2]`. -/
theorem spacer_corII31_radial_distortion_cover {R₂ w : ℝ} (hR₂ : 0 < R₂) (hw : 0 < w) :
    (1 / 2 : ℝ) * R₂ * (1 + 31 / 10 ^ 7) < (2 / 3 : ℝ) * R₂ ∧
    (3 / 2 : ℝ) * w * R₂ < 2 * w * R₂ * (1 - 31 / 10 ^ 7) := by
  refine ⟨by linarith only [hR₂], by nlinarith only [hR₂, hw]⟩

/-! ## Step (A1) + `cst` §2.5: Harnack gap between trapped walls on `Ω_P` -/

/-- **Step (A1) + Harnack gap lemma (`cst` §2.4 (A1), §2.5).** -/
theorem spacer_corII31_walls_harnack_gap
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δw : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δw)
    {V : Set ℂ} {rScale : ℂ → ℝ} (scale : TrappedScale Y U u₁ u₃ V rScale)
    (connV : IsPreconnected V) {p₀ : ℂ} (hp₀ : p₀ ∈ V)
    (ordered₀ : u₁ p₀ < u₃ p₀) (present₀ : TrappedPresence Y U u₁ u₃ p₀ (rScale p₀))
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₃ : ∀ z ∈ U, ContDiffAt ℝ 2 u₃ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₃ : ∀ z ∈ U, MinimalGraphEquation u₃ z)
    (grad₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (grad₃ : ∀ z ∈ U, fderiv ℝ u₃ z 1 ^ 2 + fderiv ℝ u₃ z Complex.I ^ 2 ≤ 1 / 4)
    {R₂ w θ δ : ℝ} (hR₂ : 0 < R₂) (hw : 1 ≤ w)
    (insideRay : ∀ t ∈ Icc (Real.log (4 / 5 * R₂)) (Real.log (5 / 4 * w * R₂)),
      closedBall (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆ U)
    (coveredRay : ∀ t ∈ Icc (Real.log (4 / 5 * R₂)) (Real.log (5 / 4 * w * R₂)),
      ball (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆ V)
    (anchorGap : u₃ (Complex.exp ((Real.log R₂ : ℂ) + (θ : ℂ) * I)) -
      u₁ (Complex.exp ((Real.log R₂ : ℂ) + (θ : ℂ) * I)) ≤ δ * R₂) :
    (∀ x ∈ V, u₁ x < u₃ x ∧ TrappedPresence Y U u₁ u₃ x (rScale x)) ∧
    (∀ t ∈ Icc (Real.log (4 / 5 * R₂)) (Real.log (5 / 4 * w * R₂)),
      0 < u₃ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - u₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ∧
      u₃ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - u₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
        minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w * (δ * R₂)) ∧
    (δ ≤ spacerCorII31Delta w →
      ∀ t ∈ Icc (Real.log (4 / 5 * R₂)) (Real.log (5 / 4 * w * R₂)),
        u₃ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - u₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
          spacerW0Star (R₂ / 15)) := by
  have hr1 := f6_walls_pinch_free walls scale connV hp₀ ordered₀ present₀
  let a : ℝ := Real.log (4 / 5 * R₂)
  let b : ℝ := Real.log (5 / 4 * w * R₂)
  let Rseg : Set ℂ := {ζ : ℂ | ζ.re ∈ Icc a b ∧ ζ.im = θ}
  have hconv : Convex ℝ Rseg := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hc12
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [add_re, smul_re, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.1.1 hc₁
      have h2 := mul_le_mul_of_nonneg_left hy.1.1 hc₂
      have h3 : a = c₁ * a + c₂ * a := by rw [← add_mul, hc12, one_mul]
      linarith only [h1, h2, h3]
    · simp only [add_re, smul_re, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.1.2 hc₁
      have h2 := mul_le_mul_of_nonneg_left hy.1.2 hc₂
      have h3 : b = c₁ * b + c₂ * b := by rw [← add_mul, hc12, one_mul]
      linarith only [h1, h2, h3]
    · simp only [add_im, smul_im, smul_eq_mul, hx.2, hy.2, ← add_mul, hc12, one_mul]
  have hzetaEq : ∀ ζ ∈ Rseg, ζ = (ζ.re : ℂ) + (θ : ℂ) * I := fun ζ hζ => by
    apply Complex.ext <;> simp [hζ.2]
  have hinside : ∀ ζ ∈ Rseg, closedBall (Complex.exp ζ) ((1 / 25 : ℝ) * ‖Complex.exp ζ‖) ⊆ U := by
    intro ζ hζ; rw [hzetaEq ζ hζ]; exact insideRay ζ.re hζ.1
  have hcovered : ∀ ζ ∈ Rseg, ball (Complex.exp ζ) ((1 / 25 : ℝ) * ‖Complex.exp ζ‖) ⊆ V := by
    intro ζ hζ; rw [hzetaEq ζ hζ]; exact coveredRay ζ.re hζ.1
  have hCH0 : 0 ≤ minimalGraphSeparationHarnackConstant :=
    (lt_of_lt_of_le one_pos sector_harnack_constant_one_le).le
  have hlogLow : Real.log R₂ - a = Real.log (5 / 4) := by
    dsimp only [a]
    rw [← Real.log_div hR₂.ne' (by positivity)]
    congr 1; field_simp [hR₂.ne']
  have hlogHigh : b - Real.log R₂ = Real.log (5 / 4 * w) := by
    dsimp only [b]
    rw [← Real.log_div (by positivity) hR₂.ne']
    congr 1; field_simp [hR₂.ne']
  have hlogMono : Real.log (5 / 4) ≤ Real.log (5 / 4 * w) :=
    Real.log_le_log (by norm_num) (by nlinarith only [hw])
  have hharnack : ∀ t ∈ Icc a b,
      0 < u₃ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - u₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ∧
      u₃ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - u₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
        minimalGraphSeparationHarnackConstant ^ spacerCorII31HarnackSteps w * (δ * R₂) := by
    intro t ht
    let ζ : ℂ := (t : ℂ) + (θ : ℂ) * I
    let ζ' : ℂ := (Real.log R₂ : ℂ) + (θ : ℂ) * I
    have hζR : ζ ∈ Rseg := ⟨by simpa [ζ] using ht, by simp [ζ]⟩
    have hζ'R : ζ' ∈ Rseg := by
      refine ⟨?_, by simp [ζ']⟩
      have hlog54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
      have hre : ζ'.re = Real.log R₂ := by simp [ζ']
      rw [hre]
      exact ⟨by linarith only [hlogLow, hlog54], by linarith only [hlogHigh, hlogMono, hlog54]⟩
    have hpos : 0 < u₃ (Complex.exp ζ) - u₁ (Complex.exp ζ) := by
      have hmemV : Complex.exp ζ ∈ V := hcovered ζ hζR (mem_ball_self
        (mul_pos (by norm_num) (norm_pos_iff.mpr (Complex.exp_ne_zero ζ))))
      exact sub_pos.mpr (hr1 _ hmemV).1
    have hdiffNorm : ‖ζ' - ζ‖ ≤ Real.log (5 / 4 * w) := by
      have heq : ζ' - ζ = ((Real.log R₂ - t : ℝ) : ℂ) := by
        dsimp only [ζ, ζ']; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [ht.2, hlogHigh], by linarith only [ht.1, hlogLow, hlogMono]⟩
    have hsteps : 4 * ‖ζ' - ζ‖ < (spacerCorII31HarnackSteps w : ℝ) * (1 / 25 : ℝ) := by
      have hfl := Nat.lt_floor_add_one (100 * Real.log (5 / 4 * w))
      unfold spacerCorII31HarnackSteps
      push_cast
      linarith only [hdiffNorm, hfl]
    have hchain := sector_harnack_trapped_walls walls scale connV hp₀ ordered₀ present₀
      smooth₁ smooth₃ minimal₁ minimal₃ grad₁ grad₃ hconv (by norm_num : (0 : ℝ) < 1 / 25)
      (by norm_num : (1 / 25 : ℝ) ≤ 1) hinside hcovered hζR hζ'R hsteps
    exact ⟨hpos, hchain.trans (mul_le_mul_of_nonneg_left anchorGap (pow_nonneg hCH0 _))⟩
  refine ⟨hr1, hharnack, fun hδ t ht => ?_⟩
  exact (hharnack t ht).2.trans (spacer_corII31_delta_w0Star hR₂ hδ)

/-! ## Step (A2): Middle sheet stays between walls via unconditional `T_I` + crosscut `D` -/

section MiddleSheet

variable {δ : 𝔼 → ℝ}
  (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
  (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)

/-- **Step (A2) of Corollary II.3.1-R1 (`cst` §2.4 (A2), §3.7).**
Continues a middle sheet of `Γ_M` between barrier walls `u₁, u₃` over a convex bounded piece
`K ⊆ Ω_P` at scale `R = R₂ / 15`, discharging `swept` unconditionally from `T_I` (`hReg`) +
`spacer_swept_of_crosscut_D` and verifying all `(L1)`–`(L7)` constraints via `SpacerCeiling`. -/
theorem spacer_corII31_middle_sheet_of_TI
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
      ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw) (smallδ : δw ≤ spacerDeltaW)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) = wallGraphPoint u₃ z)
    {R₂ w₀ : ℝ} (hR₂ : 0 < R₂)
    (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) (hwStar : w₀ ≤ spacerW0Star (R₂ / 15))
    (room : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * spacerR1 (R₂ / 15) → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    (marginK : thickening (spacerRS (R₂ / 15)) K ⊆ Ω)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧ regularLocusCartesian Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ₀ u))
    (presentBelow : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (presentAbove : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ z) 2) u₃)
    -- Crosscut-D parameter-disk data discharging `swept`
    {φstrip : ℝ × ℝ → ℂ} {r₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φstrip r₂ R₂
      (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf : ℝ}
    (near : ∀ w ∈ Near, surfaceCartesianEquiv (Q w : 𝔼) 0 ≤ a)
    (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖(Q w : 𝔼)‖)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) {Keta : Set ℂ}
    (connKeta : IsPreconnected Keta) (startKeta : φstrip (r₂, θη) ∈ Keta)
    {e : ℂ} (eKeta : e ∈ Keta) (sphereE : e ∈ sphere (0 : ℂ) 1)
    (subKeta : Keta ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r₂})
    (etaNear : Keta ∩ sphere (0 : ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) (ha : a < 3 * ρ / 4)
    {i₂ i₃ kM kP : ℤ} {Mc : ℕ} (hMc : 1 ≤ Mc) (low : 0 ≤ i₂) (gap₁ : i₂ + Mc ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + Mc ≤ i₃) (high : i₃ ≤ (m₀ : ℤ) - 1)
    (shortPaths : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian Q (ψ u) 2 ∧ regularLocusCartesian Q (ψ u) 2 < u₃ u) →
      ∀ u ∈ S, ∃ (θp : ℝ) (πp : Path (φstrip (ρ, θp)) (ψ u : ℂ)) (L : ℝ),
        θp ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP) ∧
        (∀ t, πp t ∈ ball (0 : ℂ) 1) ∧
        (∀ t, t ≠ 0 → ρ < ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (πp t) : 𝔼))‖) ∧
        eVariationOn (fun t => (Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal L ∧
        L < ((Mc : ℝ) - 1) * ρ ∧
        2 * (R₂ / 15) < min (((Mc : ℝ) - 1) * ρ - L)
          (min (Rf - ‖(Q (ψ u : ℂ) : 𝔼)‖)
            (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (ψ u : ℂ) : 𝔼))‖ - ρ))) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ u)) ∧
      ∀ x, closedBall x (spacerR1 (R₂ / 15)) ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x (spacerR1 (R₂ / 15)) ∧
        TrappedPresence Y K (fun z => regularLocusCartesian Q (φ z) 2) u₃ x (spacerR1 (R₂ / 15)) := by
  have hR : 0 < R₂ / 15 := div_pos hR₂ (by norm_num)
  have hswept : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian Q (ψ u) 2 ∧ regularLocusCartesian Q (ψ u) 2 < u₃ u) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (ψ u) x ≤
        ENNReal.ofReal (2 * (R₂ / 15))} := by
    intro S ψ convS subSK initSubS contψ eqψ betψ u huS
    obtain ⟨θp, πp, L, hθp, hdisk, hout, hlen, hshort, hbound⟩ :=
      shortPaths S ψ convS subSK initSubS contψ eqψ betψ u huS
    exact spacer_swept_of_crosscut_D hQ hReg harmonic strip nearSub connNear near farBound hθη
      connKeta startKeta eKeta sphereE subKeta etaNear inner outer ha hMc low gap₁ order gap₂ high
      hθp (ψ u) πp hdisk hout hlen hshort hR.le hbound
  exact f6_sheet_stays_between_walls_from hδ U hU flat hγ hq hQ core harmonic continuousY regularY
    minimalY properY avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room
    convexK boundedK hR spacerRho_pos spacer_master_insideRho spacerKappa_nonneg
    spacer_master_smallS1 marginK (spacerSex_pos hR) (spacerT_pos hR) (spacerRhoH_pos hR)
    (spacerR1_pos hR) (spacer_master_fit_R1p hR) (smallδ.trans spacer_master_small)
    (spacer_master_thin hR hwStar smallδ) (spacer_master_slope hR hwStar smallδ)
    hk₀ nonnegativeρ₀ φ₀ continuous₀ initial presentBelow presentAbove hswept

/-- **Lipschitz-path variant of `spacer_corII31_middle_sheet_of_TI`**: threads the `1`-Lipschitz
height bound of `ψ` on convex `S` into `shortPaths` so straight-line paths in `S` have explicit
variation `≤ √2 ‖u - k₀‖`. -/
theorem spacer_corII31_middle_sheet_of_TI_lip
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
      ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw) (smallδ : δw ≤ spacerDeltaW)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : 𝔼) = wallGraphPoint u₃ z)
    {R₂ w₀ : ℝ} (hR₂ : 0 < R₂)
    (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) (hwStar : w₀ ≤ spacerW0Star (R₂ / 15))
    (room : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * spacerR1 (R₂ / 15) → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    (marginK : thickening (spacerRS (R₂ / 15)) K ⊆ Ω)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧ regularLocusCartesian Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ₀ u))
    (initialLip : ∀ x ∈ K ∩ closedBall k₀ ρ₀, ∀ z ∈ K ∩ closedBall k₀ ρ₀,
      |regularLocusCartesian Q (φ₀ z) 2 - regularLocusCartesian Q (φ₀ x) 2| ≤ ‖z - x‖)
    (presentBelow : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (presentAbove : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ z) 2) u₃)
    {φstrip : ℝ × ℝ → ℂ} {r₂ : ℝ} {m₀ : ℕ}
    (strip : param_disk_minp_strip (fun z => surfaceCartesianEquiv (Q z : 𝔼)) φstrip r₂ R₂
      (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi))
    {Near : Set ℂ} (nearSub : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf : ℝ}
    (near : ∀ w ∈ Near, surfaceCartesianEquiv (Q w : 𝔼) 0 ≤ a)
    (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖(Q w : 𝔼)‖)
    {θη : ℝ} (hθη : θη ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi)) {Keta : Set ℂ}
    (connKeta : IsPreconnected Keta) (startKeta : φstrip (r₂, θη) ∈ Keta)
    {e : ℂ} (eKeta : e ∈ Keta) (sphereE : e ∈ sphere (0 : ℂ) 1)
    (subKeta : Keta ⊆ {z | z ∈ closedBall (0 : ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q z : 𝔼))‖ ≤ r₂})
    (etaNear : Keta ∩ sphere (0 : ℂ) 1 ⊆ Near)
    {ρ : ℝ} (inner : 4 * r₂ < ρ) (outer : ρ < R₂) (ha : a < 3 * ρ / 4)
    {i₂ i₃ kM kP : ℤ} {Mc : ℕ} (hMc : 1 ≤ Mc) (low : 0 ≤ i₂) (gap₁ : i₂ + Mc ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + Mc ≤ i₃) (high : i₃ ≤ (m₀ : ℤ) - 1)
    (shortPaths : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian Q (ψ u) 2 ∧ regularLocusCartesian Q (ψ u) 2 < u₃ u) →
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian Q (ψ z) 2 - regularLocusCartesian Q (ψ x) 2| ≤ ‖z - x‖) →
      ∀ u ∈ S, ∃ (θp : ℝ) (πp : Path (φstrip (ρ, θp)) (ψ u : ℂ)) (L : ℝ),
        θp ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP) ∧
        (∀ t, πp t ∈ ball (0 : ℂ) 1) ∧
        (∀ t, t ≠ 0 → ρ < ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (πp t) : 𝔼))‖) ∧
        eVariationOn (fun t => (Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal L ∧
        L < ((Mc : ℝ) - 1) * ρ ∧
        2 * (R₂ / 15) < min (((Mc : ℝ) - 1) * ρ - L)
          (min (Rf - ‖(Q (ψ u : ℂ) : 𝔼)‖)
            (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q (ψ u : ℂ) : 𝔼))‖ - ρ))) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit spacerKappa (φ u)) ∧
      ∀ x, closedBall x (spacerR1 (R₂ / 15)) ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x (spacerR1 (R₂ / 15)) ∧
        TrappedPresence Y K (fun z => regularLocusCartesian Q (φ z) 2) u₃ x (spacerR1 (R₂ / 15)) := by
  have hR : 0 < R₂ / 15 := div_pos hR₂ (by norm_num)
  have hswept : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian Q (ψ u) 2 ∧ regularLocusCartesian Q (ψ u) 2 < u₃ u) →
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian Q (ψ z) 2 - regularLocusCartesian Q (ψ x) 2| ≤ ‖z - x‖) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (ψ u) x ≤
        ENNReal.ofReal (2 * (R₂ / 15))} := by
    intro S ψ convS subSK initSubS contψ eqψ betψ lipψ u huS
    obtain ⟨θp, πp, L, hθp, hdisk, hout, hlen, hshort, hbound⟩ :=
      shortPaths S ψ convS subSK initSubS contψ eqψ betψ lipψ u huS
    exact spacer_swept_of_crosscut_D hQ hReg harmonic strip nearSub connNear near farBound hθη
      connKeta startKeta eKeta sphereE subKeta etaNear inner outer ha hMc low gap₁ order gap₂ high
      hθp (ψ u) πp hdisk hout hlen hshort hR.le hbound
  exact f6_sheet_stays_between_walls_from_lip hδ U hU flat hγ hq hQ core harmonic continuousY regularY
    minimalY properY avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room
    convexK boundedK hR spacerRho_pos spacer_master_insideRho spacerKappa_nonneg
    spacer_master_smallS1 marginK (spacerSex_pos hR) (spacerT_pos hR) (spacerRhoH_pos hR)
    (spacerR1_pos hR) (spacer_master_fit_R1p hR) (smallδ.trans spacer_master_small)
    (spacer_master_thin hR hwStar smallδ) (spacer_master_slope hR hwStar smallδ)
    hk₀ nonnegativeρ₀ φ₀ continuous₀ initial initialLip presentBelow presentAbove hswept

/-- **Unconditional barrier-wall generation from CM I Corollary II.1.23 on `barrierRegularLocus Q`.**
Uses unconditional `T_I` (`(barrierRegularLocus Q : Set ℂ) = ball 0 1`, hence `PreconnectedSpace`)
and `canonical_domain_regular_stable_immersion` to invoke `almost_flat_unconditional_subsector_graph`
directly on the stable immersed F6 disk `barrierRegularLocus Q`. -/
theorem spacer_corII31_barrier_walls_from_corII123 {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ (_ : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
          ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
        {q : C(closedDisk, U)} {γU : freeLoop U}
        (_ : IsMorreyDisk (canonicalPositiveDomainMetric
          (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
        {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
        (_ : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
        (_ : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
        (_ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
        {ν : ℝ → TangentBundle 𝓘(ℝ, ℂ) (barrierRegularLocus Q)}
        (_ : AlmostFlatNormalCurve (barrierRegularMetric hQ) ν)
        {r₁ : ℝ} (_ : 0 < r₁)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          1 / (2 * r₁) ≤ almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ∧
            almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ≤ 2 / r₁)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          ‖coordinateToEuclidean (regularLocusCartesian Q (ν s).proj)‖ ≤ 2 * r₁)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (ν s).proj x ≤
            ENNReal.ofReal (Ω₁ ^ 2 * ω₀ * r₁ + r₁ / 2)}),
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → barrierRegularLocus Q)
            (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph (regularLocusCartesian Q)
            (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ u
            (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap (barrierRegularMetric hQ) ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
              riemannianEDistOf (barrierRegularMetric hQ) (ν s).proj (Ψ w) <
                ENNReal.ofReal (2 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, hcor⟩ := almost_flat_unconditional_subsector_graph.{0} hω hε
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro flat q γU hq Q hQ hReg core harmonic ν curve r₁ hr₁ curv ballB compact
  let : PreconnectedSpace (barrierRegularLocus Q) :=
    isPreconnected_iff_preconnectedSpace.mp (hReg ▸ (convex_ball (0 : ℂ) 1).isPreconnected)
  obtain ⟨smooth, isometric, reg, minimal, nonpos, stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  exact hcor (barrierRegularMetric hQ) smooth isometric reg minimal nonpos stable curve hr₁ curv
    ballB compact

end MiddleSheet

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacerCorII31Delta_pos
#print axioms TwoAxisHelicoid.spacer_corII31_delta_w0Star
#print axioms TwoAxisHelicoid.spacer_corII31_delta_thin_apriori
#print axioms TwoAxisHelicoid.spacer_corII31_wall_slope_conversion
#print axioms TwoAxisHelicoid.spacer_corII31_radial_distortion_cover
#print axioms TwoAxisHelicoid.spacer_corII31_walls_harnack_gap
#print axioms TwoAxisHelicoid.spacer_corII31_middle_sheet_of_TI
#print axioms TwoAxisHelicoid.spacer_corII31_middle_sheet_of_TI_lip
#print axioms TwoAxisHelicoid.spacer_corII31_barrier_walls_from_corII123
