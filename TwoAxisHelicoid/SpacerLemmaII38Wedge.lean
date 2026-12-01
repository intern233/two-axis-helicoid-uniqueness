import TwoAxisHelicoid.ParameterDiskMinPrincipleStrip
import TwoAxisHelicoid.SpacerCeiling

/-!
# Node H7 (Part 1): Convex polar recovery wedges and multi-sheet `cfix` §1 induction

* `spacerRecoveryWedge s θ₀`: explicit convex polar trapezoid inside `{7s/4 ≤ ‖z‖ ≤ 3s}` around
  ray `θ₀` with anchor `spacerRecoveryCenter s θ₀ = 2s e^{iθ₀}` and anchor disk radius `s/4`,
  satisfying:
  1. every `z ∈ wedge` with `‖z‖ ≤ 2s` lies in the anchor disk `closedBall center (s/4)`;
  2. every `z ∈ wedge` with `‖z‖ ≥ 2s` projects radially to `(2s/‖z‖) • z ∈ wedge ∩ closedBall center (s/4)`;
  3. `thickening (spacerRS (s/16)) wedge` has diameter `≤ 2s` around `center` (so `diamRatio = 2`);
  4. every polar point `(r, θ)` with `r ∈ [2s, 3s]` and `|θ - θ₀| ≤ 1/16` lies in `wedge`.
* `spacer_lemma_II38_multisheet_induction`: inductive cumulative separation and a-posteriori
  gradient sharpening across `N` sheets (both odd and even `N ≥ 1`, including `N = 4`), keeping
  each recovered sheet inside `spacerDeltaW = 2.1 × 10⁻⁶`.
* `spacer_lemma_II38_thmII021_specialization` (`cfix` §1.4) and
  `spacer_lemma_II38_thm03_N4_specialization` (`cfix` §1.5, even `N = 4`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology InnerProductSpace
open scoped ContDiff Topology

/-! ## Explicit convex polar recovery wedges -/

/-- Convex polar trapezoid inside `{7s/4 ≤ ‖z‖ ≤ 3s}` around the ray `θ₀`. -/
def spacerRecoveryWedge (s θ₀ : ℝ) : Set ℂ :=
  {z : ℂ | (19 / 10 : ℝ) * s ≤ (z * Complex.exp (-((θ₀ : ℂ) * I))).re ∧
    ‖z‖ ≤ 3 * s ∧
    |(z * Complex.exp (-((θ₀ : ℂ) * I))).im| ≤
      (1 / 10 : ℝ) * (z * Complex.exp (-((θ₀ : ℂ) * I))).re}

/-- Anchor point `2 s e^{i θ₀}` of `spacerRecoveryWedge s θ₀`. -/
def spacerRecoveryCenter (s θ₀ : ℝ) : ℂ :=
  ((2 * s : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I)

/-- Continuous polar angle lift on `spacerRecoveryWedge s θ₀`. -/
def spacerRecoveryAngle (θ₀ : ℝ) (z : ℂ) : ℝ :=
  θ₀ + Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I)))

theorem spacer_norm_exp_neg_mul_I (θ₀ : ℝ) :
    ‖Complex.exp (-((θ₀ : ℂ) * I))‖ = 1 := by
  rw [show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-θ₀)

theorem spacer_norm_rot (θ₀ : ℝ) (z : ℂ) :
    ‖z * Complex.exp (-((θ₀ : ℂ) * I))‖ = ‖z‖ := by
  rw [norm_mul, spacer_norm_exp_neg_mul_I, mul_one]

/-- `spacerRecoveryWedge s θ₀` is convex. -/
theorem spacerRecoveryWedge_convex (s θ₀ : ℝ) : Convex ℝ (spacerRecoveryWedge s θ₀) := by
  intro x hx y hy a b ha hb hab
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hlin : (a • x + b • y) * e = a • (x * e) + b • (y * e) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  have hre : ((a • x + b • y) * e).re = a * (x * e).re + b * (y * e).re := by
    rw [hlin, add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
  have him : ((a • x + b • y) * e).im = a * (x * e).im + b * (y * e).im := by
    rw [hlin, add_im, smul_im, smul_im, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (19 / 10 : ℝ) * s ≤ ((a • x + b • y) * e).re
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hx.1 ha
    have h2 := mul_le_mul_of_nonneg_left hy.1 hb
    have h3 : (19 / 10 : ℝ) * s = a * ((19 / 10 : ℝ) * s) + b * ((19 / 10 : ℝ) * s) := by
      calc (19 / 10 : ℝ) * s = (a + b) * ((19 / 10 : ℝ) * s) := by rw [hab, one_mul]
        _ = _ := by ring
    linarith only [h1, h2, h3]
  · calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (3 * s) + b * (3 * s) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = 3 * s := by rw [← add_mul, hab, one_mul]
  · change |((a • x + b • y) * e).im| ≤ (1 / 10 : ℝ) * ((a • x + b • y) * e).re
    rw [him, hre]
    calc |a * (x * e).im + b * (y * e).im|
        ≤ |a * (x * e).im| + |b * (y * e).im| := abs_add_le _ _
      _ = a * |(x * e).im| + b * |(y * e).im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ((1 / 10 : ℝ) * (x * e).re) + b * ((1 / 10 : ℝ) * (y * e).re) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ = (1 / 10 : ℝ) * (a * (x * e).re + b * (y * e).re) := by ring

/-- `spacerRecoveryWedge s θ₀` is bounded. -/
theorem spacerRecoveryWedge_isBounded (s θ₀ : ℝ) :
    Bornology.IsBounded (spacerRecoveryWedge s θ₀) :=
  (isBounded_closedBall (x := (0 : ℂ)) (r := 3 * s)).subset fun _ hz => by
    rw [mem_closedBall_zero_iff]
    exact hz.2.1

/-- The anchor point `2 s e^{i θ₀}` lies in `spacerRecoveryWedge s θ₀`. -/
theorem spacerRecoveryCenter_mem_wedge {s : ℝ} (hs : 0 < s) (θ₀ : ℝ) :
    spacerRecoveryCenter s θ₀ ∈ spacerRecoveryWedge s θ₀ := by
  have hprod : spacerRecoveryCenter s θ₀ * Complex.exp (-((θ₀ : ℂ) * I)) = ((2 * s : ℝ) : ℂ) := by
    unfold spacerRecoveryCenter
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod, ofReal_re]; linarith only [hs]
  · unfold spacerRecoveryCenter
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hs])]
    linarith only [hs]
  · rw [hprod, ofReal_im, ofReal_re, abs_zero]
    linarith only [hs]

/-- Every point of `spacerRecoveryWedge s θ₀` satisfies `7 s / 4 ≤ ‖z‖ ≤ 3 s` and
`(19 / 20) ‖z‖ ≤ Re(z e^{-iθ₀})`. -/
theorem spacerRecoveryWedge_norm_bounds {s θ₀ : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ spacerRecoveryWedge s θ₀) :
    7 * s / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * s ∧
      (19 / 20 : ℝ) * ‖z‖ ≤ (z * Complex.exp (-((θ₀ : ℂ) * I))).re := by
  let w := z * Complex.exp (-((θ₀ : ℂ) * I))
  have hwNorm : ‖w‖ = ‖z‖ := spacer_norm_rot θ₀ z
  have hwRePos : 0 < w.re := lt_of_lt_of_le (by linarith only [hs]) hz.1
  have hreLe : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have hnormSq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have himSq : w.im ^ 2 ≤ ((1 / 10 : ℝ) * w.re) ^ 2 := by
    rw [← sq_abs w.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hz.2.2 2
  have hcos : (19 / 20 : ℝ) * ‖w‖ ≤ w.re := by
    have hsq : ((19 / 20 : ℝ) * ‖w‖) ^ 2 ≤ w.re ^ 2 := by nlinarith only [hnormSq, himSq]
    nlinarith only [hsq, hwRePos, norm_nonneg w]
  exact ⟨by linarith only [hs, hz.1, hreLe, hwNorm], hz.2.1, by rwa [← hwNorm]⟩

/-- Polar coordinates, angle bound `|arg| ≤ 1/8`, and continuity of `spacerRecoveryAngle`
on `spacerRecoveryWedge s θ₀`. -/
theorem spacerRecoveryWedge_polar_angle {s θ₀ : ℝ} (hs : 0 < s) :
    (∀ z ∈ spacerRecoveryWedge s θ₀,
      param_disk_minp_polar (‖z‖, spacerRecoveryAngle θ₀ z) = z) ∧
    (∀ z ∈ spacerRecoveryWedge s θ₀, |spacerRecoveryAngle θ₀ z - θ₀| ≤ 1 / 8) ∧
    ContinuousOn (spacerRecoveryAngle θ₀) (spacerRecoveryWedge s θ₀) := by
  have hrePos : ∀ z ∈ spacerRecoveryWedge s θ₀,
      0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re := fun z hz =>
    lt_of_lt_of_le (by linarith only [hs]) hz.1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    let w := z * Complex.exp (-((θ₀ : ℂ) * I))
    have hwNorm : ‖w‖ = ‖z‖ := spacer_norm_rot θ₀ z
    unfold param_disk_minp_polar spacerRecoveryAngle
    dsimp only
    rw [← hwNorm, ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      mul_right_comm ((‖w‖ : ℂ)) (Complex.exp ((θ₀ : ℂ) * I)),
      show (‖w‖ : ℂ) * Complex.exp ((Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) : ℂ) * I) =
        (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) from rfl,
      Complex.norm_mul_exp_arg_mul_I w]
    change (z * Complex.exp (-((θ₀ : ℂ) * I))) * Complex.exp ((θ₀ : ℂ) * I) = z
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · intro z hz
    let w := z * Complex.exp (-((θ₀ : ℂ) * I))
    have hwPos : 0 < w.re := hrePos z hz
    have hwNe : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hwPos; exact lt_irrefl 0 hwPos
    have hwNormPos : 0 < ‖w‖ := norm_pos_iff.mpr hwNe
    have hargRange : |Complex.arg w| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwPos)
    have hsinLe : Real.sin |Complex.arg w| ≤ 1 / 10 := by
      have hsinEq : |Real.sin (Complex.arg w)| = |w.im| / ‖w‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos hwNormPos]
      have hsinAbs : Real.sin |Complex.arg w| = |Real.sin (Complex.arg w)| := by
        rcases le_total 0 (Complex.arg w) with hge | hle
        · rw [abs_of_nonneg hge,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
              (by linarith only [(abs_lt.mp hargRange).2, Real.pi_pos]))]
        · rw [abs_of_nonpos hle, Real.sin_neg,
            abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
              (by linarith only [(abs_lt.mp hargRange).1, Real.pi_pos]))]
      rw [hsinAbs, hsinEq, div_le_iff₀ hwNormPos]
      have hreLe : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have h1 : |w.im| ≤ (1 / 10 : ℝ) * w.re := hz.2.2
      linarith only [h1, hreLe]
    have hsinEighth : (1 / 10 : ℝ) < Real.sin (1 / 8) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 8)
      linarith only [h]
    have habs : |Complex.arg w| ≤ 1 / 8 := by
      by_contra hgt
      push Not at hgt
      have hmono := Real.strictMonoOn_sin
        (⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_gt_three]⟩ :
          (1 / 8 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
        (⟨by linarith only [abs_nonneg (Complex.arg w), Real.pi_pos], hargRange.le⟩)
        hgt
      linarith only [hmono, hsinEighth, hsinLe]
    unfold spacerRecoveryAngle
    simpa only [add_sub_cancel_left] using habs
  · intro z hz
    have hslit : z * Complex.exp (-((θ₀ : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hrePos z hz))
    have hrot : ContinuousAt (fun u : ℂ => u * Complex.exp (-((θ₀ : ℂ) * I))) z :=
      (continuous_id.mul continuous_const).continuousAt
    have harg : ContinuousAt (fun u : ℂ => Complex.arg (u * Complex.exp (-((θ₀ : ℂ) * I)))) z :=
      (Complex.continuousAt_arg hslit).comp (f := fun u : ℂ => u * Complex.exp (-((θ₀ : ℂ) * I))) hrot
    exact (continuousAt_const.add harg).continuousWithinAt

/-- Radial scaling preserves `spacerRecoveryAngle`. -/
theorem spacerRecoveryAngle_smul {θ₀ c : ℝ} (hc : 0 < c) (z : ℂ) :
    spacerRecoveryAngle θ₀ (c • z) = spacerRecoveryAngle θ₀ z := by
  unfold spacerRecoveryAngle
  rw [smul_mul_assoc, Complex.real_smul, Complex.arg_real_mul _ hc]

/-- Every point of `spacerRecoveryWedge s θ₀` with `‖z‖ ≤ 2 s` lies in the anchor disk
`closedBall (spacerRecoveryCenter s θ₀) (s / 4)`. -/
theorem spacerRecoveryWedge_inner_mem_init {s θ₀ : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ spacerRecoveryWedge s θ₀) (hle : ‖z‖ ≤ 2 * s) :
    z ∈ closedBall (spacerRecoveryCenter s θ₀) (s / 4) := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  let w : ℂ := z * e
  have hwNorm : ‖w‖ = ‖z‖ := spacer_norm_rot θ₀ z
  have hdistEq : dist z (spacerRecoveryCenter s θ₀) = ‖w - ((2 * s : ℝ) : ℂ)‖ := by
    rw [dist_eq_norm, ← spacer_norm_rot θ₀ (z - spacerRecoveryCenter s θ₀), sub_mul]
    have hprod : spacerRecoveryCenter s θ₀ * e = ((2 * s : ℝ) : ℂ) := by
      unfold spacerRecoveryCenter
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [hprod]
  rw [mem_closedBall, hdistEq]
  have hreGe : (19 / 10 : ℝ) * s ≤ w.re := hz.1
  have hreLe : w.re ≤ 2 * s := (Complex.re_le_norm w).trans (hwNorm.le.trans hle)
  have himLe : |w.im| ≤ (1 / 5 : ℝ) * s := by
    have h1 : |w.im| ≤ (1 / 10 : ℝ) * w.re := hz.2.2
    linarith only [h1, hreLe]
  have hsq : ‖w - ((2 * s : ℝ) : ℂ)‖ ^ 2 ≤ (s / 4) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    have himSq : w.im * w.im ≤ ((1 / 5 : ℝ) * s) ^ 2 := by
      rw [← sq, ← sq_abs w.im]
      exact pow_le_pow_left₀ (abs_nonneg _) himLe 2
    nlinarith only [hreGe, hreLe, himSq, hs]
  nlinarith only [hsq, hs, norm_nonneg (w - ((2 * s : ℝ) : ℂ))]

/-- For every `z ∈ spacerRecoveryWedge s θ₀` with `2 s ≤ ‖z‖`, its radial projection
`(2 s / ‖z‖) • z` lies in `spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4)`. -/
theorem spacerRecoveryWedge_radial_proj_mem_init {s θ₀ : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ spacerRecoveryWedge s θ₀) (hge : 2 * s ≤ ‖z‖) :
    ((2 * s / ‖z‖ : ℝ) • z) ∈
      spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ₀) (s / 4) := by
  have hzPos : 0 < ‖z‖ := by linarith only [hs, hge]
  have hcPos : 0 < 2 * s / ‖z‖ := by positivity
  set v : ℂ := (2 * s / ‖z‖ : ℝ) • z with hvdef
  have hvNorm : ‖v‖ = 2 * s := by
    rw [hvdef, norm_smul, Real.norm_of_nonneg hcPos.le, div_mul_cancel₀ _ hzPos.ne']
  have hvWedge : v ∈ spacerRecoveryWedge s θ₀ := by
    have hbounds := spacerRecoveryWedge_norm_bounds hs hz
    have hrot : v * Complex.exp (-((θ₀ : ℂ) * I)) =
        (2 * s / ‖z‖ : ℝ) • (z * Complex.exp (-((θ₀ : ℂ) * I))) := by
      rw [hvdef, smul_mul_assoc]
    have hre : (v * Complex.exp (-((θ₀ : ℂ) * I))).re =
        (2 * s / ‖z‖) * (z * Complex.exp (-((θ₀ : ℂ) * I))).re := by
      rw [hrot, smul_re, smul_eq_mul]
    have him : (v * Complex.exp (-((θ₀ : ℂ) * I))).im =
        (2 * s / ‖z‖) * (z * Complex.exp (-((θ₀ : ℂ) * I))).im := by
      rw [hrot, smul_im, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      have h1 := mul_le_mul_of_nonneg_left hbounds.2.2 hcPos.le
      have h2 : (2 * s / ‖z‖) * ((19 / 20 : ℝ) * ‖z‖) = (19 / 10 : ℝ) * s := by
        field_simp [hzPos.ne']
        ring
      linarith only [h1, h2]
    · rw [hvNorm]; linarith only [hs]
    · rw [him, hre, abs_mul, abs_of_pos hcPos]
      have h1 := mul_le_mul_of_nonneg_left hz.2.2 hcPos.le
      linarith only [h1]
  exact ⟨hvWedge, spacerRecoveryWedge_inner_mem_init hs hvWedge hvNorm.le⟩

/-- Dimensionless diameter bound `‖k₀ - w‖ ≤ 2 s` on `thickening (spacerRS (s / 16)) (wedge)`. -/
theorem spacerRecoveryWedge_diam {s θ₀ : ℝ} (hs : 0 < s) :
    ∀ w ∈ thickening (spacerRS (s / 16)) (spacerRecoveryWedge s θ₀),
      ‖spacerRecoveryCenter s θ₀ - w‖ ≤ 2 * s := by
  intro w hw
  obtain ⟨z, hz, hdwz⟩ := mem_thickening_iff.mp hw
  have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hrSmall : spacerRS (s / 16) ≤ s / 2 := by
    unfold spacerRS spacerRho
    have h1 : s / 16 / universalStableCurvatureConstant ≤ s / 16 :=
      div_le_self (by positivity) hCS
    linarith only [h1, hs]
  have hzk : ‖spacerRecoveryCenter s θ₀ - z‖ ≤ (3 / 2 : ℝ) * s := by
    let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
    let u : ℂ := z * e
    have huNorm : ‖u‖ = ‖z‖ := spacer_norm_rot θ₀ z
    have hEq : ‖spacerRecoveryCenter s θ₀ - z‖ = ‖((2 * s : ℝ) : ℂ) - u‖ := by
      rw [← spacer_norm_rot θ₀ (spacerRecoveryCenter s θ₀ - z), sub_mul]
      have hprod : spacerRecoveryCenter s θ₀ * e = ((2 * s : ℝ) : ℂ) := by
        unfold spacerRecoveryCenter
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [hprod]
    rw [hEq]
    have hreGe : (19 / 10 : ℝ) * s ≤ u.re := hz.1
    have hreLe : u.re ≤ 3 * s := (Complex.re_le_norm u).trans (huNorm.le.trans hz.2.1)
    have himLe : |u.im| ≤ (3 / 10 : ℝ) * s := by
      have h1 : |u.im| ≤ (1 / 10 : ℝ) * u.re := hz.2.2
      linarith only [h1, hreLe]
    have hsq : ‖((2 * s : ℝ) : ℂ) - u‖ ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, neg_mul_neg]
      have himSq : u.im * u.im ≤ ((3 / 10 : ℝ) * s) ^ 2 := by
        rw [← sq, ← sq_abs u.im]
        exact pow_le_pow_left₀ (abs_nonneg _) himLe 2
      nlinarith only [hreGe, hreLe, himSq, hs]
    nlinarith only [hsq, hs, norm_nonneg (((2 * s : ℝ) : ℂ) - u)]
  have htri : ‖spacerRecoveryCenter s θ₀ - w‖ ≤
      ‖spacerRecoveryCenter s θ₀ - z‖ + ‖z - w‖ :=
    norm_sub_le_norm_sub_add_norm_sub (spacerRecoveryCenter s θ₀) z w
  rw [dist_eq_norm, norm_sub_rev] at hdwz
  linarith only [htri, hzk, hdwz, hrSmall]

/-- Any polar point `(r, θ)` with `r ∈ [2s, 3s]` and `|θ - θ₀| ≤ 1 / 16` lies in
`spacerRecoveryWedge s θ₀`, and its lifted angle equals `θ`. -/
theorem spacerRecoveryWedge_contains_arc {s θ₀ r θ : ℝ} (hs : 0 < s)
    (hr1 : 2 * s ≤ r) (hr2 : r ≤ 3 * s) (hθ : |θ - θ₀| ≤ 1 / 16) :
    param_disk_minp_polar (r, θ) ∈ spacerRecoveryWedge s θ₀ ∧
      spacerRecoveryAngle θ₀ (param_disk_minp_polar (r, θ)) = θ := by
  have hrPos : 0 < r := by linarith only [hs, hr1]
  have hrot : param_disk_minp_polar (r, θ) * Complex.exp (-((θ₀ : ℂ) * I)) =
      (r : ℂ) * Complex.exp (((θ - θ₀ : ℝ) : ℂ) * I) := by
    unfold param_disk_minp_polar
    dsimp only
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (param_disk_minp_polar (r, θ) * Complex.exp (-((θ₀ : ℂ) * I))).re =
      r * Real.cos (θ - θ₀) := by
    rw [hrot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have him : (param_disk_minp_polar (r, θ) * Complex.exp (-((θ₀ : ℂ) * I))).im =
      r * Real.sin (θ - θ₀) := by
    rw [hrot, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hcos : (19 / 20 : ℝ) ≤ Real.cos (θ - θ₀) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - θ₀)
    have hsq : (θ - θ₀) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith only [h1, hsq]
  have hsin : |Real.sin (θ - θ₀)| ≤ 1 / 16 :=
    (Real.abs_sin_le_abs).trans hθ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hre]; nlinarith only [hr1, hcos, hs]
  · unfold param_disk_minp_polar
    dsimp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrPos.le]
    exact hr2
  · rw [him, hre, abs_mul, abs_of_pos hrPos]
    nlinarith only [hrPos, hcos, hsin]
  · unfold spacerRecoveryAngle
    have hpi : θ - θ₀ ∈ Ioc (-Real.pi) Real.pi := by
      obtain ⟨h1, h2⟩ := abs_le.mp hθ
      exact ⟨by linarith only [h1, Real.pi_gt_three], by linarith only [h2, Real.pi_gt_three]⟩
    rw [hrot, Complex.arg_real_mul _ hrPos, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hpi]
    ring

/-! ## Multi-sheet Lemma II.3.8-R1 induction & `cfix` §1 specializations -/

/-- Monotonicity of the cumulative ceiling bound across sheets `j ≤ N`:
`(j : ℝ) * C_ceil^(j * p) ≤ spacerC3 N p C_ceil`. -/
theorem spacer_multisheet_cumulative_factor_le {j N p : ℕ} {C_ceil : ℝ}
    (hj : j ≤ N) (hC : 1 ≤ C_ceil) :
    (j : ℝ) * C_ceil ^ (j * p) ≤ spacerC3 N p C_ceil := by
  unfold spacerC3
  have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
  have hpow : C_ceil ^ (j * p) ≤ C_ceil ^ (N * p) :=
    pow_le_pow_right₀ hC (Nat.mul_le_mul_right p hj)
  have hpow0 : 0 ≤ C_ceil ^ (j * p) := pow_nonneg (by linarith only [hC]) _
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc (j : ℝ) * C_ceil ^ (j * p)
      ≤ (N : ℝ) * C_ceil ^ (j * p) := mul_le_mul_of_nonneg_right hjN hpow0
    _ ≤ (N : ℝ) * C_ceil ^ (N * p) := mul_le_mul_of_nonneg_left hpow hN0

/-- **Multi-sheet Lemma II.3.8-R1 inductive sharpening theorem (`cfix` §1.2–§1.3).** -/
theorem spacer_lemma_II38_multisheet_induction
    {N p : ℕ} (hN : 1 ≤ N) {C_ceil s τ_known δ₃ : ℝ}
    (hC : 1 ≤ C_ceil) (hs : 0 < s) (hδ0 : 0 ≤ δ₃)
    (hδ : δ₃ ≤ spacerDelta2 (spacerC3 N p C_ceil))
    {U : Set ℂ} {x : ℂ} (subU : ball x (s / 5) ⊆ U)
    {u : ℕ → ℂ → ℝ}
    (smooth : ∀ j ≤ N, ∀ y ∈ U, ContDiffAt ℝ ∞ (u j) y)
    (minimal : ∀ j ≤ N, ∀ y ∈ U, MinimalGraphEquation (u j) y)
    (grad : ∀ j ≤ N, ∀ y ∈ U, fderiv ℝ (u j) y 1 ^ 2 + fderiv ℝ (u j) y Complex.I ^ 2 ≤ 1 / 4)
    (baseSlope : ∀ d : ℂ, |fderiv ℝ (u 0) x d| ≤ τ_known * ‖d‖)
    (stepGap : ∀ j < N, ∀ y ∈ closedBall x (s / 10),
      0 < u (j + 1) y - u j y ∧ u (j + 1) y - u j y ≤ C_ceil ^ ((j + 1) * p) * (δ₃ * s)) :
    let C₃ := spacerC3 N p C_ceil
    (∀ j ≤ N, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ C₃ * δ₃ * s ∧ C₃ * δ₃ * s ≤ spacerW0Star (s / 16)) ∧
    (∀ j ≤ N, ∀ d : ℂ,
      |fderiv ℝ (u j) x d| ≤ (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * δ₃)) * ‖d‖) ∧
    (τ_known ≤ 1 / 10 ^ 6 → ∀ j ≤ N, ∀ d : ℂ,
      |fderiv ℝ (u j) x d| ≤ spacerDeltaW * ‖d‖) := by
  intro C₃
  have hC₃pos : 0 < C₃ := spacerC3_pos hN hC
  have hwStar : C₃ * δ₃ * s ≤ spacerW0Star (s / 16) :=
    spacer_delta2_recovery_gap_le_w0Star hC₃pos hs hδ
  have hcum : ∀ j ≤ N, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ (j : ℝ) * C_ceil ^ (j * p) * (δ₃ * s) := by
    intro j hj
    induction j with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      have hkN : k < N := hj
      have ⟨hlowK, hhighK⟩ := ih hkN.le y hy
      have ⟨hstepPos, hstepLe⟩ := stepGap k hkN y hy
      have hpowMono : C_ceil ^ (k * p) ≤ C_ceil ^ ((k + 1) * p) :=
        pow_le_pow_right₀ hC (Nat.mul_le_mul_right p (Nat.le_succ k))
      have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsum : u (k + 1) y - u 0 y = (u (k + 1) y - u k y) + (u k y - u 0 y) := by ring
      refine ⟨by linarith only [hlowK, hstepPos, hsum], ?_⟩
      rw [hsum]
      calc (u (k + 1) y - u k y) + (u k y - u 0 y)
          ≤ C_ceil ^ ((k + 1) * p) * (δ₃ * s) + (k : ℝ) * C_ceil ^ (k * p) * (δ₃ * s) :=
            add_le_add hstepLe hhighK
        _ ≤ C_ceil ^ ((k + 1) * p) * (δ₃ * s) + (k : ℝ) * C_ceil ^ ((k + 1) * p) * (δ₃ * s) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) * C_ceil ^ ((k + 1) * p) * (δ₃ * s) := by
            push_cast; ring
  have hgap : ∀ j ≤ N, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ C₃ * δ₃ * s ∧ C₃ * δ₃ * s ≤ spacerW0Star (s / 16) := by
    intro j hj y hy
    have ⟨hlow, hhigh⟩ := hcum j hj y hy
    have hfac := spacer_multisheet_cumulative_factor_le (p := p) hj hC
    have hle : (j : ℝ) * C_ceil ^ (j * p) * (δ₃ * s) ≤ C₃ * δ₃ * s := by
      have h1 := mul_le_mul_of_nonneg_right hfac (mul_nonneg hδ0 hs.le)
      linarith only [h1]
    exact ⟨hlow, hhigh.trans hle, hwStar⟩
  have hCSge1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hwSmall39 : C₃ * δ₃ * s ≤ (39 / 10 ^ 32 : ℝ) * s := by
    have h1 : δ₃ ≤ (39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant) :=
      hδ.trans (min_le_right _ _)
    have hCSpos : 0 < universalStableCurvatureConstant := by linarith only [hCSge1]
    have h2 : C₃ * δ₃ ≤ (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
      calc C₃ * δ₃ ≤ C₃ * ((39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant)) :=
            mul_le_mul_of_nonneg_left h1 hC₃pos.le
        _ = (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
            field_simp [hC₃pos.ne', hCSpos.ne']
    have h3 : (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤ 39 / 10 ^ 32 :=
      div_le_self (by norm_num) hCSge1
    exact mul_le_mul_of_nonneg_right (h2.trans h3) hs.le
  have hsharp : ∀ j ≤ N, ∀ d : ℂ,
      |fderiv ℝ (u j) x d| ≤ (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * δ₃)) * ‖d‖ := by
    intro j hj d
    have hclose : ∀ y ∈ closedBall x (s / 10), |u j y - u 0 y| ≤ C₃ * δ₃ * s := by
      intro y hy
      have ⟨hlow, hhigh, _⟩ := hgap j hj y hy
      rw [abs_of_nonneg hlow]
      exact hhigh
    have hspec := spacer_aposteriori_slope_sharpening hs (by positivity : 0 ≤ C₃ * δ₃ * s)
      (hwSmall39.trans (by linarith only [hs])) subU (smooth 0 (Nat.zero_le N)) (smooth j hj)
      (minimal 0 (Nat.zero_le N)) (minimal j hj) (grad 0 (Nat.zero_le N)) (grad j hj)
      baseSlope hclose d
    have hcancel : 10 * (7 * 3072) * (C₃ * δ₃ * s) / s = 10 * (7 * 3072) * C₃ * δ₃ := by
      field_simp [hs.ne']
    rwa [hcancel] at hspec
  refine ⟨hgap, hsharp, fun hτ j hj d => ?_⟩
  have hbud := spacer_aposteriori_within_known_budget hs hτ hwSmall39
  have hcancel : 10 * (7 * 3072) * (C₃ * δ₃ * s) / s = 10 * (7 * 3072) * C₃ * δ₃ := by
    field_simp [hs.ne']
  rw [hcancel] at hbud
  exact (hsharp j hj d).trans (mul_le_mul_of_nonneg_right hbud (norm_nonneg d))

/-- **Theorem II.0.21-R1 specialization of Lemma II.3.8-R1 (`cfix` §1.4).** -/
theorem spacer_lemma_II38_thmII021_specialization
    {N p : ℕ} (hN : 1 ≤ N) {C_ceil s τ₀ ε : ℝ}
    (hC : 1 ≤ C_ceil) (hs : 0 < s) (hτ₀ : 0 < τ₀) (hε0 : 0 ≤ ε)
    (heps5 : ε < spacerDelta2 (spacerC3 N p C_ceil) / (4 * Real.pi * Real.sqrt 2))
    (heps8 : ε < τ₀ ^ 2 / (62000000 * spacerC3 N p C_ceil))
    {U : Set ℂ} {x : ℂ} (subU : ball x (s / 5) ⊆ U)
    {u : ℕ → ℂ → ℝ}
    (smooth : ∀ j ≤ N, ∀ y ∈ U, ContDiffAt ℝ ∞ (u j) y)
    (minimal : ∀ j ≤ N, ∀ y ∈ U, MinimalGraphEquation (u j) y)
    (grad : ∀ j ≤ N, ∀ y ∈ U, fderiv ℝ (u j) y 1 ^ 2 + fderiv ℝ (u j) y Complex.I ^ 2 ≤ 1 / 4)
    (baseSlope : ∀ d : ℂ, |fderiv ℝ (u 0) x d| ≤ τ₀ * ‖d‖)
    (stepGap : ∀ j < N, ∀ y ∈ closedBall x (s / 10),
      0 < u (j + 1) y - u j y ∧
        u (j + 1) y - u j y ≤ C_ceil ^ ((j + 1) * p) * (4 * Real.pi * Real.sqrt 2 * ε * s)) :
    (∀ j ≤ N, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ spacerW0Star (s / 16)) ∧
    (∀ j ≤ N, ∀ d : ℂ, |fderiv ℝ (u j) x d| ≤ (2 * τ₀) * ‖d‖) := by
  set C₃ := spacerC3 N p C_ceil
  have hC₃pos : 0 < C₃ := spacerC3_pos hN hC
  have hfac : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
  have hδ : 4 * Real.pi * Real.sqrt 2 * ε ≤ spacerDelta2 C₃ := by
    have h1 := (lt_div_iff₀ hfac).mp heps5
    linarith only [h1]
  have ⟨hgap, hsharp, _⟩ := spacer_lemma_II38_multisheet_induction hN hC hs
    (by positivity) hδ subU smooth minimal grad baseSlope stepGap
  have hlt := spacer_cfix_eps8_sharpening hC₃pos hτ₀ hε0 heps8
  refine ⟨fun j hj y hy => ⟨(hgap j hj y hy).1, (hgap j hj y hy).2.1.trans (hgap j hj y hy).2.2⟩,
    fun j hj d => ?_⟩
  have h1 := hsharp j hj d
  have h2 : τ₀ + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * ε)) ≤ 2 * τ₀ := by
    linarith only [hlt]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg d))

/-- **Theorem 0.3 specialization of Lemma II.3.8-R1 (`cfix` §1.5, even `N = 4`).** -/
theorem spacer_lemma_II38_thm03_N4_specialization
    {p : ℕ} {C_ceil s τ₁ : ℝ}
    (hC : 1 ≤ C_ceil) (hs : 0 < s) (hτ₁ : 0 < τ₁)
    {U : Set ℂ} {x : ℂ} (subU : ball x (s / 5) ⊆ U)
    {u : ℕ → ℂ → ℝ}
    (smooth : ∀ j ≤ 4, ∀ y ∈ U, ContDiffAt ℝ ∞ (u j) y)
    (minimal : ∀ j ≤ 4, ∀ y ∈ U, MinimalGraphEquation (u j) y)
    (grad : ∀ j ≤ 4, ∀ y ∈ U, fderiv ℝ (u j) y 1 ^ 2 + fderiv ℝ (u j) y Complex.I ^ 2 ≤ 1 / 4)
    (baseSlope : ∀ d : ℂ,
      |fderiv ℝ (u 0) x d| ≤ spacerTau2 (spacerC3 4 p C_ceil) τ₁ * ‖d‖)
    (stepGap : ∀ j < 4, ∀ y ∈ closedBall x (s / 10),
      0 < u (j + 1) y - u j y ∧
        u (j + 1) y - u j y ≤
          C_ceil ^ ((j + 1) * p) * (8 * spacerTau2 (spacerC3 4 p C_ceil) τ₁ * s)) :
    (∀ j ≤ 4, ∀ y ∈ closedBall x (s / 10),
      0 ≤ u j y - u 0 y ∧ u j y - u 0 y ≤ spacerW0Star (s / 16)) ∧
    (∀ j ≤ 4, ∀ d : ℂ, |fderiv ℝ (u j) x d| ≤ τ₁ * ‖d‖) := by
  set C₃ := spacerC3 4 p C_ceil
  set τ₂ := spacerTau2 C₃ τ₁
  have hC₃ge1 : 1 ≤ C₃ := spacerC3_ge_one (by norm_num) hC
  have hC₃pos : 0 < C₃ := lt_of_lt_of_le one_pos hC₃ge1
  have hτ₂pos : 0 < τ₂ := spacerTau2_pos hC₃pos hτ₁
  have hδ : 8 * τ₂ ≤ spacerDelta2 C₃ := by
    have hle : τ₂ ≤ spacerDelta2 C₃ / 8 := min_le_left _ _
    linarith only [hle]
  have ⟨hgap, hsharp, _⟩ := spacer_lemma_II38_multisheet_induction (N := 4) (p := p) (by norm_num)
    hC hs (by positivity) hδ subU smooth minimal grad baseSlope stepGap
  have hleTau1 := spacer_tau2_sharpening_le_tau1 hC₃ge1 hτ₁
  refine ⟨fun j hj y hy => ⟨(hgap j hj y hy).1, (hgap j hj y hy).2.1.trans (hgap j hj y hy).2.2⟩,
    fun j hj d => (hsharp j hj d).trans (mul_le_mul_of_nonneg_right hleTau1 (norm_nonneg d))⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacerRecoveryWedge_convex
#print axioms TwoAxisHelicoid.spacerRecoveryWedge_polar_angle
#print axioms TwoAxisHelicoid.spacerRecoveryWedge_inner_mem_init
#print axioms TwoAxisHelicoid.spacerRecoveryWedge_radial_proj_mem_init
#print axioms TwoAxisHelicoid.spacerRecoveryWedge_diam
#print axioms TwoAxisHelicoid.spacerRecoveryWedge_contains_arc
#print axioms TwoAxisHelicoid.spacer_lemma_II38_multisheet_induction
#print axioms TwoAxisHelicoid.spacer_lemma_II38_thmII021_specialization
#print axioms TwoAxisHelicoid.spacer_lemma_II38_thm03_N4_specialization
