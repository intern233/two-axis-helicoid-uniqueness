import TwoAxisHelicoid.TubeOssermanVSlitChart

/-!
# Piecewise rigid rotation and curved-arc V-slit competitor

Given a globally metric-Lipschitz map `U₀ : ℂ → M` with curved double-point arcs
`U₀ (s e^{i θt(s)}) = U₀ (wrot s e^{i θt(s)})` for `s ∈ [0, t₂]`, where `θt` is continuous on
`[0, ∞)` with `θt(s) = 0` for `s ≥ t₂` and `|θt(s)| < min (α / 4) ((2π - α) / 4)`
(`wrot = e^{i α}`, `0 < α < 2π`):

* `vslitRotScale α t₂ w = t₂ * vslitChartSector α w` and its inverse `vslitRotScaleInv α t₂`
  map the symmetric slit `[-1, 1]` bi-Lipschitzly onto the straight V-slit at angles `0` and `α`
  of length `t₂`.
* `vslitRotWUp` (on `{Im ≥ 0}`) and `vslitRotWDn` (on `{Im ≤ 0}`) apply the piecewise rigid
  rotations `id`, `wrot • ·`, `wrot⁻¹ • ·` on the thin crescents between the straight V-slit and the
  curved arcs. Each is metric-Lipschitz on its closed half-plane (by closed-cover gluing over
  3 closed pieces, without differentiating `θt`), agrees with `U₀ ∘ vslitRotScale α t₂` for
  `‖w‖ ≥ 1`, and satisfies the symmetric fold condition `W(x) = W(-x)` on `[0, 1]`.
* `vslitRotComp = vslitChartHalfGlue vslitRotWUp vslitRotWDn` is globally metric-Lipschitz on
  `ℂ`, agrees with `U₀ ∘ vslitRotScale α t₂` for `‖s‖ ≥ 3`, maps `closedBall 0 3` into
  `U₀ '' closedBall 0 (3 * t₂)`, and has the **exact same area** on `closedBall 0 3` as
  `U₀ ∘ vslitRotScale α t₂` (by trading the four open crescent regions pairwise via `wrot` and `wrot⁻¹`,
  given that the curved arc has volume zero).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

/-! ### Extended angle and scaled sector chart -/

/-- Shifted angle function extended by `0` beyond `t₂`. -/
def vslitRotTheta (θ : ℝ → ℝ) (t₂ s : ℝ) : ℝ :=
  if s ≤ t₂ then θ s - θ t₂ else 0

theorem vslit_rot_theta_of_le (θ : ℝ → ℝ) {t₂ s : ℝ} (hs : s ≤ t₂) :
    vslitRotTheta θ t₂ s = θ s - θ t₂ := ite_eq_left hs

theorem vslit_rot_theta_of_ge (θ : ℝ → ℝ) {t₂ s : ℝ} (hs : t₂ ≤ s) :
    vslitRotTheta θ t₂ s = 0 := by
  unfold vslitRotTheta
  split_ifs with h
  · rw [le_antisymm h hs, sub_self]
  · rfl

theorem vslit_rot_theta_continuousOn {θ : ℝ → ℝ} {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hθ : ContinuousOn θ (Icc 0 t₂)) : ContinuousOn (vslitRotTheta θ t₂) (Ici 0) := by
  intro s hs
  rcases lt_trichotomy s t₂ with hlt | rfl | hgt
  · have hmem : Icc 0 t₂ ∈ 𝓝[Ici (0 : ℝ)] s := by
      rw [mem_nhdsWithin]
      exact ⟨Iio t₂, isOpen_Iio, hlt, fun x hx => ⟨hx.2, hx.1.le⟩⟩
    have hc : ContinuousWithinAt (fun x => θ x - θ t₂) (Icc 0 t₂) s :=
      (hθ s ⟨hs, hlt.le⟩).sub continuousWithinAt_const
    exact (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun x hx => vslit_rot_theta_of_le θ hx.2)
      (vslit_rot_theta_of_le θ hlt.le)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc := Metric.continuousWithinAt_iff.mp (hθ s ⟨ht₂.le, le_rfl⟩) ε hε
    obtain ⟨δ, δpos, hδ⟩ := hc
    refine ⟨δ, δpos, fun x hx hdist => ?_⟩
    rw [vslit_rot_theta_of_ge θ le_rfl]
    by_cases hxt : x ≤ s
    · rw [vslit_rot_theta_of_le θ hxt, Real.dist_eq, sub_zero]
      have := hδ ⟨hx, hxt⟩ hdist
      rwa [Real.dist_eq] at this
    · rw [vslit_rot_theta_of_ge θ (le_of_not_ge hxt), dist_self]
      exact hε
  · have hmem : Ioi t₂ ∈ 𝓝[Ici (0 : ℝ)] s :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (vslit_rot_theta_of_ge θ hgt.le)
    filter_upwards [hmem] with x hx
    exact vslit_rot_theta_of_ge θ (le_of_lt hx)

/-- Scaled sector homeomorphism `w ↦ t₂ * vslitChartSector α w`. -/
def vslitRotScale (α t₂ : ℝ) (w : ℂ) : ℂ := (t₂ : ℂ) * vslitChartSector α w

/-- Inverse scaled sector homeomorphism `z ↦ vslitChartSectorInv α (z / t₂)`. -/
def vslitRotScaleInv (α t₂ : ℝ) (z : ℂ) : ℂ := vslitChartSectorInv α (z / (t₂ : ℂ))

theorem vslit_rot_scale_zero (α t₂ : ℝ) : vslitRotScale α t₂ 0 = 0 := by
  simp [vslitRotScale, vslit_chart_sector_zero]

theorem vslit_rot_scale_norm (α : ℝ) {t₂ : ℝ} (ht₂ : 0 ≤ t₂) (w : ℂ) :
    ‖vslitRotScale α t₂ w‖ = t₂ * ‖w‖ := by
  rw [vslitRotScale, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₂, vslit_chart_sector_norm]

theorem vslit_rot_scaleInv_norm (α : ℝ) {t₂ : ℝ} (ht₂ : 0 ≤ t₂) (z : ℂ) :
    ‖vslitRotScaleInv α t₂ z‖ = ‖z‖ / t₂ := by
  rw [vslitRotScaleInv, vslit_chart_sector_inv_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ht₂]

theorem vslit_rot_scale_left_inv {α t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi)
    (ht₂ : 0 < t₂) (w : ℂ) : vslitRotScaleInv α t₂ (vslitRotScale α t₂ w) = w := by
  have htC : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂.ne'
  rw [vslitRotScaleInv, vslitRotScale, mul_div_cancel_left₀ _ htC]
  exact vslit_chart_sector_left_inv hα0 hα2 w

theorem vslit_rot_scale_right_inv {α t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi)
    (ht₂ : 0 < t₂) (z : ℂ) : vslitRotScale α t₂ (vslitRotScaleInv α t₂ z) = z := by
  have htC : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂.ne'
  rw [vslitRotScale, vslitRotScaleInv, vslit_chart_sector_right_inv hα0 hα2, mul_div_cancel₀ _ htC]

theorem vslit_rot_scale_lipschitz {α t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi)
    (ht₂ : 0 < t₂) : ∃ K : ℝ≥0, LipschitzWith K (vslitRotScale α t₂) := by
  obtain ⟨Ks, hKs⟩ := vslit_chart_sector_lipschitz hα0 hα2
  refine ⟨Real.toNNReal t₂ * Ks, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, vslitRotScale, vslitRotScale, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ht₂.le, NNReal.coe_mul, Real.coe_toNNReal _ ht₂.le,
    mul_assoc]
  have h := hKs.dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h
  exact mul_le_mul_of_nonneg_left h ht₂.le

theorem vslit_rot_scaleInv_lipschitz {α t₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi)
    (ht₂ : 0 < t₂) : ∃ K : ℝ≥0, LipschitzWith K (vslitRotScaleInv α t₂) := by
  obtain ⟨Ki, hKi⟩ := vslit_chart_sector_inv_lipschitz hα0 hα2
  refine ⟨Ki * Real.toNNReal t₂⁻¹, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, vslitRotScaleInv, vslitRotScaleInv, NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr ht₂.le)]
  have h := hKi.dist_le_mul (a / (t₂ : ℂ)) (b / (t₂ : ℂ))
  rw [dist_eq_norm, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ht₂.le, div_eq_mul_inv (‖a - b‖) t₂] at h
  linarith [show (Ki : ℝ) * (‖a - b‖ * t₂⁻¹) = (Ki : ℝ) * t₂⁻¹ * ‖a - b‖ by ring]

/-! ### Continuous crescent boundary functions and piecewise rigid rotations -/

/-- Continuous signed function separating the upper crescents from the middle of `{Im ≥ 0}`. -/
def vslitRotGUp (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) : ℝ :=
  (w * exp (-(((Real.pi / α * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))).im

/-- Continuous signed function separating the lower crescents from the middle of `{Im ≤ 0}`. -/
def vslitRotGDn (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) : ℝ :=
  (w * exp (-(((Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))).im

theorem vslit_rot_gUp_continuous {α t₂ : ℝ} {θt : ℝ → ℝ} (ht₂ : 0 ≤ t₂)
    (hθ : ContinuousOn θt (Ici 0)) : Continuous (vslitRotGUp α θt t₂) := by
  unfold vslitRotGUp
  have hrad : Continuous (fun w : ℂ => t₂ * ‖w‖) := continuous_const.mul continuous_norm
  have hθc : Continuous (fun w : ℂ => θt (t₂ * ‖w‖)) :=
    hθ.comp_continuous hrad (fun w => mul_nonneg ht₂ (norm_nonneg w))
  have hangle : Continuous (fun w : ℂ => -(((Real.pi / α * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul hθc)).mul continuous_const).neg
  exact Complex.continuous_im.comp (continuous_id.mul (Complex.continuous_exp.comp hangle))

theorem vslit_rot_gDn_continuous {α t₂ : ℝ} {θt : ℝ → ℝ} (ht₂ : 0 ≤ t₂)
    (hθ : ContinuousOn θt (Ici 0)) : Continuous (vslitRotGDn α θt t₂) := by
  unfold vslitRotGDn
  have hrad : Continuous (fun w : ℂ => t₂ * ‖w‖) := continuous_const.mul continuous_norm
  have hθc : Continuous (fun w : ℂ => θt (t₂ * ‖w‖)) :=
    hθ.comp_continuous hrad (fun w => mul_nonneg ht₂ (norm_nonneg w))
  have hangle : Continuous (fun w : ℂ =>
      -(((Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul hθc)).mul continuous_const).neg
  exact Complex.continuous_im.comp (continuous_id.mul (Complex.continuous_exp.comp hangle))

theorem vslit_rot_gUp_polar (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) :
    vslitRotGUp α θt t₂ w = ‖w‖ * Real.sin (Complex.arg w - Real.pi / α * θt (t₂ * ‖w‖)) := by
  unfold vslitRotGUp
  have e : w * exp (-(((Real.pi / α * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) =
      (‖w‖ : ℂ) * exp (((Complex.arg w - Real.pi / α * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I) := by
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem vslit_rot_gDn_polar (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) :
    vslitRotGDn α θt t₂ w =
      ‖w‖ * Real.sin (Complex.arg w - Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖)) := by
  unfold vslitRotGDn
  have e : w * exp (-(((Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) =
      (‖w‖ : ℂ) * exp (((Complex.arg w - Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I) := by
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Upper half-plane map with piecewise rigid rotations on the inner crescents. -/
def vslitRotWUp {M : Type*} (U₀ : ℂ → M) (wrot : ℂ) (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) : M :=
  if ‖w‖ ≤ 1 ∧ vslitRotGUp α θt t₂ w < 0 then
    if 0 ≤ w.re then U₀ (wrot * vslitRotScale α t₂ w)
    else U₀ (wrot⁻¹ * vslitRotScale α t₂ w)
  else U₀ (vslitRotScale α t₂ w)

/-- Lower half-plane map with piecewise rigid rotations on the outer crescents. -/
def vslitRotWDn {M : Type*} (U₀ : ℂ → M) (wrot : ℂ) (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (w : ℂ) : M :=
  if ‖w‖ ≤ 1 ∧ 0 < vslitRotGDn α θt t₂ w then
    if 0 ≤ w.re then U₀ (wrot * vslitRotScale α t₂ w)
    else U₀ (wrot⁻¹ * vslitRotScale α t₂ w)
  else U₀ (vslitRotScale α t₂ w)

/-- The complete V-slit competitor in the symmetric `s`-plane. -/
def vslitRotComp {M : Type*} (U₀ : ℂ → M) (wrot : ℂ) (α : ℝ) (θt : ℝ → ℝ) (t₂ : ℝ) (s : ℂ) : M :=
  vslitChartHalfGlue (vslitRotWUp U₀ wrot α θt t₂) (vslitRotWDn U₀ wrot α θt t₂) s

/-! ### Sign analysis on the crescents -/

section CrescentSigns

variable {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}

/-- Helper: `sin y = 0` on `(-π, π)` implies `y = 0`. -/
theorem vslit_rot_sin_eq_zero_of_abs_lt_pi {y : ℝ} (hy : |y| < Real.pi) (hsin : Real.sin y = 0) :
    y = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have h1 : (k : ℝ) < 1 := by
    by_contra hge
    have hge' : (1 : ℝ) ≤ k := not_lt.mp hge
    have : 1 * Real.pi ≤ k * Real.pi := mul_le_mul_of_nonneg_right hge' Real.pi_pos.le
    linarith [(abs_lt.mp hy).2]
  have h2 : (-1 : ℝ) < k := by
    by_contra hle
    have hle' : (k : ℝ) ≤ -1 := not_lt.mp hle
    have : k * Real.pi ≤ (-1) * Real.pi := mul_le_mul_of_nonneg_right hle' Real.pi_pos.le
    linarith [(abs_lt.mp hy).1]
  have hk0 : k = 0 := by
    have a : k < 1 := by exact_mod_cast h1
    have b : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hk.symm

/-- Helper: `sin y = 0` on `(0, 2π)` implies `y = π`. -/
theorem vslit_rot_sin_eq_zero_of_Ioo_two_pi {y : ℝ} (h0 : 0 < y) (h2 : y < 2 * Real.pi)
    (hsin : Real.sin y = 0) : y = Real.pi := by
  have h := vslit_rot_sin_eq_zero_of_abs_lt_pi (y := y - Real.pi)
    (abs_lt.mpr ⟨by linarith, by linarith⟩) (by rw [Real.sin_sub_pi, hsin, neg_zero])
  linarith

/-- Helper: `sin y = 0` on `(-2π, 0)` implies `y = -π`. -/
theorem vslit_rot_sin_eq_zero_of_Ioo_neg_two_pi {y : ℝ} (h0 : -2 * Real.pi < y) (h2 : y < 0)
    (hsin : Real.sin y = 0) : y = -Real.pi := by
  have h := vslit_rot_sin_eq_zero_of_abs_lt_pi (y := y + Real.pi)
    (abs_lt.mpr ⟨by linarith, by linarith⟩) (by rw [Real.sin_add_pi, hsin, neg_zero])
  linarith

theorem vslit_rot_div_mul_div_four {a : ℝ} (ha : a ≠ 0) :
    Real.pi / a * (a / 4) = Real.pi / 4 :=
  div_mul_div_cancel₀ ha

theorem vslit_rot_div_mul_inv_div {a b x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b * (b / a * x) = x := by
  rw [← mul_assoc, div_mul_div_cancel₀ hb, div_self ha, one_mul]

theorem vslit_rot_div_mul_neg_pi_add {a x : ℝ} (ha : a ≠ 0) :
    a / Real.pi * (-Real.pi + Real.pi / a * x) = -a + x := by
  rw [mul_add, mul_neg, div_mul_cancel₀ _ Real.pi_ne_zero,
    vslit_rot_div_mul_inv_div ha Real.pi_ne_zero]

theorem vslit_rot_div_mul_pi_add {a x : ℝ} (ha : a ≠ 0) :
    a / Real.pi * (Real.pi + Real.pi / a * x) = a + x := by
  rw [mul_add, div_mul_cancel₀ _ Real.pi_ne_zero,
    vslit_rot_div_mul_inv_div ha Real.pi_ne_zero]

/-- Characterization of `vslitRotGUp = 0` on `{0 ≤ Im w, ‖w‖ ≤ 1, w ≠ 0}`. -/
theorem vslit_rot_gUp_zero_iff (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {w : ℂ} (hw0 : w ≠ 0) (him : 0 ≤ w.im) (hg : vslitRotGUp α θt t₂ w = 0) :
    (0 < w.re ∧ vslitRotScale α t₂ w = (t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) ∨
    (w.re < 0 ∧ vslitRotScale α t₂ w = wrot * ((t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))) := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hs0 : 0 ≤ t₂ * ‖w‖ := mul_nonneg ht₂.le hnw.le
  set β : ℝ := Real.pi / α * θt (t₂ * ‖w‖) with hβ
  have hβb : |β| < Real.pi / 4 := by
    have h1 := (hsmall _ hs0).trans_le (min_le_left _ _)
    rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
    have h2 : Real.pi / α * |θt (t₂ * ‖w‖)| < Real.pi / α * (α / 4) :=
      mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
    rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
  rw [vslit_rot_gUp_polar] at hg
  have hsin : Real.sin (Complex.arg w - β) = 0 := (mul_eq_zero.mp hg).resolve_left hnw.ne'
  have harg0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
  have hargpi : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  rcases lt_trichotomy w.re 0 with hre | hre | hre
  · right
    have harg_gt : Real.pi / 2 < Complex.arg w := by
      by_contra hle
      have hle' : Complex.arg w ≤ Real.pi / 2 := not_lt.mp hle
      have hcos : 0 ≤ Real.cos (Complex.arg w) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle'⟩
      have hre_nonneg : 0 ≤ w.re := by
        have := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
        rw [← this]
        exact mul_nonneg hnw.le hcos
      linarith
    have hval : Complex.arg w - β = Real.pi :=
      vslit_rot_sin_eq_zero_of_Ioo_two_pi (by linarith [(abs_lt.mp hβb).2])
        (by linarith [(abs_lt.mp hβb).1]) hsin
    have harg_eq : Complex.arg w = Real.pi + β := by linarith
    refine ⟨hre, ?_⟩
    rw [vslitRotScale, vslit_chart_sector_upper α him, harg_eq]
    have hmul : α / Real.pi * (Real.pi + β) = α + θt (t₂ * ‖w‖) := by
      rw [hβ, vslit_rot_div_mul_pi_add hα0.ne']
    rw [hmul, show ((α + θt (t₂ * ‖w‖) : ℝ) : ℂ) * I =
        (α : ℂ) * I + (θt (t₂ * ‖w‖) : ℂ) * I by push_cast; ring,
      Complex.exp_add, hwexp]
    push_cast; ring
  · exfalso
    have harg_eq : Complex.arg w = Real.pi / 2 := by
      have him_pos : 0 < w.im := by
        rcases eq_or_lt_of_le him with hi | hi
        · exact absurd (Complex.ext hre hi.symm) hw0
        · exact hi
      have hpol : w = (w.im : ℂ) * exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, mul_zero, hre]
        · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, mul_one]
      rw [hpol]
      exact vslit_chart_arg_of_polar him_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [harg_eq] at hsin
    have hpos : 0 < Real.sin (Real.pi / 2 - β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hβb).2]) (by linarith [(abs_lt.mp hβb).1])
    linarith
  · left
    have harg_lt : Complex.arg w < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
    have hval : Complex.arg w - β = 0 :=
      vslit_rot_sin_eq_zero_of_abs_lt_pi
        (abs_lt.mpr ⟨by linarith [(abs_lt.mp hβb).2], by linarith [(abs_lt.mp hβb).1]⟩) hsin
    have harg_eq : Complex.arg w = β := by linarith
    refine ⟨hre, ?_⟩
    rw [vslitRotScale, vslit_chart_sector_upper α him, harg_eq]
    have hmul : α / Real.pi * β = θt (t₂ * ‖w‖) := by
      rw [hβ, vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero]
    rw [hmul]
    push_cast; ring

/-- On `{0 ≤ Im w, w.re = 0, w ≠ 0}`, `vslitRotGUp > 0`. -/
theorem vslit_rot_gUp_pos_of_re_zero (hα0 : 0 < α) (ht₂ : 0 < t₂)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {w : ℂ} (hw0 : w ≠ 0) (him : 0 ≤ w.im) (hre : w.re = 0) :
    0 < vslitRotGUp α θt t₂ w := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have him_pos : 0 < w.im := by
    rcases eq_or_lt_of_le him with hi | hi
    · exact absurd (Complex.ext hre hi.symm) hw0
    · exact hi
  have harg : Complex.arg w = Real.pi / 2 := by
    have hpol : w = (w.im : ℂ) * exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, mul_zero, hre]
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, mul_one]
    rw [hpol]
    exact vslit_chart_arg_of_polar him_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  set β : ℝ := Real.pi / α * θt (t₂ * ‖w‖) with hβ
  have hβb : |β| < Real.pi / 4 := by
    have h1 := (hsmall _ (mul_nonneg ht₂.le hnw.le)).trans_le (min_le_left _ _)
    rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
    rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
  rw [vslit_rot_gUp_polar, harg, ← hβ]
  exact mul_pos hnw (Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hβb).2, Real.pi_pos])
    (by linarith [(abs_lt.mp hβb).1, Real.pi_pos]))

/-- Characterization of `vslitRotGDn = 0` on `{Im w ≤ 0, w ≠ 0}`. -/
theorem vslit_rot_gDn_zero_iff (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {w : ℂ} (hw0 : w ≠ 0) (him : w.im ≤ 0) (hg : vslitRotGDn α θt t₂ w = 0) :
    (0 < w.re ∧ vslitRotScale α t₂ w = (t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) ∨
    (w.re < 0 ∧ vslitRotScale α t₂ w = wrot * ((t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))) := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h2α : 0 < 2 * Real.pi - α := sub_pos.mpr hα2
  have hs0 : 0 ≤ t₂ * ‖w‖ := mul_nonneg ht₂.le hnw.le
  set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) with hγ
  have hγb : |γ| < Real.pi / 4 := by
    have h1 := (hsmall _ hs0).trans_le (min_le_right _ _)
    rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
    rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
  obtain ⟨ψ, hψ, hwpol, hsec⟩ := vslit_chart_sector_lower_polar α him
  have hg_psi : vslitRotGDn α θt t₂ w = ‖w‖ * Real.sin (ψ - γ) := by
    unfold vslitRotGDn
    have e : w * exp (-(((Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) : ℝ) : ℂ) * I)) =
        (‖w‖ : ℂ) * exp (((ψ - γ : ℝ) : ℂ) * I) := by
      conv_lhs => arg 1; rw [hwpol]
      rw [← hγ, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hg_psi] at hg
  have hsin : Real.sin (ψ - γ) = 0 := (mul_eq_zero.mp hg).resolve_left hnw.ne'
  rcases lt_trichotomy w.re 0 with hre | hre | hre
  · right
    have hψ_lt : ψ < -Real.pi / 2 := by
      by_contra hge
      have hge' : -Real.pi / 2 ≤ ψ := not_lt.mp hge
      have hcos : 0 ≤ Real.cos ψ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hψ.2, Real.pi_pos]⟩
      have hre_nn : 0 ≤ w.re := by
        have := congrArg Complex.re hwpol
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
        rw [this]
        exact mul_nonneg hnw.le hcos
      linarith
    have hval : ψ - γ = -Real.pi :=
      vslit_rot_sin_eq_zero_of_Ioo_neg_two_pi (by linarith [hψ.1, (abs_lt.mp hγb).2])
        (by linarith [(abs_lt.mp hγb).1]) hsin
    have hψ_eq : ψ = -Real.pi + γ := by linarith
    refine ⟨hre, ?_⟩
    rw [vslitRotScale, hsec, hψ_eq]
    have hmul : (2 * Real.pi - α) / Real.pi * (-Real.pi + γ) =
        -(2 * Real.pi) + α + θt (t₂ * ‖w‖) := by
      rw [hγ, vslit_rot_div_mul_neg_pi_add h2α.ne']; ring
    rw [hmul, show ((-(2 * Real.pi) + α + θt (t₂ * ‖w‖) : ℝ) : ℂ) * I =
        -(2 * Real.pi * I) + ((α : ℂ) * I + (θt (t₂ * ‖w‖) : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
      Complex.exp_add, hwexp]
    push_cast; ring
  · exfalso
    have him_neg : w.im < 0 := by
      rcases lt_or_eq_of_le him with hi | hi
      · exact hi
      · exact absurd (Complex.ext hre hi) hw0
    have harg_eq : Complex.arg w = -Real.pi / 2 := by
      have hpol : w = ((-w.im : ℝ) : ℂ) * exp (((-Real.pi / 2 : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg,
            Real.cos_pi_div_two, mul_zero, hre]
        · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg,
            Real.sin_pi_div_two, mul_neg_one, neg_neg]
      rw [hpol]
      exact vslit_chart_arg_of_polar (by linarith) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have hg0 : vslitRotGDn α θt t₂ w < 0 := by
      rw [vslit_rot_gDn_polar, harg_eq, ← hγ]
      have hsin_neg : Real.sin (-Real.pi / 2 - γ) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hγb).1] : 0 < Real.pi / 2 + γ)
          (by linarith [(abs_lt.mp hγb).2] : Real.pi / 2 + γ < Real.pi)
        rw [show -Real.pi / 2 - γ = -(Real.pi / 2 + γ) by ring, Real.sin_neg]
        linarith
      exact mul_neg_of_pos_of_neg hnw hsin_neg
    rw [hg_psi, hsin, mul_zero] at hg0
    exact lt_irrefl 0 hg0
  · left
    have hψ_gt : -Real.pi / 2 < ψ := by
      by_contra hle
      have hle' : ψ ≤ -Real.pi / 2 := not_lt.mp hle
      have hcos : Real.cos ψ ≤ 0 := by
        have h1 : Real.cos (-ψ) ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc
            (show Real.pi - (-ψ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
              ⟨by linarith [hψ.1], by linarith⟩)
          rw [Real.cos_pi_sub] at this
          linarith
        rwa [Real.cos_neg] at h1
      have hre_np : w.re ≤ 0 := by
        have := congrArg Complex.re hwpol
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos hnw.le hcos
      linarith
    have hval : ψ - γ = 0 :=
      vslit_rot_sin_eq_zero_of_abs_lt_pi
        (abs_lt.mpr ⟨by linarith [(abs_lt.mp hγb).2], by linarith [hψ.2, (abs_lt.mp hγb).1]⟩) hsin
    have hψ_eq : ψ = γ := by linarith
    refine ⟨hre, ?_⟩
    rw [vslitRotScale, hsec, hψ_eq]
    have hmul : (2 * Real.pi - α) / Real.pi * γ = θt (t₂ * ‖w‖) := by
      rw [hγ, vslit_rot_div_mul_inv_div h2α.ne' Real.pi_ne_zero]
    rw [hmul]
    push_cast; ring

/-- On `{Im w ≤ 0, w.re = 0, w ≠ 0}`, `vslitRotGDn < 0`. -/
theorem vslit_rot_gDn_neg_of_re_zero (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {w : ℂ} (hw0 : w ≠ 0) (him : w.im ≤ 0) (hre : w.re = 0) :
    vslitRotGDn α θt t₂ w < 0 := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h2α : 0 < 2 * Real.pi - α := sub_pos.mpr hα2
  have him_neg : w.im < 0 := by
    rcases lt_or_eq_of_le him with hi | hi
    · exact hi
    · exact absurd (Complex.ext hre hi) hw0
  have harg : Complex.arg w = -Real.pi / 2 := by
    have hpol : w = ((-w.im : ℝ) : ℂ) * exp (((-Real.pi / 2 : ℝ) : ℂ) * I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg,
          Real.cos_pi_div_two, mul_zero, hre]
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg,
          Real.sin_pi_div_two, mul_neg_one, neg_neg]
    rw [hpol]
    exact vslit_chart_arg_of_polar (by linarith) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt (t₂ * ‖w‖) with hγ
  have hγb : |γ| < Real.pi / 4 := by
    have h1 := (hsmall _ (mul_nonneg ht₂.le hnw.le)).trans_le (min_le_right _ _)
    rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
    rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
  rw [vslit_rot_gDn_polar, harg, ← hγ]
  have hsin_neg : Real.sin (-Real.pi / 2 - γ) < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [(abs_lt.mp hγb).1, Real.pi_pos] : 0 < Real.pi / 2 + γ)
      (by linarith [(abs_lt.mp hγb).2, Real.pi_pos] : Real.pi / 2 + γ < Real.pi)
    rw [show -Real.pi / 2 - γ = -(Real.pi / 2 + γ) by ring, Real.sin_neg]
    linarith
  exact mul_neg_of_pos_of_neg hnw hsin_neg

end CrescentSigns

/-! ### Lipschitz, fold, and boundary properties of `vslitRotWUp`, `vslitRotWDn`, `vslitRotComp` -/

section RotProperties

section RotPure

variable {M : Type*}

theorem vslit_rot_real_agree {U₀ : ℂ → M} {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0) {x : ℝ} (hx : 1 ≤ |x|) :
    vslitRotWUp U₀ wrot α θt t₂ x = vslitRotWDn U₀ wrot α θt t₂ x := by
  have hnx : 1 ≤ ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_lt_of_le hnx with heq | hlt
  · have hθ0 : θt (t₂ * ‖(x : ℂ)‖) = 0 := hθend _ (by rw [← heq, mul_one])
    have hg1 : vslitRotGUp α θt t₂ x = 0 := by
      unfold vslitRotGUp; rw [hθ0]; simp
    have hg2 : vslitRotGDn α θt t₂ x = 0 := by
      unfold vslitRotGDn; rw [hθ0]; simp
    simp [vslitRotWUp, vslitRotWDn, hg1, hg2]
  · rw [vslitRotWUp, vslitRotWDn, ite_eq_right (fun h => not_le.mpr hlt h.1),
      ite_eq_right (fun h => not_le.mpr hlt h.1)]

theorem vslit_rot_foldUp {U₀ : ℂ → M} {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hw0 : wrot ≠ 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    vslitRotWUp U₀ wrot α θt t₂ x = vslitRotWUp U₀ wrot α θt t₂ (-(x : ℂ)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  set s : ℝ := t₂ * x with hs
  have hs_mem : s ∈ Icc 0 t₂ := ⟨by positivity, by nlinarith⟩
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
  have hnnx : ‖-(x : ℂ)‖ = x := by rw [norm_neg, hnx]
  set β : ℝ := Real.pi / α * θt s with hβ
  have hβb : |β| < Real.pi / 4 := by
    have h1 := (hsmall s hs_mem.1).trans_le (min_le_left _ _)
    rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
    rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
  have hg_pos : vslitRotGUp α θt t₂ x = -x * Real.sin β := by
    rw [vslit_rot_gUp_polar, hnx, Complex.arg_ofReal_of_nonneg hx0, zero_sub, Real.sin_neg, ← hs, ← hβ]
    ring
  have hg_neg : vslitRotGUp α θt t₂ (-(x : ℂ)) = x * Real.sin β := by
    have harg : Complex.arg (-(x : ℂ)) = Real.pi := by
      have hpol : -(x : ℂ) = (x : ℂ) * exp ((Real.pi : ℂ) * I) := by rw [Complex.exp_pi_mul_I]; ring
      rw [hpol]; exact vslit_chart_arg_of_polar hxpos (by linarith [Real.pi_pos]) le_rfl
    rw [vslit_rot_gUp_polar, hnnx, harg, Real.sin_pi_sub, ← hs, ← hβ]
  have hsc_pos : vslitRotScale α t₂ x = (s : ℂ) := by
    rw [vslitRotScale, vslit_chart_sector_nonneg_real α hx0, hs]; push_cast; rfl
  have hsc_neg : vslitRotScale α t₂ (-(x : ℂ)) = wrot * (s : ℂ) := by
    rw [vslitRotScale, vslit_chart_sector_nonpos_real α hx0, hwexp, hs]; push_cast; ring
  have hre_pos : (0 : ℝ) ≤ (x : ℂ).re := by simpa using hx0
  have hre_neg : ¬ (0 : ℝ) ≤ (-(x : ℂ)).re := by simp; linarith
  rcases lt_trichotomy (θt s) 0 with hlt | heq | hgt
  · have hβ_neg : β < 0 := mul_neg_of_pos_of_neg (div_pos Real.pi_pos hα0) hlt
    have hsin_neg : Real.sin β < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -β) (by linarith [(abs_lt.mp hβb).1, Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    have h1 : ¬ vslitRotGUp α θt t₂ x < 0 := by rw [hg_pos]; nlinarith
    have h2 : vslitRotGUp α θt t₂ (-(x : ℂ)) < 0 := by rw [hg_neg]; nlinarith
    simp only [vslitRotWUp, hnx, hnnx, hx1, h1, h2, hre_neg, and_false, and_true, ↓reduceIte,
      hsc_pos, hsc_neg]
    rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  · have hβ0 : β = 0 := by rw [hβ, heq, mul_zero]
    have h1 : vslitRotGUp α θt t₂ x = 0 := by rw [hg_pos, hβ0, Real.sin_zero, mul_zero]
    have h2 : vslitRotGUp α θt t₂ (-(x : ℂ)) = 0 := by rw [hg_neg, hβ0, Real.sin_zero, mul_zero]
    simp only [vslitRotWUp, h1, h2, lt_irrefl, and_false, ↓reduceIte, hsc_pos, hsc_neg]
    have hd := hdouble s hs_mem
    simpa [heq] using hd
  · have hβ_pos : 0 < β := mul_pos (div_pos Real.pi_pos hα0) hgt
    have hsin_pos : 0 < Real.sin β :=
      Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [(abs_lt.mp hβb).2, Real.pi_pos])
    have h1 : vslitRotGUp α θt t₂ x < 0 := by rw [hg_pos]; nlinarith
    have h2 : ¬ vslitRotGUp α θt t₂ (-(x : ℂ)) < 0 := by rw [hg_neg]; nlinarith
    simp only [vslitRotWUp, hnx, hnnx, hx1, h1, h2, hre_pos, and_false, and_true, ↓reduceIte,
      hsc_pos, hsc_neg]

theorem vslit_rot_foldDn {U₀ : ℂ → M} {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hw0 : wrot ≠ 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    vslitRotWDn U₀ wrot α θt t₂ x = vslitRotWDn U₀ wrot α θt t₂ (-(x : ℂ)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  have h2α : 0 < 2 * Real.pi - α := sub_pos.mpr hα2
  set s : ℝ := t₂ * x with hs
  have hs_mem : s ∈ Icc 0 t₂ := ⟨by positivity, by nlinarith⟩
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
  have hnnx : ‖-(x : ℂ)‖ = x := by rw [norm_neg, hnx]
  set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt s with hγ
  have hγb : |γ| < Real.pi / 4 := by
    have h1 := (hsmall s hs_mem.1).trans_le (min_le_right _ _)
    rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
    rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
  have hg_pos : vslitRotGDn α θt t₂ x = -x * Real.sin γ := by
    rw [vslit_rot_gDn_polar, hnx, Complex.arg_ofReal_of_nonneg hx0, zero_sub, Real.sin_neg, ← hs, ← hγ]
    ring
  have hg_neg : vslitRotGDn α θt t₂ (-(x : ℂ)) = x * Real.sin γ := by
    have harg : Complex.arg (-(x : ℂ)) = Real.pi := by
      have hpol : -(x : ℂ) = (x : ℂ) * exp ((Real.pi : ℂ) * I) := by rw [Complex.exp_pi_mul_I]; ring
      rw [hpol]; exact vslit_chart_arg_of_polar hxpos (by linarith [Real.pi_pos]) le_rfl
    rw [vslit_rot_gDn_polar, hnnx, harg, Real.sin_pi_sub, ← hs, ← hγ]
  have hsc_pos : vslitRotScale α t₂ x = (s : ℂ) := by
    rw [vslitRotScale, vslit_chart_sector_nonneg_real α hx0, hs]; push_cast; rfl
  have hsc_neg : vslitRotScale α t₂ (-(x : ℂ)) = wrot * (s : ℂ) := by
    rw [vslitRotScale, vslit_chart_sector_nonpos_real α hx0, hwexp, hs]; push_cast; ring
  have hre_pos : (0 : ℝ) ≤ (x : ℂ).re := by simpa using hx0
  have hre_neg : ¬ (0 : ℝ) ≤ (-(x : ℂ)).re := by simp; linarith
  rcases lt_trichotomy (θt s) 0 with hlt | heq | hgt
  · have hγ_neg : γ < 0 := mul_neg_of_pos_of_neg (div_pos Real.pi_pos h2α) hlt
    have hsin_neg : Real.sin γ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -γ) (by linarith [(abs_lt.mp hγb).1, Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    have h1 : 0 < vslitRotGDn α θt t₂ x := by rw [hg_pos]; nlinarith
    have h2 : ¬ 0 < vslitRotGDn α θt t₂ (-(x : ℂ)) := by rw [hg_neg]; nlinarith
    simp only [vslitRotWDn, hnx, hnnx, hx1, h1, h2, hre_pos, and_false, and_true, ↓reduceIte,
      hsc_pos, hsc_neg]
  · have hγ0 : γ = 0 := by rw [hγ, heq, mul_zero]
    have h1 : vslitRotGDn α θt t₂ x = 0 := by rw [hg_pos, hγ0, Real.sin_zero, mul_zero]
    have h2 : vslitRotGDn α θt t₂ (-(x : ℂ)) = 0 := by rw [hg_neg, hγ0, Real.sin_zero, mul_zero]
    simp only [vslitRotWDn, h1, h2, lt_irrefl, and_false, ↓reduceIte, hsc_pos, hsc_neg]
    have hd := hdouble s hs_mem
    simpa [heq] using hd
  · have hγ_pos : 0 < γ := mul_pos (div_pos Real.pi_pos h2α) hgt
    have hsin_pos : 0 < Real.sin γ :=
      Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith [(abs_lt.mp hγb).2, Real.pi_pos])
    have h1 : ¬ 0 < vslitRotGDn α θt t₂ x := by rw [hg_pos]; nlinarith
    have h2 : 0 < vslitRotGDn α θt t₂ (-(x : ℂ)) := by rw [hg_neg]; nlinarith
    simp only [vslitRotWDn, hnx, hnnx, hx1, h1, h2, hre_neg, and_false, and_true, ↓reduceIte,
      hsc_pos, hsc_neg]
    rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

end RotPure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- `vslitRotWUp` is metric-Lipschitz on the closed upper half-plane `{0 ≤ w.im}`. -/
theorem vslit_rot_wUp_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U₀ : ℂ → M} {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U₀ x) (U₀ y) ≤ (C : ℝ≥0∞) * edist x y)
    {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hwn : ‖wrot‖ = 1)
    (hθcont : ContinuousOn θt (Ici 0)) (hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    {Ks : ℝ≥0} (hKs : LipschitzWith Ks (vslitRotScale α t₂)) :
    ∀ x y, 0 ≤ x.im → 0 ≤ y.im →
      riemannianEDistOf g (vslitRotWUp U₀ wrot α θt t₂ x) (vslitRotWUp U₀ wrot α θt t₂ y) ≤
        ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have hwrot0 : wrot ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwinv : ‖wrot⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
  have hgcont : Continuous (vslitRotGUp α θt t₂) := vslit_rot_gUp_continuous ht₂.le hθcont
  let H : Set ℂ := {w : ℂ | 0 ≤ w.im}
  have hHconv : Convex ℝ H := by
    intro a ha b hb u v hu hv _
    change 0 ≤ (u • a + v • b).im
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    exact add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
  let K : Fin 3 → Set ℂ :=
    ![{w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 1 ∧ 0 ≤ w.re ∧ vslitRotGUp α θt t₂ w ≤ 0},
      {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 1 ∧ w.re ≤ 0 ∧ vslitRotGUp α θt t₂ w ≤ 0},
      {w : ℂ | 0 ≤ w.im ∧ (1 ≤ ‖w‖ ∨ 0 ≤ vslitRotGUp α θt t₂ w)}]
  have hKcl : ∀ i, IsClosed (K i) := by
    intro i; fin_cases i
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le hgcont continuous_const)))
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_le hgcont continuous_const)))
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le continuous_const continuous_norm).union
          (isClosed_le continuous_const hgcont))
  have hcov : ∀ w ∈ H, ∃ i, w ∈ K i := by
    intro w hw
    by_cases h1 : ‖w‖ ≤ 1
    · by_cases hg : vslitRotGUp α θt t₂ w ≤ 0
      · rcases le_total 0 w.re with hre | hre
        · exact ⟨0, hw, h1, hre, hg⟩
        · exact ⟨1, hw, h1, hre, hg⟩
      · exact ⟨2, hw, Or.inr (le_of_not_ge hg)⟩
    · exact ⟨2, hw, Or.inl (le_of_not_ge h1)⟩
  have hrotLip : ∀ (c : ℂ), ‖c‖ = 1 → ∀ x y : ℂ,
      riemannianEDistOf g (U₀ (c * vslitRotScale α t₂ x)) (U₀ (c * vslitRotScale α t₂ y)) ≤
        ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro c hc x y
    have hmul : edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) =
        edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul]
    calc riemannianEDistOf g (U₀ (c * vslitRotScale α t₂ x)) (U₀ (c * vslitRotScale α t₂ y))
        ≤ (C : ℝ≥0∞) * edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) := hU _ _
      _ = (C : ℝ≥0∞) * edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := by rw [hmul]
      _ ≤ (C : ℝ≥0∞) * ((Ks : ℝ≥0∞) * edist x y) := by gcongr; exact hKs x y
      _ = ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
  have hagree : (∀ w ∈ K 0, vslitRotWUp U₀ wrot α θt t₂ w = U₀ (wrot * vslitRotScale α t₂ w)) ∧
      (∀ w ∈ K 1, vslitRotWUp U₀ wrot α θt t₂ w = U₀ (wrot⁻¹ * vslitRotScale α t₂ w)) ∧
      (∀ w ∈ K 2, vslitRotWUp U₀ wrot α θt t₂ w = U₀ (vslitRotScale α t₂ w)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro w ⟨him, hw1, hre, hg⟩
      rcases lt_or_eq_of_le hg with hlt | heq
      · simp [vslitRotWUp, hw1, hlt, hre]
      · simp only [vslitRotWUp, heq, lt_irrefl, and_false, ↓reduceIte]
        rcases eq_or_ne w 0 with rfl | hw0
        · simp [vslit_rot_scale_zero]
        · rcases vslit_rot_gUp_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him heq with ⟨_, hsc⟩ | ⟨hneg, _⟩
          · rw [hsc]
            exact hdouble (t₂ * ‖w‖) ⟨mul_nonneg ht₂.le (norm_nonneg _), by nlinarith⟩
          · linarith
    · rintro w ⟨him, hw1, hre, hg⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [vslitRotWUp, vslitRotGUp, vslit_rot_scale_zero]
      have hre_neg : w.re < 0 := by
        rcases lt_or_eq_of_le hre with hlt | heq
        · exact hlt
        · have := vslit_rot_gUp_pos_of_re_zero hα0 ht₂ hsmall hw0 him heq
          linarith
      rcases lt_or_eq_of_le hg with hlt | heq
      · simp [vslitRotWUp, hw1, hlt, not_le.mpr hre_neg]
      · simp only [vslitRotWUp, heq, lt_irrefl, and_false, ↓reduceIte]
        rcases vslit_rot_gUp_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him heq with ⟨hpos, _⟩ | ⟨_, hsc⟩
        · linarith
        · rw [hsc, show wrot⁻¹ * (wrot * ((t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))) =
              (t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I) by
              rw [← mul_assoc, inv_mul_cancel₀ hwrot0, one_mul]]
          exact (hdouble (t₂ * ‖w‖) ⟨mul_nonneg ht₂.le (norm_nonneg _), by nlinarith⟩).symm
    · rintro w ⟨him, hor⟩
      rcases hor with hw1 | hg
      · rcases eq_or_lt_of_le hw1 with heq | hlt
        · have hθ0 : θt (t₂ * ‖w‖) = 0 := hθend _ (by rw [← heq, mul_one])
          have hg0 : 0 ≤ vslitRotGUp α θt t₂ w := by
            unfold vslitRotGUp; rw [hθ0]; simpa using him
          simp [vslitRotWUp, not_lt.mpr hg0]
        · simp [vslitRotWUp, not_le.mpr hlt]
      · simp [vslitRotWUp, not_lt.mpr hg]
  intro x y hx hy
  refine vslit_chart_lipschitzOn_of_closed_cover g hHconv hKcl hcov ?_ x hx y hy
  intro i a ha b hb
  fin_cases i
  · rw [hagree.1 a ha, hagree.1 b hb]; exact hrotLip wrot hwn a b
  · rw [hagree.2.1 a ha, hagree.2.1 b hb]; exact hrotLip wrot⁻¹ hwinv a b
  · rw [hagree.2.2 a ha, hagree.2.2 b hb]
    simpa only [one_mul] using hrotLip 1 norm_one a b

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- `vslitRotWDn` is metric-Lipschitz on the closed lower half-plane `{w.im ≤ 0}`. -/
theorem vslit_rot_wDn_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U₀ : ℂ → M} {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U₀ x) (U₀ y) ≤ (C : ℝ≥0∞) * edist x y)
    {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hwn : ‖wrot‖ = 1)
    (hθcont : ContinuousOn θt (Ici 0)) (hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    {Ks : ℝ≥0} (hKs : LipschitzWith Ks (vslitRotScale α t₂)) :
    ∀ x y, x.im ≤ 0 → y.im ≤ 0 →
      riemannianEDistOf g (vslitRotWDn U₀ wrot α θt t₂ x) (vslitRotWDn U₀ wrot α θt t₂ y) ≤
        ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have hwrot0 : wrot ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwinv : ‖wrot⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
  have hgcont : Continuous (vslitRotGDn α θt t₂) := vslit_rot_gDn_continuous ht₂.le hθcont
  let H : Set ℂ := {w : ℂ | w.im ≤ 0}
  have hHconv : Convex ℝ H := by
    intro a ha b hb u v hu hv _
    change (u • a + v • b).im ≤ 0
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha) (mul_nonpos_of_nonneg_of_nonpos hv hb)
  let K : Fin 3 → Set ℂ :=
    ![{w : ℂ | w.im ≤ 0 ∧ ‖w‖ ≤ 1 ∧ 0 ≤ w.re ∧ 0 ≤ vslitRotGDn α θt t₂ w},
      {w : ℂ | w.im ≤ 0 ∧ ‖w‖ ≤ 1 ∧ w.re ≤ 0 ∧ 0 ≤ vslitRotGDn α θt t₂ w},
      {w : ℂ | w.im ≤ 0 ∧ (1 ≤ ‖w‖ ∨ vslitRotGDn α θt t₂ w ≤ 0)}]
  have hKcl : ∀ i, IsClosed (K i) := by
    intro i; fin_cases i
    · exact (isClosed_le Complex.continuous_im continuous_const).inter
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_re).inter
            (isClosed_le continuous_const hgcont)))
    · exact (isClosed_le Complex.continuous_im continuous_const).inter
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_le continuous_const hgcont)))
    · exact (isClosed_le Complex.continuous_im continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).union
          (isClosed_le hgcont continuous_const))
  have hcov : ∀ w ∈ H, ∃ i, w ∈ K i := by
    intro w hw
    by_cases h1 : ‖w‖ ≤ 1
    · by_cases hg : 0 ≤ vslitRotGDn α θt t₂ w
      · rcases le_total 0 w.re with hre | hre
        · exact ⟨0, hw, h1, hre, hg⟩
        · exact ⟨1, hw, h1, hre, hg⟩
      · exact ⟨2, hw, Or.inr (le_of_not_ge hg)⟩
    · exact ⟨2, hw, Or.inl (le_of_not_ge h1)⟩
  have hrotLip : ∀ (c : ℂ), ‖c‖ = 1 → ∀ x y : ℂ,
      riemannianEDistOf g (U₀ (c * vslitRotScale α t₂ x)) (U₀ (c * vslitRotScale α t₂ y)) ≤
        ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro c hc x y
    have hmul : edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) =
        edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul]
    calc riemannianEDistOf g (U₀ (c * vslitRotScale α t₂ x)) (U₀ (c * vslitRotScale α t₂ y))
        ≤ (C : ℝ≥0∞) * edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) := hU _ _
      _ = (C : ℝ≥0∞) * edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := by rw [hmul]
      _ ≤ (C : ℝ≥0∞) * ((Ks : ℝ≥0∞) * edist x y) := by gcongr; exact hKs x y
      _ = ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
  have hagree : (∀ w ∈ K 0, vslitRotWDn U₀ wrot α θt t₂ w = U₀ (wrot * vslitRotScale α t₂ w)) ∧
      (∀ w ∈ K 1, vslitRotWDn U₀ wrot α θt t₂ w = U₀ (wrot⁻¹ * vslitRotScale α t₂ w)) ∧
      (∀ w ∈ K 2, vslitRotWDn U₀ wrot α θt t₂ w = U₀ (vslitRotScale α t₂ w)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro w ⟨him, hw1, hre, hg⟩
      rcases lt_or_eq_of_le hg with hlt | heq
      · simp [vslitRotWDn, hw1, hlt, hre]
      · simp only [vslitRotWDn, ← heq, lt_irrefl, and_false, ↓reduceIte]
        rcases eq_or_ne w 0 with rfl | hw0
        · simp [vslit_rot_scale_zero]
        · rcases vslit_rot_gDn_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him heq.symm with
              ⟨_, hsc⟩ | ⟨hneg, _⟩
          · rw [hsc]
            exact hdouble (t₂ * ‖w‖) ⟨mul_nonneg ht₂.le (norm_nonneg _), by nlinarith⟩
          · linarith
    · rintro w ⟨him, hw1, hre, hg⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [vslitRotWDn, vslitRotGDn, vslit_rot_scale_zero]
      have hre_neg : w.re < 0 := by
        rcases lt_or_eq_of_le hre with hlt | heq
        · exact hlt
        · have := vslit_rot_gDn_neg_of_re_zero hα2 ht₂ hsmall hw0 him heq
          linarith
      rcases lt_or_eq_of_le hg with hlt | heq
      · simp [vslitRotWDn, hw1, hlt, not_le.mpr hre_neg]
      · simp only [vslitRotWDn, ← heq, lt_irrefl, and_false, ↓reduceIte]
        rcases vslit_rot_gDn_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him heq.symm with
            ⟨hpos, _⟩ | ⟨_, hsc⟩
        · linarith
        · rw [hsc, show wrot⁻¹ * (wrot * ((t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I))) =
              (t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I) by
              rw [← mul_assoc, inv_mul_cancel₀ hwrot0, one_mul]]
          exact (hdouble (t₂ * ‖w‖) ⟨mul_nonneg ht₂.le (norm_nonneg _), by nlinarith⟩).symm
    · rintro w ⟨him, hor⟩
      rcases hor with hw1 | hg
      · rcases eq_or_lt_of_le hw1 with heq | hlt
        · have hθ0 : θt (t₂ * ‖w‖) = 0 := hθend _ (by rw [← heq, mul_one])
          have hg0 : vslitRotGDn α θt t₂ w ≤ 0 := by
            unfold vslitRotGDn; rw [hθ0]; simpa using him
          simp [vslitRotWDn, not_lt.mpr hg0]
        · simp [vslitRotWDn, not_le.mpr hlt]
      · simp [vslitRotWDn, not_lt.mpr hg]
  intro x y hx hy
  refine vslit_chart_lipschitzOn_of_closed_cover g hHconv hKcl hcov ?_ x hx y hy
  intro i a ha b hb
  fin_cases i
  · rw [hagree.1 a ha, hagree.1 b hb]; exact hrotLip wrot hwn a b
  · rw [hagree.2.1 a ha, hagree.2.1 b hb]; exact hrotLip wrot⁻¹ hwinv a b
  · rw [hagree.2.2 a ha, hagree.2.2 b hb]
    simpa only [one_mul] using hrotLip 1 norm_one a b

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- **The curved-arc V-slit competitor `vslitRotComp` is globally metric-Lipschitz.** -/
theorem vslit_rot_comp_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U₀ : ℂ → M} {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U₀ x) (U₀ y) ≤ (C : ℝ≥0∞) * edist x y)
    {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hwn : ‖wrot‖ = 1)
    (hθcont : ContinuousOn θt (Ici 0)) (hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    {Ks : ℝ≥0} (hKs : LipschitzWith Ks (vslitRotScale α t₂)) :
    ∀ x y, riemannianEDistOf g (vslitRotComp U₀ wrot α θt t₂ x) (vslitRotComp U₀ wrot α θt t₂ y) ≤
      (((C * Ks) * 3 : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have hw0 : wrot ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  exact vslit_chart_halfGlue_lipschitz g
    (vslit_rot_wUp_lipschitz g hU hα0 hα2 ht₂ hwexp hwn hθcont hθend hsmall hdouble hKs)
    (vslit_rot_wDn_lipschitz g hU hα0 hα2 ht₂ hwexp hwn hθcont hθend hsmall hdouble hKs)
    (fun x hx => vslit_rot_real_agree hθend hx)
    (fun x hx0 hx1 => vslit_rot_foldUp hα0 hα2 ht₂ hwexp hw0 hsmall hdouble hx0 hx1)
    (fun x hx0 hx1 => vslit_rot_foldDn hα0 hα2 ht₂ hwexp hw0 hsmall hdouble hx0 hx1)

omit [TopologicalSpace M] [T3Space M] in
/-- Outside `ball 0 3`, `vslitRotComp` equals `U₀ ∘ vslitRotScale α t₂`. -/
theorem vslit_rot_comp_of_three_le {U₀ : ℂ → M} {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ} {s : ℂ}
    (h3 : 3 ≤ ‖s‖) :
    vslitRotComp U₀ wrot α θt t₂ s = U₀ (vslitRotScale α t₂ s) := by
  unfold vslitRotComp
  rw [vslit_chart_halfGlue_of_three_le h3]
  have hgt : ¬ ‖s‖ ≤ 1 := not_le.mpr (by linarith)
  split_ifs <;> simp [vslitRotWUp, vslitRotWDn, hgt]

omit [TopologicalSpace M] [T3Space M] in
/-- On `closedBall 0 3`, `vslitRotComp` stays in `U₀ '' closedBall 0 (3 * t₂)`. -/
theorem vslit_rot_comp_image {U₀ : ℂ → M} {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (ht₂ : 0 < t₂) (hwn : ‖wrot‖ = 1) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) 3) :
    ∃ z ∈ closedBall (0 : ℂ) (3 * t₂), vslitRotComp U₀ wrot α θt t₂ s = U₀ z := by
  have hmod : ‖tubeVSlitModel s‖ ≤ 3 :=
    tube_vslit_model_norm_le le_rfl (mem_closedBall_zero_iff.mp hs)
  have hsc : ‖vslitRotScale α t₂ (tubeVSlitModel s)‖ ≤ 3 * t₂ := by
    rw [vslit_rot_scale_norm α ht₂.le]
    nlinarith
  have hwinv : ‖wrot⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
  unfold vslitRotComp vslitChartHalfGlue vslitRotWUp vslitRotWDn
  split_ifs
  · exact ⟨wrot * vslitRotScale α t₂ (tubeVSlitModel s),
      by rw [mem_closedBall_zero_iff, norm_mul, hwn, one_mul]; exact hsc, rfl⟩
  · exact ⟨wrot⁻¹ * vslitRotScale α t₂ (tubeVSlitModel s),
      by rw [mem_closedBall_zero_iff, norm_mul, hwinv, one_mul]; exact hsc, rfl⟩
  · exact ⟨vslitRotScale α t₂ (tubeVSlitModel s), mem_closedBall_zero_iff.mpr hsc, rfl⟩
  · exact ⟨wrot * vslitRotScale α t₂ (tubeVSlitModel s),
      by rw [mem_closedBall_zero_iff, norm_mul, hwn, one_mul]; exact hsc, rfl⟩
  · exact ⟨wrot⁻¹ * vslitRotScale α t₂ (tubeVSlitModel s),
      by rw [mem_closedBall_zero_iff, norm_mul, hwinv, one_mul]; exact hsc, rfl⟩
  · exact ⟨vslitRotScale α t₂ (tubeVSlitModel s), mem_closedBall_zero_iff.mpr hsc, rfl⟩

/-! ### The 6-piece open decomposition and exact area equality -/

/-- Image of the upper-right crescent under `wrot * vslitRotScale α t₂` equals the image of the
lower-left crescent under `vslitRotScale α t₂`. -/
theorem vslit_rot_crescent_swap_12 {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4)) :
    (fun w => wrot * vslitRotScale α t₂ w) ''
        {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im ∧ 0 < w.re ∧ vslitRotGUp α θt t₂ w < 0} =
      vslitRotScale α t₂ ''
        {w : ℂ | ‖w‖ < 1 ∧ w.im < 0 ∧ w.re < 0 ∧ 0 < vslitRotGDn α θt t₂ w} := by
  have h2α : 0 < 2 * Real.pi - α := sub_pos.mpr hα2
  have hwn : ‖wrot‖ = 1 := by rw [← hwexp, Complex.norm_exp_ofReal_mul_I]
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hwim, hwre, hgw⟩, rfl⟩
    have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hwim; exact lt_irrefl 0 hwim
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set s : ℝ := t₂ * ‖w‖ with hs
    set β : ℝ := Real.pi / α * θt s with hβ
    set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt s with hγ
    have hβb : |β| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_left _ _)
      rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
      rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
    have hγb : |γ| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_right _ _)
      rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
      rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
    have harg_pos : 0 < Complex.arg w := by
      have h0 := Complex.arg_nonneg_iff.mpr hwim.le
      refine lt_of_le_of_ne h0 (Ne.symm fun h => ?_)
      have := (Complex.arg_eq_zero_iff.mp h).2; linarith
    have harg_hi : Complex.arg w < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre))).2
    rw [vslit_rot_gUp_polar, ← hs, ← hβ] at hgw
    have hsin_neg : Real.sin (Complex.arg w - β) < 0 := neg_of_mul_neg_right hgw hnw.le
    have harg_lt_β : Complex.arg w < β := by
      by_contra hge
      have hge' : β ≤ Complex.arg w := not_lt.mp hge
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Complex.arg w - β) (by linarith)
        (by linarith [harg_hi, (abs_lt.mp hβb).1, Real.pi_pos])
      linarith
    set φ : ℝ := α / Real.pi * Complex.arg w with hφ
    have hφ0 : 0 < φ := mul_pos (div_pos hα0 Real.pi_pos) harg_pos
    have hφ_lt : φ < θt s := by
      have h := mul_lt_mul_of_pos_left harg_lt_β (div_pos hα0 Real.pi_pos)
      rwa [hβ, vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero] at h
    set ψ' : ℝ := -Real.pi + Real.pi / (2 * Real.pi - α) * φ with hψ'
    have hψ'_lo : -Real.pi < ψ' := by linarith [mul_pos (div_pos Real.pi_pos h2α) hφ0]
    have hψ'_lt_γ : ψ' < -Real.pi + γ := by
      rw [hψ', hγ]
      have := mul_lt_mul_of_pos_left hφ_lt (div_pos Real.pi_pos h2α)
      linarith
    have hψ'_hi : ψ' < -Real.pi / 2 := by linarith [(abs_lt.mp hγb).2]
    set w' : ℂ := (‖w‖ : ℂ) * exp ((ψ' : ℂ) * I) with hw'
    have hnw' : ‖w'‖ = ‖w‖ := by
      rw [hw', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hnw.le]
    have harg' : Complex.arg w' = ψ' :=
      vslit_chart_arg_of_polar hnw hψ'_lo (by linarith [Real.pi_pos])
    have him' : w'.im < 0 := by
      rw [hw', Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hsin' : Real.sin ψ' < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -ψ') (by linarith : -ψ' < Real.pi)
        rw [Real.sin_neg] at this; linarith
      exact mul_neg_of_pos_of_neg hnw hsin'
    have hre' : w'.re < 0 := by
      rw [hw', Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hcos' : Real.cos ψ' < 0 := by
        have h1 : 0 < Real.cos (Real.pi + ψ') :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_add, Real.cos_pi, Real.sin_pi] at h1
        linarith
      exact mul_neg_of_pos_of_neg hnw hcos'
    have hgd' : 0 < vslitRotGDn α θt t₂ w' := by
      rw [vslit_rot_gDn_polar, hnw', harg', ← hs, ← hγ]
      have hsin' : 0 < Real.sin (ψ' - γ) := by
        have h1 : 0 < Real.sin (ψ' - γ + 2 * Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp hγb).2]) (by linarith)
        rwa [Real.sin_add_two_pi] at h1
      exact mul_pos hnw hsin'
    refine ⟨w', ⟨by rw [hnw']; exact hw1, him', hre', hgd'⟩, ?_⟩
    dsimp only
    unfold vslitRotScale
    rw [vslit_chart_sector_upper α hwim.le]
    unfold vslitChartSector
    rw [ite_eq_right (not_le.mpr him'), hnw', harg', ← hφ]
    have hmul : (2 * Real.pi - α) / Real.pi * ψ' = -(2 * Real.pi) + α + φ := by
      rw [hψ', vslit_rot_div_mul_neg_pi_add h2α.ne']; ring
    rw [hmul, show ((-(2 * Real.pi) + α + φ : ℝ) : ℂ) * I =
        -(2 * Real.pi * I) + ((α : ℂ) * I + (φ : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
      Complex.exp_add, hwexp]
    ring
  · rintro ⟨w', ⟨hw'1, hw'im, hw're, hgw'⟩, rfl⟩
    have hw'0 : w' ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw'im; exact lt_irrefl 0 hw'im
    have hnw' : 0 < ‖w'‖ := norm_pos_iff.mpr hw'0
    set s : ℝ := t₂ * ‖w'‖ with hs
    set β : ℝ := Real.pi / α * θt s with hβ
    set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt s with hγ
    have hβb : |β| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_left _ _)
      rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
      rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
    have hγb : |γ| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_right _ _)
      rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
      rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
    have harg'_lo : -Real.pi < Complex.arg w' := Complex.neg_pi_lt_arg w'
    have harg'_hi : Complex.arg w' < -Real.pi / 2 := by
      by_contra hge
      have hge' : -Real.pi / 2 ≤ Complex.arg w' := not_lt.mp hge
      have hneg := Complex.arg_neg_iff.mpr hw'im
      have hcos : 0 ≤ Real.cos (Complex.arg w') :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hre_nn : 0 ≤ w'.re := by
        have := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w')
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
        rw [← this]; exact mul_nonneg hnw'.le hcos
      linarith
    rw [vslit_rot_gDn_polar, ← hs, ← hγ] at hgw'
    have hsin_pos : 0 < Real.sin (Complex.arg w' - γ) := pos_of_mul_pos_right hgw' hnw'.le
    have harg'_lt : Complex.arg w' < -Real.pi + γ := by
      by_contra hge
      have hge' : -Real.pi + γ ≤ Complex.arg w' := not_lt.mp hge
      have hsin_np : Real.sin (Complex.arg w' - γ) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [(abs_lt.mp hγb).1]) (by linarith)
      linarith
    set φ : ℝ := (2 * Real.pi - α) / Real.pi * (Complex.arg w' + Real.pi) with hφ
    have hφ0 : 0 < φ := mul_pos (div_pos h2α Real.pi_pos) (by linarith)
    have hφ_lt : φ < θt s := by
      have h := mul_lt_mul_of_pos_left (show Complex.arg w' + Real.pi < γ by linarith)
        (div_pos h2α Real.pi_pos)
      rwa [hγ, vslit_rot_div_mul_inv_div h2α.ne' Real.pi_ne_zero] at h
    set ψ : ℝ := Real.pi / α * φ with hψ
    have hψ0 : 0 < ψ := mul_pos (div_pos Real.pi_pos hα0) hφ0
    have hψ_lt_β : ψ < β := mul_lt_mul_of_pos_left hφ_lt (div_pos Real.pi_pos hα0)
    have hψ_hi : ψ < Real.pi / 2 := by linarith [(abs_lt.mp hβb).2]
    set w : ℂ := (‖w'‖ : ℂ) * exp ((ψ : ℂ) * I) with hw
    have hnw : ‖w‖ = ‖w'‖ := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hnw'.le]
    have harg : Complex.arg w = ψ :=
      vslit_chart_arg_of_polar hnw' (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have him : 0 < w.im := by
      rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hnw' (Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos]))
    have hre : 0 < w.re := by
      rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hnw' (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_hi⟩)
    have hgu : vslitRotGUp α θt t₂ w < 0 := by
      rw [vslit_rot_gUp_polar, hnw, harg, ← hs, ← hβ]
      have hsin_neg : Real.sin (ψ - β) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β - ψ)
          (by linarith [(abs_lt.mp hβb).2, Real.pi_pos])
        rw [show ψ - β = -(β - ψ) by ring, Real.sin_neg]; linarith
      exact mul_neg_of_pos_of_neg hnw' hsin_neg
    refine ⟨w, ⟨by rw [hnw]; exact hw'1, him, hre, hgu⟩, ?_⟩
    dsimp only
    unfold vslitRotScale
    rw [vslit_chart_sector_upper α him.le]
    unfold vslitChartSector
    rw [ite_eq_right (not_le.mpr hw'im), hnw, harg]
    have h1 : α / Real.pi * ψ = φ := by rw [hψ, vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero]
    have h2 : (2 * Real.pi - α) / Real.pi * Complex.arg w' = -(2 * Real.pi) + α + φ := by
      rw [hφ]; field_simp [Real.pi_ne_zero]; ring
    rw [h1, h2, show ((-(2 * Real.pi) + α + φ : ℝ) : ℂ) * I =
        -(2 * Real.pi * I) + ((α : ℂ) * I + (φ : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul,
      Complex.exp_add, hwexp]
    ring

/-- Image of the upper-left crescent under `wrot⁻¹ * vslitRotScale α t₂` equals the image of the
lower-right crescent under `vslitRotScale α t₂`. -/
theorem vslit_rot_crescent_swap_21 {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4)) :
    (fun w => wrot⁻¹ * vslitRotScale α t₂ w) ''
        {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im ∧ w.re < 0 ∧ vslitRotGUp α θt t₂ w < 0} =
      vslitRotScale α t₂ ''
        {w : ℂ | ‖w‖ < 1 ∧ w.im < 0 ∧ 0 < w.re ∧ 0 < vslitRotGDn α θt t₂ w} := by
  have h2α : 0 < 2 * Real.pi - α := sub_pos.mpr hα2
  have hwinv_exp : exp (-((α : ℂ) * I)) = wrot⁻¹ := by rw [Complex.exp_neg, hwexp]
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hwim, hwre, hgw⟩, rfl⟩
    have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hwim; exact lt_irrefl 0 hwim
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set s : ℝ := t₂ * ‖w‖ with hs
    set β : ℝ := Real.pi / α * θt s with hβ
    set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt s with hγ
    have hβb : |β| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_left _ _)
      rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
      rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
    have hγb : |γ| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_right _ _)
      rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
      rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
    have harg_lt_pi : Complex.arg w < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_
      have := (Complex.arg_eq_pi_iff.mp h).2; linarith
    have harg_gt : Real.pi / 2 < Complex.arg w := by
      by_contra hle
      have hle' : Complex.arg w ≤ Real.pi / 2 := not_lt.mp hle
      have hcos : 0 ≤ Real.cos (Complex.arg w) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Complex.arg_nonneg_iff.mpr hwim.le, Real.pi_pos], hle'⟩
      have hre_nn : 0 ≤ w.re := by
        have := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
        rw [← this]; exact mul_nonneg hnw.le hcos
      linarith
    rw [vslit_rot_gUp_polar, ← hs, ← hβ] at hgw
    have hsin_neg : Real.sin (Complex.arg w - β) < 0 := neg_of_mul_neg_right hgw hnw.le
    have harg_gt_β : Real.pi + β < Complex.arg w := by
      by_contra hle
      have hle' : Complex.arg w ≤ Real.pi + β := not_lt.mp hle
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (x := Complex.arg w - β)
        (by linarith [harg_gt, (abs_lt.mp hβb).2]) (by linarith)
      linarith
    set φ : ℝ := α / Real.pi * (Complex.arg w - Real.pi) with hφ
    have hφ_neg : φ < 0 := mul_neg_of_pos_of_neg (div_pos hα0 Real.pi_pos) (by linarith)
    have hφ_gt : θt s < φ := by
      have h := mul_lt_mul_of_pos_left (show β < Complex.arg w - Real.pi by linarith)
        (div_pos hα0 Real.pi_pos)
      rwa [hβ, vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero] at h
    set ψ' : ℝ := Real.pi / (2 * Real.pi - α) * φ with hψ'
    have hψ'_neg : ψ' < 0 := mul_neg_of_pos_of_neg (div_pos Real.pi_pos h2α) hφ_neg
    have hψ'_gt_γ : γ < ψ' := mul_lt_mul_of_pos_left hφ_gt (div_pos Real.pi_pos h2α)
    have hψ'_lo : -Real.pi / 2 < ψ' := by linarith [(abs_lt.mp hγb).1]
    set w' : ℂ := (‖w‖ : ℂ) * exp ((ψ' : ℂ) * I) with hw'
    have hnw' : ‖w'‖ = ‖w‖ := by
      rw [hw', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hnw.le]
    have harg' : Complex.arg w' = ψ' :=
      vslit_chart_arg_of_polar hnw (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have him' : w'.im < 0 := by
      rw [hw', Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hsin' : Real.sin ψ' < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -ψ') (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at this; linarith
      exact mul_neg_of_pos_of_neg hnw hsin'
    have hre' : 0 < w'.re := by
      rw [hw', Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hnw (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩)
    have hgd' : 0 < vslitRotGDn α θt t₂ w' := by
      rw [vslit_rot_gDn_polar, hnw', harg', ← hs, ← hγ]
      exact mul_pos hnw (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [(abs_lt.mp hγb).1, Real.pi_pos]))
    refine ⟨w', ⟨by rw [hnw']; exact hw1, him', hre', hgd'⟩, ?_⟩
    dsimp only
    unfold vslitRotScale
    rw [vslit_chart_sector_upper α hwim.le]
    unfold vslitChartSector
    rw [ite_eq_right (not_le.mpr him'), hnw', harg']
    have h1 : α / Real.pi * Complex.arg w = α + φ := by rw [hφ]; field_simp [Real.pi_ne_zero]; ring
    have h2 : (2 * Real.pi - α) / Real.pi * ψ' = φ := by rw [hψ', vslit_rot_div_mul_inv_div h2α.ne' Real.pi_ne_zero]
    rw [h1, h2, ← hwinv_exp, show ((α + φ : ℝ) : ℂ) * I = (α : ℂ) * I + (φ : ℂ) * I by
      push_cast; ring, Complex.exp_add]
    have hcancel : exp (-((α : ℂ) * I)) * exp ((α : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    symm
    calc exp (-((α : ℂ) * I)) * ((t₂ : ℂ) * ((‖w‖ : ℂ) * (exp ((α : ℂ) * I) * exp ((φ : ℂ) * I))))
        = (t₂ : ℂ) * ((‖w‖ : ℂ) * ((exp (-((α : ℂ) * I)) * exp ((α : ℂ) * I)) * exp ((φ : ℂ) * I))) := by ring
      _ = (t₂ : ℂ) * ((‖w‖ : ℂ) * exp ((φ : ℂ) * I)) := by rw [hcancel, one_mul]
  · rintro ⟨w', ⟨hw'1, hw'im, hw're, hgw'⟩, rfl⟩
    have hw'0 : w' ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw'im; exact lt_irrefl 0 hw'im
    have hnw' : 0 < ‖w'‖ := norm_pos_iff.mpr hw'0
    set s : ℝ := t₂ * ‖w'‖ with hs
    set β : ℝ := Real.pi / α * θt s with hβ
    set γ : ℝ := Real.pi / (2 * Real.pi - α) * θt s with hγ
    have hβb : |β| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_left _ _)
      rw [hβ, abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos hα0)
      rwa [vslit_rot_div_mul_div_four hα0.ne'] at h2
    have hγb : |γ| < Real.pi / 4 := by
      have h1 := (hsmall s (by positivity)).trans_le (min_le_right _ _)
      rw [hγ, abs_mul, abs_of_pos (div_pos Real.pi_pos h2α)]
      have h2 := mul_lt_mul_of_pos_left h1 (div_pos Real.pi_pos h2α)
      rwa [vslit_rot_div_mul_div_four h2α.ne'] at h2
    have harg'_neg : Complex.arg w' < 0 := Complex.arg_neg_iff.mpr hw'im
    have harg'_lo : -Real.pi / 2 < Complex.arg w' := by
      have h := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw're))).1
      linarith
    rw [vslit_rot_gDn_polar, ← hs, ← hγ] at hgw'
    have hsin_pos : 0 < Real.sin (Complex.arg w' - γ) := pos_of_mul_pos_right hgw' hnw'.le
    have harg'_gt : γ < Complex.arg w' := by
      by_contra hle
      have hle' : Complex.arg w' ≤ γ := not_lt.mp hle
      have hsin_np := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := Complex.arg w' - γ)
        (by linarith) (by linarith [harg'_lo, (abs_lt.mp hγb).2, Real.pi_pos])
      linarith
    set φ : ℝ := (2 * Real.pi - α) / Real.pi * Complex.arg w' with hφ
    have hφ_neg : φ < 0 := mul_neg_of_pos_of_neg (div_pos h2α Real.pi_pos) harg'_neg
    have hφ_gt : θt s < φ := by
      have h := mul_lt_mul_of_pos_left harg'_gt (div_pos h2α Real.pi_pos)
      rwa [hγ, vslit_rot_div_mul_inv_div h2α.ne' Real.pi_ne_zero] at h
    set ψ : ℝ := Real.pi + Real.pi / α * φ with hψ
    have hψ_lt_pi : ψ < Real.pi := by linarith [mul_neg_of_pos_of_neg (div_pos Real.pi_pos hα0) hφ_neg]
    have hψ_gt_β : Real.pi + β < ψ := by
      rw [hψ, hβ]
      have := mul_lt_mul_of_pos_left hφ_gt (div_pos Real.pi_pos hα0)
      linarith
    have hψ_lo : Real.pi / 2 < ψ := by linarith [(abs_lt.mp hβb).1]
    set w : ℂ := (‖w'‖ : ℂ) * exp ((ψ : ℂ) * I) with hw
    have hnw : ‖w‖ = ‖w'‖ := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hnw'.le]
    have harg : Complex.arg w = ψ :=
      vslit_chart_arg_of_polar hnw' (by linarith [Real.pi_pos]) hψ_lt_pi.le
    have him : 0 < w.im := by
      rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hnw' (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hψ_lt_pi)
    have hre : w.re < 0 := by
      rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hcos : Real.cos ψ < 0 := by
        have h1 : 0 < Real.cos (Real.pi - ψ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_pi_sub] at h1; linarith
      exact mul_neg_of_pos_of_neg hnw' hcos
    have hgu : vslitRotGUp α θt t₂ w < 0 := by
      rw [vslit_rot_gUp_polar, hnw, harg, ← hs, ← hβ]
      have hsin_neg : Real.sin (ψ - β) < 0 := by
        have h1 : 0 < Real.sin (ψ - β - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hβb).1, Real.pi_pos])
        rw [Real.sin_sub_pi] at h1; linarith
      exact mul_neg_of_pos_of_neg hnw' hsin_neg
    refine ⟨w, ⟨by rw [hnw]; exact hw'1, him, hre, hgu⟩, ?_⟩
    dsimp only
    unfold vslitRotScale
    rw [vslit_chart_sector_upper α him.le]
    unfold vslitChartSector
    rw [ite_eq_right (not_le.mpr hw'im), hnw, harg, ← hφ]
    have h1 : α / Real.pi * ψ = α + φ := by rw [hψ, vslit_rot_div_mul_pi_add hα0.ne']
    rw [h1, ← hwinv_exp, show ((α + φ : ℝ) : ℂ) * I = (α : ℂ) * I + (φ : ℂ) * I by
      push_cast; ring, Complex.exp_add]
    have hcancel : exp (-((α : ℂ) * I)) * exp ((α : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc exp (-((α : ℂ) * I)) * ((t₂ : ℂ) * ((‖w'‖ : ℂ) * (exp ((α : ℂ) * I) * exp ((φ : ℂ) * I))))
        = (t₂ : ℂ) * ((‖w'‖ : ℂ) * ((exp (-((α : ℂ) * I)) * exp ((α : ℂ) * I)) * exp ((φ : ℂ) * I))) := by ring
      _ = (t₂ : ℂ) * ((‖w'‖ : ℂ) * exp ((φ : ℂ) * I)) := by rw [hcancel, one_mul]

/-- **Exact area equality for the curved-arc V-slit competitor on `closedBall 0 3`.** -/
theorem vslit_rot_comp_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U₀ : ℂ → M} {C : ℝ≥0} (hU : ∀ x y, riemannianEDistOf g (U₀ x) (U₀ y) ≤ (C : ℝ≥0∞) * edist x y)
    {wrot : ℂ} {α t₂ : ℝ} {θt : ℝ → ℝ}
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (ht₂ : 0 < t₂)
    (hwexp : exp ((α : ℂ) * I) = wrot) (hwn : ‖wrot‖ = 1)
    (hθcont : ContinuousOn θt (Ici 0)) (hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4))
    (hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))))
    (hnull : volume ((fun s : ℝ => (s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) '' Ioo 0 t₂) = 0) :
    riemannianArea g (vslitRotComp U₀ wrot α θt t₂) (closedBall 0 3) =
      riemannianArea g (U₀ ∘ vslitRotScale α t₂) (closedBall 0 3) := by
  have hw0 : wrot ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwinv : ‖wrot⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
  obtain ⟨Ks, hKs⟩ := vslit_rot_scale_lipschitz hα0 hα2 ht₂
  obtain ⟨Ki, hKi⟩ := vslit_rot_scaleInv_lipschitz hα0 hα2 ht₂
  have hWupLip := vslit_rot_wUp_lipschitz g hU hα0 hα2 ht₂ hwexp hwn hθcont hθend hsmall hdouble hKs
  have hWdnLip := vslit_rot_wDn_lipschitz g hU hα0 hα2 ht₂ hwexp hwn hθcont hθend hsmall hdouble hKs
  set Uup : ℂ → M := vslitRotWUp U₀ wrot α θt t₂ ∘ vslitChartReflectUp
  set Udn : ℂ → M := vslitRotWDn U₀ wrot α θt t₂ ∘ vslitChartReflectDn
  set Us : ℂ → M := U₀ ∘ vslitRotScale α t₂
  have hUupLip : ∀ x y, riemannianEDistOf g (Uup x) (Uup y) ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Uup x) (Uup y)
        ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist (vslitChartReflectUp x) (vslitChartReflectUp y) :=
          hWupLip _ _ (vslit_chart_reflectUp_im x) (vslit_chart_reflectUp_im y)
      _ ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectUp_lipschitz x y
      _ = ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by simp
  have hUdnLip : ∀ x y, riemannianEDistOf g (Udn x) (Udn y) ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Udn x) (Udn y)
        ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist (vslitChartReflectDn x) (vslitChartReflectDn y) :=
          hWdnLip _ _ (vslit_chart_reflectDn_im x) (vslit_chart_reflectDn_im y)
      _ ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectDn_lipschitz x y
      _ = ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by simp
  have hUsLip : ∀ x y, riemannianEDistOf g (Us x) (Us y) ≤ ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Us x) (Us y)
        ≤ (C : ℝ≥0∞) * edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := hU _ _
      _ ≤ (C : ℝ≥0∞) * ((Ks : ℝ≥0∞) * edist x y) := by gcongr; exact hKs x y
      _ = ((C * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
  -- Step 1: reduce LHS via `vslit_chart_halfGlue_area`
  have hglue : riemannianArea g (vslitRotComp U₀ wrot α θt t₂) (closedBall 0 3) =
      riemannianArea g Uup (ball 0 3 ∩ {w : ℂ | 0 < w.im}) +
      riemannianArea g Udn (ball 0 3 ∩ {w : ℂ | w.im < 0}) :=
    vslit_chart_halfGlue_area g hWupLip hWdnLip (fun x hx => vslit_rot_real_agree hθend hx)
      (fun x hx0 hx1 => vslit_rot_foldUp hα0 hα2 ht₂ hwexp hw0 hsmall hdouble hx0 hx1)
      (fun x hx0 hx1 => vslit_rot_foldDn hα0 hα2 ht₂ hwexp hw0 hsmall hdouble hx0 hx1)
  -- Null sets: curves Γ₁, Γ₂ pulled back to `w`-plane, plus `sphere 0 1`
  set Γ₁ : Set ℂ := (fun s : ℝ => (s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) '' Ioo 0 t₂
  set Γ₂ : Set ℂ := (fun z : ℂ => wrot * z) '' Γ₁
  have hwLip : LipschitzWith 1 (fun z : ℂ => wrot * z) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hwn, one_mul]
  have hnull₂ : volume Γ₂ = 0 := volume_image_eq_zero_of_lipschitz hwLip hnull
  have hnullW : volume (vslitRotScaleInv α t₂ '' (Γ₁ ∪ Γ₂) ∪ sphere (0 : ℂ) 1) = 0 :=
    measure_union_null
      (volume_image_eq_zero_of_lipschitz hKi (measure_union_null hnull hnull₂))
      (Measure.addHaar_sphere volume (0 : ℂ) 1)
  -- The 6 pairwise disjoint open sets
  have hgUpC : Continuous (vslitRotGUp α θt t₂) := vslit_rot_gUp_continuous ht₂.le hθcont
  have hgDnC : Continuous (vslitRotGDn α θt t₂) := vslit_rot_gDn_continuous ht₂.le hθcont
  set A₁ : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im ∧ 0 < w.re ∧ vslitRotGUp α θt t₂ w < 0}
  set A₂ : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im ∧ w.re < 0 ∧ vslitRotGUp α θt t₂ w < 0}
  set A₀ : Set ℂ := {w : ℂ | ‖w‖ < 3 ∧ 0 < w.im ∧ (1 < ‖w‖ ∨ 0 < vslitRotGUp α θt t₂ w)}
  set B₁ : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ w.im < 0 ∧ 0 < w.re ∧ 0 < vslitRotGDn α θt t₂ w}
  set B₂ : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ w.im < 0 ∧ w.re < 0 ∧ 0 < vslitRotGDn α θt t₂ w}
  set B₀ : Set ℂ := {w : ℂ | ‖w‖ < 3 ∧ w.im < 0 ∧ (1 < ‖w‖ ∨ vslitRotGDn α θt t₂ w < 0)}
  have oA₁ : IsOpen A₁ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt hgUpC continuous_const)))
  have oA₂ : IsOpen A₂ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt hgUpC continuous_const)))
  have oA₀ : IsOpen A₀ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const continuous_norm).union (isOpen_lt continuous_const hgUpC)))
  have oB₁ : IsOpen B₁ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const hgDnC)))
  have oB₂ : IsOpen B₂ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const hgDnC)))
  have oB₀ : IsOpen B₀ := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const continuous_norm).union (isOpen_lt hgDnC continuous_const)))
  -- Upper a.e. partition
  have haeUp : (ball (0 : ℂ) 3 ∩ {w : ℂ | 0 < w.im}) =ᵐ[volume] (A₁ ∪ A₂) ∪ A₀ := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnullW] with w hw
    constructor
    · rintro ⟨hb, him⟩
      change 0 < w.im at him
      have h3 : ‖w‖ < 3 := mem_ball_zero_iff.mp hb
      have hne1 : ‖w‖ ≠ 1 := fun h => hw (Or.inr (mem_sphere_zero_iff_norm.mpr h))
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · rcases lt_trichotomy (vslitRotGUp α θt t₂ w) 0 with hgn | hg0 | hgp
        · have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
          rcases lt_trichotomy w.re 0 with hr | hr | hr
          · exact Or.inl (Or.inr ⟨hlt1, him, hr, hgn⟩)
          · exfalso; linarith [vslit_rot_gUp_pos_of_re_zero hα0 ht₂ hsmall hw0 him.le hr]
          · exact Or.inl (Or.inl ⟨hlt1, him, hr, hgn⟩)
        · exfalso
          have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
          have hs_mem : t₂ * ‖w‖ ∈ Ioo 0 t₂ := ⟨mul_pos ht₂ (norm_pos_iff.mpr hw0), by nlinarith⟩
          apply hw; left
          refine ⟨vslitRotScale α t₂ w, ?_, vslit_rot_scale_left_inv hα0 hα2 ht₂ w⟩
          rcases vslit_rot_gUp_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him.le hg0 with
              ⟨_, hsc⟩ | ⟨_, hsc⟩
          · left; exact ⟨t₂ * ‖w‖, hs_mem, hsc.symm⟩
          · right; exact ⟨(t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I),
              ⟨t₂ * ‖w‖, hs_mem, rfl⟩, hsc.symm⟩
        · exact Or.inr ⟨h3, him, Or.inr hgp⟩
      · exact Or.inr ⟨h3, him, Or.inl hgt1⟩
    · rintro ((⟨h1, him, _, _⟩ | ⟨h1, him, _, _⟩) | ⟨h3, him, _⟩)
      · exact ⟨mem_ball_zero_iff.mpr (by linarith), him⟩
      · exact ⟨mem_ball_zero_iff.mpr (by linarith), him⟩
      · exact ⟨mem_ball_zero_iff.mpr h3, him⟩
  -- Lower a.e. partition
  have haeDn : (ball (0 : ℂ) 3 ∩ {w : ℂ | w.im < 0}) =ᵐ[volume] (B₁ ∪ B₂) ∪ B₀ := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnullW] with w hw
    constructor
    · rintro ⟨hb, him⟩
      change w.im < 0 at him
      have h3 : ‖w‖ < 3 := mem_ball_zero_iff.mp hb
      have hne1 : ‖w‖ ≠ 1 := fun h => hw (Or.inr (mem_sphere_zero_iff_norm.mpr h))
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · rcases lt_trichotomy (vslitRotGDn α θt t₂ w) 0 with hgn | hg0 | hgp
        · exact Or.inr ⟨h3, him, Or.inr hgn⟩
        · exfalso
          have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
          have hs_mem : t₂ * ‖w‖ ∈ Ioo 0 t₂ := ⟨mul_pos ht₂ (norm_pos_iff.mpr hw0), by nlinarith⟩
          apply hw; left
          refine ⟨vslitRotScale α t₂ w, ?_, vslit_rot_scale_left_inv hα0 hα2 ht₂ w⟩
          rcases vslit_rot_gDn_zero_iff hα0 hα2 ht₂ hwexp hsmall hw0 him.le hg0 with
              ⟨_, hsc⟩ | ⟨_, hsc⟩
          · left; exact ⟨t₂ * ‖w‖, hs_mem, hsc.symm⟩
          · right; exact ⟨(t₂ * ‖w‖ : ℝ) * exp (((θt (t₂ * ‖w‖) : ℝ) : ℂ) * I),
              ⟨t₂ * ‖w‖, hs_mem, rfl⟩, hsc.symm⟩
        · have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
          rcases lt_trichotomy w.re 0 with hr | hr | hr
          · exact Or.inl (Or.inr ⟨hlt1, him, hr, hgp⟩)
          · exfalso; linarith [vslit_rot_gDn_neg_of_re_zero hα2 ht₂ hsmall hw0 him.le hr]
          · exact Or.inl (Or.inl ⟨hlt1, him, hr, hgp⟩)
      · exact Or.inr ⟨h3, him, Or.inl hgt1⟩
    · rintro ((⟨h1, him, _, _⟩ | ⟨h1, him, _, _⟩) | ⟨h3, him, _⟩)
      · exact ⟨mem_ball_zero_iff.mpr (by linarith), him⟩
      · exact ⟨mem_ball_zero_iff.mpr (by linarith), him⟩
      · exact ⟨mem_ball_zero_iff.mpr h3, him⟩
  -- Disjointness
  have dA12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun w h1 h2 => by linarith [h1.2.2.1, h2.2.2.1]
  have dA120 : Disjoint (A₁ ∪ A₂) A₀ := Set.disjoint_left.mpr fun w h1 h2 => by
    rcases h1 with h | h <;> rcases h2.2.2 with h' | h' <;> linarith [h.1, h.2.2.2]
  have dB12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun w h1 h2 => by linarith [h1.2.2.1, h2.2.2.1]
  have dB120 : Disjoint (B₁ ∪ B₂) B₀ := Set.disjoint_left.mpr fun w h1 h2 => by
    rcases h1 with h | h <;> rcases h2.2.2 with h' | h' <;> linarith [h.1, h.2.2.2]
  -- Bi-Lipschitz area transport helper
  have hprecomp : ∀ (c : ℂ), ‖c‖ = 1 → ∀ (O : Set ℂ), IsOpen O →
      riemannianArea g (fun w => U₀ (c * vslitRotScale α t₂ w)) O =
        riemannianArea g U₀ ((fun w => c * vslitRotScale α t₂ w) '' O) := by
    intro c hc O hO
    have hφLip : LipschitzOnWith Ks (fun w => c * vslitRotScale α t₂ w) O :=
      LipschitzOnWith.of_dist_le_mul fun a _ b _ => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul]
        simpa [dist_eq_norm] using hKs.dist_le_mul a b
    have hrev : ∀ x ∈ O, ∀ y ∈ O,
        edist x y ≤ (Ki : ℝ≥0∞) * edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) := by
      intro x _ y _
      have hmul : edist (c * vslitRotScale α t₂ x) (c * vslitRotScale α t₂ y) =
          edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul]
      rw [hmul]
      simpa only [vslit_rot_scale_left_inv hα0 hα2 ht₂] using
        hKi (vslitRotScale α t₂ x) (vslitRotScale α t₂ y)
    exact riemannianArea_precomp_on g hU hO hφLip hrev
  have hprecomp_id : ∀ (O : Set ℂ), IsOpen O →
      riemannianArea g Us O = riemannianArea g U₀ (vslitRotScale α t₂ '' O) := by
    intro O hO
    simpa only [one_mul, Us, Function.comp_def] using hprecomp 1 norm_one O hO
  -- The 6 piece equalities
  have hSwap1 := vslit_rot_crescent_swap_12 hα0 hα2 ht₂ hwexp hsmall
  have hSwap2 := vslit_rot_crescent_swap_21 hα0 hα2 ht₂ hwexp hsmall
  have hSwap1' : (fun w => wrot⁻¹ * vslitRotScale α t₂ w) '' B₂ = vslitRotScale α t₂ '' A₁ := by
    have h := congrArg (image (fun z : ℂ => wrot⁻¹ * z)) hSwap1
    rw [image_image, image_image] at h
    convert h.symm using 1
    congr 1; funext w; simp [← mul_assoc, inv_mul_cancel₀ hw0]
  have hSwap2' : (fun w => wrot * vslitRotScale α t₂ w) '' B₁ = vslitRotScale α t₂ '' A₂ := by
    have h := congrArg (image (fun z : ℂ => wrot * z)) hSwap2
    rw [image_image, image_image] at h
    convert h.symm using 1
    congr 1; funext w; simp [← mul_assoc, mul_inv_cancel₀ hw0]
  have eqA₁ : riemannianArea g Uup A₁ = riemannianArea g Us B₂ := by
    rw [riemannianArea_congr_on_open g oA₁ (u := Uup) (v := fun w => U₀ (wrot * vslitRotScale α t₂ w))
      (fun w hw => by
        simp only [Uup, Function.comp_apply, vslit_chart_reflectUp_of_nonneg hw.2.1.le,
          vslitRotWUp, hw.1.le, hw.2.2.1.le, hw.2.2.2, and_self, ↓reduceIte]),
      hprecomp wrot hwn A₁ oA₁, hSwap1, ← hprecomp_id B₂ oB₂]
  have eqA₂ : riemannianArea g Uup A₂ = riemannianArea g Us B₁ := by
    rw [riemannianArea_congr_on_open g oA₂ (u := Uup) (v := fun w => U₀ (wrot⁻¹ * vslitRotScale α t₂ w))
      (fun w hw => by
        simp only [Uup, Function.comp_apply, vslit_chart_reflectUp_of_nonneg hw.2.1.le,
          vslitRotWUp, hw.1.le, not_le.mpr hw.2.2.1, hw.2.2.2, and_self, ↓reduceIte]),
      hprecomp wrot⁻¹ hwinv A₂ oA₂, hSwap2, ← hprecomp_id B₁ oB₁]
  have eqA₀ : riemannianArea g Uup A₀ = riemannianArea g Us A₀ :=
    riemannianArea_congr_on_open g oA₀ (fun w hw => by
      simp only [Uup, Us, Function.comp_apply, vslit_chart_reflectUp_of_nonneg hw.2.1.le, vslitRotWUp]
      rcases hw.2.2 with h1 | hg
      · simp [not_le.mpr h1]
      · simp [not_lt.mpr hg.le])
  have eqB₁ : riemannianArea g Udn B₁ = riemannianArea g Us A₂ := by
    rw [riemannianArea_congr_on_open g oB₁ (u := Udn) (v := fun w => U₀ (wrot * vslitRotScale α t₂ w))
      (fun w hw => by
        simp only [Udn, Function.comp_apply, vslit_chart_reflectDn_of_nonpos hw.2.1.le,
          vslitRotWDn, hw.1.le, hw.2.2.1.le, hw.2.2.2, and_self, ↓reduceIte]),
      hprecomp wrot hwn B₁ oB₁, hSwap2', ← hprecomp_id A₂ oA₂]
  have eqB₂ : riemannianArea g Udn B₂ = riemannianArea g Us A₁ := by
    rw [riemannianArea_congr_on_open g oB₂ (u := Udn) (v := fun w => U₀ (wrot⁻¹ * vslitRotScale α t₂ w))
      (fun w hw => by
        simp only [Udn, Function.comp_apply, vslit_chart_reflectDn_of_nonpos hw.2.1.le,
          vslitRotWDn, hw.1.le, not_le.mpr hw.2.2.1, hw.2.2.2, and_self, ↓reduceIte]),
      hprecomp wrot⁻¹ hwinv B₂ oB₂, hSwap1', ← hprecomp_id A₁ oA₁]
  have eqB₀ : riemannianArea g Udn B₀ = riemannianArea g Us B₀ :=
    riemannianArea_congr_on_open g oB₀ (fun w hw => by
      simp only [Udn, Us, Function.comp_apply, vslit_chart_reflectDn_of_nonpos hw.2.1.le, vslitRotWDn]
      rcases hw.2.2 with h1 | hg
      · simp [not_le.mpr h1]
      · simp [not_lt.mpr hg.le])
  -- Sum up using integrability on `ball 0 3`
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 3)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hIup := integrableOn_riemannianAreaDensity_of_lipschitz g hUupLip (ball 0 3)
  have hIdn := integrableOn_riemannianAreaDensity_of_lipschitz g hUdnLip (ball 0 3)
  have hIs := integrableOn_riemannianAreaDensity_of_lipschitz g hUsLip (ball 0 3)
  have subA₁ : A₁ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr (by linarith [hw.1])
  have subA₂ : A₂ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr (by linarith [hw.1])
  have subA₀ : A₀ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr hw.1
  have subB₁ : B₁ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr (by linarith [hw.1])
  have subB₂ : B₂ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr (by linarith [hw.1])
  have subB₀ : B₀ ⊆ ball (0 : ℂ) 3 := fun w hw => mem_ball_zero_iff.mpr hw.1
  have splitUp : ∀ (f : ℂ → M), IntegrableOn (riemannianAreaDensity g f) (ball 0 3) →
      riemannianArea g f (ball 0 3 ∩ {w : ℂ | 0 < w.im}) =
        riemannianArea g f A₁ + riemannianArea g f A₂ + riemannianArea g f A₀ := by
    intro f hf
    unfold riemannianArea
    rw [setIntegral_congr_set haeUp,
      setIntegral_union dA120 oA₀.measurableSet
        ((hf.mono_set subA₁).union (hf.mono_set subA₂)) (hf.mono_set subA₀),
      setIntegral_union dA12 oA₂.measurableSet (hf.mono_set subA₁) (hf.mono_set subA₂)]
  have splitDn : ∀ (f : ℂ → M), IntegrableOn (riemannianAreaDensity g f) (ball 0 3) →
      riemannianArea g f (ball 0 3 ∩ {w : ℂ | w.im < 0}) =
        riemannianArea g f B₁ + riemannianArea g f B₂ + riemannianArea g f B₀ := by
    intro f hf
    unfold riemannianArea
    rw [setIntegral_congr_set haeDn,
      setIntegral_union dB120 oB₀.measurableSet
        ((hf.mono_set subB₁).union (hf.mono_set subB₂)) (hf.mono_set subB₀),
      setIntegral_union dB12 oB₂.measurableSet (hf.mono_set subB₁) (hf.mono_set subB₂)]
  have haeBall : ball (0 : ℂ) 3 =ᵐ[volume]
      (ball 0 3 ∩ {w : ℂ | 0 < w.im}) ∪ (ball 0 3 ∩ {w : ℂ | w.im < 0}) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp tube_vslit_null_im] with w hw
    constructor
    · intro hb
      rcases lt_or_gt_of_ne (show w.im ≠ 0 from hw) with hi | hi
      · exact Or.inr ⟨hb, hi⟩
      · exact Or.inl ⟨hb, hi⟩
    · rintro (h | h) <;> exact h.1
  have hRHS : riemannianArea g Us (closedBall 0 3) =
      riemannianArea g Us (ball 0 3 ∩ {w : ℂ | 0 < w.im}) +
      riemannianArea g Us (ball 0 3 ∩ {w : ℂ | w.im < 0}) := by
    rw [riemannianArea_closedBall_eq_ball]
    unfold riemannianArea
    rw [setIntegral_congr_set haeBall,
      setIntegral_union (Set.disjoint_left.mpr fun w h1 h2 =>
          by linarith [show 0 < w.im from h1.2, show w.im < 0 from h2.2])
        (isOpen_ball.measurableSet.inter (isOpen_lt Complex.continuous_im continuous_const).measurableSet)
        (hIs.mono_set inter_subset_left) (hIs.mono_set inter_subset_left)]
  rw [hglue, hRHS, splitUp Uup hIup, splitDn Udn hIdn, splitUp Us hIs, splitDn Us hIs,
    eqA₁, eqA₂, eqA₀, eqB₁, eqB₂, eqB₀]
  ring

end RotProperties

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vslit_rot_theta_continuousOn
#print axioms TwoAxisHelicoid.vslit_rot_scale_left_inv
#print axioms TwoAxisHelicoid.vslit_rot_scale_right_inv
#print axioms TwoAxisHelicoid.vslit_rot_scale_lipschitz
#print axioms TwoAxisHelicoid.vslit_rot_scaleInv_lipschitz
#print axioms TwoAxisHelicoid.vslit_rot_comp_lipschitz
#print axioms TwoAxisHelicoid.vslit_rot_comp_of_three_le
#print axioms TwoAxisHelicoid.vslit_rot_comp_image
#print axioms TwoAxisHelicoid.vslit_rot_comp_area