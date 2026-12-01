import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetLift

/-!
# The ray-sheet lemma A8: hypotheses and the outer part of the box

`AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c` collects the hypotheses of the
planar ray-sheet lemma (CM I Cor II.1.23, step T9) on the parameter box
`[t₀, t₁] × [s₀, s₁]`, with `t = re` along the rays and `s = im` across them:
* `F` is smooth on an open `W` containing the closed box and preserves orientation;
* every ray direction `∂_t F` is within `η ≤ 1/10` of `e^{iβ(s)}`, with `β` continuous;
* the base curve `t = t₀` lies in the closed disk of radius `c`.

On the outer box `t₀ + 2c < t < t₁` (`almost_flat_ray_sheet_*` and the
`AlmostFlatRaySheetData.*` lemmas):
* the twisted position `F e^{-iβ}` has positive real part, so
  `almostFlatRaySheetLog F β = log (F e^{-iβ}) + iβ` is a continuous logarithm of `F`;
* it is smooth, with `DF = F · DL`;
* its real part `log ‖F‖` increases along the rays;
* the derivative `DL` preserves orientation;
* beyond the inner radius `4c` its imaginary part stays within `π/6` of `β(s)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ContDiff Topology

/-- Hypotheses of the planar ray-sheet lemma on the box `[t₀, t₁] × [s₀, s₁]`. -/
structure AlmostFlatRaySheetData (F : ℂ → ℂ) (W : Set ℂ) (β : ℝ → ℝ)
    (t₀ t₁ s₀ s₁ η c : ℝ) : Prop where
  openW : IsOpen W
  closed : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W
  smooth : ContDiffOn ℝ ∞ F W
  orientation : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
    0 < (starRingEnd ℂ (fderiv ℝ F z 1) * fderiv ℝ F z I).im
  continuousβ : ContinuousOn β (Icc s₀ s₁)
  ray : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
    ‖fderiv ℝ F (polarParameterCLM (t, s)) 1 - Complex.exp ((β s : ℂ) * I)‖ ≤ η
  base : ∀ s ∈ Icc s₀ s₁, ‖F (polarParameterCLM (t₀, s))‖ ≤ c
  small : η ≤ 1 / 10
  ordered : s₀ < s₁

/-- The position turned back by the ray direction, `F e^{-iβ(s)}`. -/
def almostFlatRaySheetTwist (F : ℂ → ℂ) (β : ℝ → ℝ) (z : ℂ) : ℂ :=
  F z * starRingEnd ℂ (Complex.exp ((β z.im : ℂ) * I))

/-- The continuous logarithm `log (F e^{-iβ}) + iβ` of `F` on the outer box. -/
def almostFlatRaySheetLog (F : ℂ → ℂ) (β : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.log (almostFlatRaySheetTwist F β z) + (β z.im : ℂ) * I

theorem almost_flat_ray_sheet_point (z : ℂ) : polarParameterCLM (z.re, z.im) = z := by
  simp [Complex.re_add_im]

theorem almost_flat_ray_sheet_log_re (F : ℂ → ℂ) (β : ℝ → ℝ) (z : ℂ) :
    (almostFlatRaySheetLog F β z).re = Real.log ‖F z‖ := by
  unfold almostFlatRaySheetLog almostFlatRaySheetTwist
  rw [add_re, Complex.log_re, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I,
    mul_one]
  simp

theorem almost_flat_ray_sheet_log_im (F : ℂ → ℂ) (β : ℝ → ℝ) (z : ℂ) :
    (almostFlatRaySheetLog F β z).im = arg (almostFlatRaySheetTwist F β z) + β z.im := by
  unfold almostFlatRaySheetLog
  rw [add_im, Complex.log_im]
  simp

namespace AlmostFlatRaySheetData

variable {F : ℂ → ℂ} {W : Set ℂ} {β : ℝ → ℝ} {t₀ t₁ s₀ s₁ η c : ℝ}

theorem c_nonneg (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) : 0 ≤ c :=
  (norm_nonneg _).trans (data.base s₀ ⟨le_rfl, data.ordered.le⟩)

theorem eta_nonneg (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) (h : t₀ ≤ t₁) :
    0 ≤ η :=
  (norm_nonneg _).trans (data.ray t₀ ⟨le_rfl, h⟩ s₀ ⟨le_rfl, data.ordered.le⟩)

theorem contDiffAt (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ W) : ContDiffAt ℝ ∞ F z :=
  data.smooth.contDiffAt (data.openW.mem_nhds hz)

/-- Points of the outer box lie in the closed box and in `W`. -/
theorem outer_mem (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    z.re ∈ Icc t₀ t₁ ∧ z.im ∈ Ioo s₀ s₁ ∧ z ∈ W := by
  have hc := data.c_nonneg
  have hre : z.re ∈ Icc t₀ t₁ := ⟨by linarith [hz.1], hz.2.1.le⟩
  have him : z.im ∈ Ioo s₀ s₁ := ⟨hz.2.2.1, hz.2.2.2⟩
  refine ⟨hre, him, ?_⟩
  have h := data.closed z.re hre z.im (Ioo_subset_Icc_self him)
  rwa [almost_flat_ray_sheet_point] at h

theorem outer_subset_box (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) :
    almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ⊆ almostFlatBox t₀ t₁ s₀ s₁ := by
  intro z hz
  have hc := data.c_nonneg
  exact ⟨by linarith [hz.1], hz.2.1, hz.2.2.1, hz.2.2.2⟩

/-- Position along the rays: `‖F(t + si) - (t - t₀) e^{iβ(s)}‖ ≤ c + η (t - t₀)`. -/
theorem position (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {t s : ℝ}
    (ht : t ∈ Icc t₀ t₁) (hs : s ∈ Icc s₀ s₁) :
    ‖F (polarParameterCLM (t, s)) - ((t - t₀ : ℝ) : ℂ) * Complex.exp ((β s : ℂ) * I)‖ ≤
      c + η * (t - t₀) := by
  have segment : ∀ τ ∈ Icc t₀ t, τ ∈ Icc t₀ t₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
  have displacement := almost_flat_ray_sheet_displacement ht.1
    (fun τ hτ => (data.contDiffAt (data.closed τ (segment τ hτ) s hs)).differentiableAt
      (by simp))
    (fun τ hτ => data.ray τ (segment τ hτ) s hs)
  have baseBound := data.base s hs
  calc ‖F (polarParameterCLM (t, s)) - ((t - t₀ : ℝ) : ℂ) * Complex.exp ((β s : ℂ) * I)‖
      = ‖(F (polarParameterCLM (t, s)) - F (polarParameterCLM (t₀, s)) -
            ((t - t₀ : ℝ) : ℂ) * Complex.exp ((β s : ℂ) * I)) +
          F (polarParameterCLM (t₀, s))‖ := by
        congr 1
        ring
    _ ≤ ‖F (polarParameterCLM (t, s)) - F (polarParameterCLM (t₀, s)) -
            ((t - t₀ : ℝ) : ℂ) * Complex.exp ((β s : ℂ) * I)‖ +
          ‖F (polarParameterCLM (t₀, s))‖ := norm_add_le _ _
    _ ≤ η * (t - t₀) + c := add_le_add displacement baseBound
    _ = c + η * (t - t₀) := by ring

theorem position_at (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    ‖F z - ((z.re - t₀ : ℝ) : ℂ) * Complex.exp ((β z.im : ℂ) * I)‖ ≤ c + η * (z.re - t₀) := by
  obtain ⟨hre, him, -⟩ := data.outer_mem hz
  have h := data.position hre (Ioo_subset_Icc_self him)
  rwa [almost_flat_ray_sheet_point] at h

/-- The sector estimates on the outer box. -/
theorem outer_bounds (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    0 < (almostFlatRaySheetTwist F β z).re ∧
      0 < (starRingEnd ℂ (F z) * fderiv ℝ F z 1).re ∧
      ‖F z‖ ≤ (1 + η) * (z.re - t₀) + c ∧ (1 - η) * (z.re - t₀) - c ≤ ‖F z‖ := by
  obtain ⟨hre, him, -⟩ := data.outer_mem hz
  have speed := data.ray z.re hre z.im (Ioo_subset_Icc_self him)
  rw [almost_flat_ray_sheet_point] at speed
  unfold almostFlatRaySheetTwist
  exact almost_flat_ray_sheet_sector (Complex.norm_exp_ofReal_mul_I _) data.small data.c_nonneg
    (by linarith [hz.1]) (data.position_at hz) speed

theorem exp_log (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    Complex.exp (almostFlatRaySheetLog F β z) = F z := by
  have positive := (data.outer_bounds hz).1
  have nonzero : almostFlatRaySheetTwist F β z ≠ 0 := by
    intro h
    rw [h, zero_re] at positive
    exact lt_irrefl _ positive
  unfold almostFlatRaySheetLog
  rw [Complex.exp_add, Complex.exp_log nonzero]
  unfold almostFlatRaySheetTwist
  rw [mul_assoc, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

theorem eventually_exp_log (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    ∀ᶠ y in 𝓝 z, Complex.exp (almostFlatRaySheetLog F β y) = F y := by
  filter_upwards [(isOpen_almostFlatBox _ _ _ _).mem_nhds hz] with y hy
  exact data.exp_log hy

theorem continuousAt_log (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    ContinuousAt (almostFlatRaySheetLog F β) z := by
  obtain ⟨-, him, hW⟩ := data.outer_mem hz
  have hβ : ContinuousAt (fun y : ℂ => β y.im) z :=
    ContinuousAt.comp (f := Complex.im)
      (data.continuousβ.continuousAt (Icc_mem_nhds him.1 him.2))
      Complex.continuous_im.continuousAt
  have hof : ContinuousAt (fun y : ℂ => ((β y.im : ℝ) : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp hβ
  have hdir : ContinuousAt (fun y : ℂ => Complex.exp ((β y.im : ℂ) * I)) z :=
    (hof.mul continuousAt_const).cexp
  have htwist : ContinuousAt
      (fun y : ℂ => F y * starRingEnd ℂ (Complex.exp ((β y.im : ℂ) * I))) z :=
    (data.contDiffAt hW).continuousAt.mul (Complex.continuous_conj.continuousAt.comp hdir)
  have slit : F z * starRingEnd ℂ (Complex.exp ((β z.im : ℂ) * I)) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (data.outer_bounds hz).1)
  show ContinuousAt (fun y : ℂ => Complex.log (F y * starRingEnd ℂ
    (Complex.exp ((β y.im : ℂ) * I))) + (β y.im : ℂ) * I) z
  exact (htwist.clog slit).add (hof.mul continuousAt_const)

theorem contDiffAt_log (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    ContDiffAt ℝ ∞ (almostFlatRaySheetLog F β) z :=
  almost_flat_ray_sheet_log_contDiffAt (data.contDiffAt (data.outer_mem hz).2.2)
    (data.continuousAt_log hz) (data.eventually_exp_log hz)

theorem fderiv_log (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) (v : ℂ) :
    fderiv ℝ F z v = F z * fderiv ℝ (almostFlatRaySheetLog F β) z v :=
  almost_flat_ray_sheet_log_fderiv ((data.contDiffAt_log hz).differentiableAt (by simp))
    (data.eventually_exp_log hz) v

/-- `log ‖F‖` increases along the rays. -/
theorem log_radial_pos (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    0 < (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re := by
  have radial := (data.outer_bounds hz).2.1
  rw [data.fderiv_log hz 1, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul] at radial
  exact pos_of_mul_pos_right radial (sq_nonneg _)

/-- The logarithm preserves orientation. -/
theorem log_orientation (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) :
    0 < (starRingEnd ℂ (fderiv ℝ (almostFlatRaySheetLog F β) z 1) *
      fderiv ℝ (almostFlatRaySheetLog F β) z I).im := by
  have orient := data.orientation z (data.outer_subset_box hz)
  rw [data.fderiv_log hz 1, data.fderiv_log hz I, map_mul] at orient
  have identity : starRingEnd ℂ (F z) * starRingEnd ℂ (fderiv ℝ (almostFlatRaySheetLog F β) z 1) *
      (F z * fderiv ℝ (almostFlatRaySheetLog F β) z I) =
      ((‖F z‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (fderiv ℝ (almostFlatRaySheetLog F β) z 1) *
        fderiv ℝ (almostFlatRaySheetLog F β) z I) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul' (F z)]
    ring
  rw [identity, Complex.im_ofReal_mul] at orient
  exact pos_of_mul_pos_right orient (sq_nonneg _)

/-- Beyond the inner radius `4c` the angle stays within `π/6` of `β`. -/
theorem angle (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {z : ℂ}
    (hz : z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) (far : 4 * c ≤ ‖F z‖) :
    |(almostFlatRaySheetLog F β z).im - β z.im| ≤ Real.pi / 6 := by
  rw [almost_flat_ray_sheet_log_im, add_sub_cancel_right]
  unfold almostFlatRaySheetTwist
  exact almost_flat_ray_sheet_angle (Complex.norm_exp_ofReal_mul_I _) data.small data.c_nonneg
    (by linarith [hz.1]) (data.position_at hz) far

end AlmostFlatRaySheetData

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_log_re
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_log_im
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.position
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.outer_bounds
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.exp_log
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.contDiffAt_log
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.fderiv_log
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.log_radial_pos
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.log_orientation
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.angle
