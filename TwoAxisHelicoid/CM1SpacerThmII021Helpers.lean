import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.CM1SpacerIsometry
import TwoAxisHelicoid.CM1SpacerLemmaII38Glue
import TwoAxisHelicoid.SpacerThmII021
import TwoAxisHelicoid.CurvatureScaleDilation

/-!
# Node H4 (Helpers): MVT Bounds, Angle-Centered Escape, Even-`π` Gradient Reset & Trapped Presence

Reusable surface-level helpers for `CM1SpacerThmII021.lean`:
1. `cm1_thmII021_mvt_height`: preserves `|u w| ≤ r₂ / 2 + ε * exp w.re` radially with zero loss.
2. `cm1_thmII021_mvt_angle_gap`: bounds `k`-turn separation `|u (w + k * 2πi) - u w| ≤ 2π k ε exp w.re`.
3. `cm1_thmII021_escape_shift_angle`: moves `CM1SpacerEscape` along a constant-radius angular arc
   inside an `AlmostFlatMultigraph` to `θ = 0`.
4. `cm1_thmII021_reset_even_pi`: applies `spacer_thmII021_gradient_reset_step` to the rescaled
   even-`2π`-shifted log-graph `ũ(ζ) = (1 / r_base) * u_M (ζ + log r_base + (2π k) i)` (zero
   rotation, exact `minimal_chart_curvature_scale_positive_dilation`!) to reset
   `|fderiv ℝ u_M w d| ≤ spacerThmII021Tau0 τ_eff * exp w.re * ‖d‖`.
5. `cm1_thmII021_base_trapped_presence`: propagates `CM1SpacerVerticalPresence` along the base
   sheet `(Ψ_M, u_M)` via `cm1_spacer_sector_trapped_walls` + shrunk `TrappedScale` at `‖z‖ / 128`
   to discharge `hpres_M` for `cm1_spacer_lemmaII38_advance`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Radial height MVT, angular gap MVT, and angular escape shift -/

/-- Radial MVT preserving `|u w| ≤ r₂ / 2 + ε * exp w.re` from `(r₂, R_old)` to `(r₂, R_new)`
whenever `|∂_r u| ≤ ε * exp w.re` on `(r₀, R_new)` with `r₂ < r₀ < R_old < R_new`. -/
theorem cm1_thmII021_mvt_height
    {u : ℂ → ℝ} {r₂ r₀ R_old R_new θ₁ θ₂ ε : ℝ}
    (hr₂ : 0 < r₂) (hr0 : r₂ < r₀) (hRold : r₀ < R_old) (hRnew : R_old < R_new)
    (hsm : ∀ w ∈ cm1LogBand r₀ R_new θ₁ θ₂, ContDiffAt ℝ ∞ u w)
    (hsl : ∀ w ∈ cm1LogBand r₀ R_new θ₁ θ₂, ∀ d : ℂ, |fderiv ℝ u w d| ≤ ε * Real.exp w.re * ‖d‖)
    (hht_old : ∀ w ∈ cm1LogBand r₂ R_old θ₁ θ₂, |u w| ≤ r₂ / 2 + ε * Real.exp w.re) :
    ∀ w ∈ cm1LogBand r₂ R_new θ₁ θ₂, |u w| ≤ r₂ / 2 + ε * Real.exp w.re := by
  intro w hw
  by_cases hlt : w.re < Real.log R_old
  · exact hht_old w ⟨hw.1, hlt, hw.2.2⟩
  · push Not at hlt
    set r_anc : ℝ := (r₀ + R_old) / 2
    have hranc_gt : r₀ < r_anc := by dsimp only [r_anc]; linarith only [hRold]
    have hranc_lt : r_anc < R_old := by dsimp only [r_anc]; linarith only [hRold]
    have hranc_pos : 0 < r_anc := hr₂.trans (hr0.trans hranc_gt)
    set r_w : ℝ := Real.exp w.re
    have hrw_ge : R_old ≤ r_w := by
      dsimp only [r_w]; rw [← Real.exp_log (hr₂.trans (hr0.trans hRold))]
      exact Real.exp_le_exp.mpr hlt
    have hrw_lt : r_w < R_new := by
      dsimp only [r_w]; rw [← Real.exp_log (hr₂.trans (hr0.trans (hRold.trans hRnew)))]
      exact Real.exp_lt_exp.mpr hw.2.1
    let g : ℝ → ℝ := fun t => u ((Real.log t : ℂ) + (w.im : ℂ) * I)
    have hg_maps : ∀ t ∈ Icc r_anc r_w,
        (Real.log t : ℂ) + (w.im : ℂ) * I ∈ cm1LogBand r₀ R_new θ₁ θ₂ := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hranc_pos ht.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact Real.log_lt_log (hr₂.trans hr0) (lt_of_lt_of_le hranc_gt ht.1)
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact Real.log_lt_log ht_pos (lt_of_le_of_lt ht.2 hrw_lt)
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact hw.2.2.1
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact hw.2.2.2
    have hg_deriv : ∀ t ∈ Icc r_anc r_w,
        DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ ε := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hranc_pos ht.1
      have hlog_d : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) + (w.im : ℂ) * I) ((t⁻¹ : ℝ) : ℂ) t :=
        ((Real.hasDerivAt_log ht_pos.ne').ofReal_comp).add_const _
      have hcomp : HasDerivAt g (fderiv ℝ u ((Real.log t : ℂ) + (w.im : ℂ) * I) ((t⁻¹ : ℝ) : ℂ)) t :=
        (((hsm _ (hg_maps t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlog_d)
      refine ⟨hcomp.differentiableAt, ?_⟩
      rw [hcomp.deriv, Real.norm_eq_abs]
      have h1 := hsl _ (hg_maps t ht) ((t⁻¹ : ℝ) : ℂ)
      have hre : ((Real.log t : ℂ) + (w.im : ℂ) * I).re = Real.log t := by simp
      rw [hre, Real.exp_log ht_pos, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)] at h1
      have hcancel : ε * t * t⁻¹ = ε := by field_simp [ht_pos.ne']
      linarith only [h1, hcancel]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Icc r_anc r_w)
      (fun t ht => (hg_deriv t ht).1) (fun t ht => (hg_deriv t ht).2)
      (convex_Icc r_anc r_w) ⟨le_rfl, hranc_lt.le.trans hrw_ge⟩ ⟨hranc_lt.le.trans hrw_ge, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show |r_w - r_anc| = r_w - r_anc from abs_of_nonneg (by linarith only [hranc_lt, hrw_ge])] at hmvt
    have hgw : g r_w = u w := by
      dsimp only [g, r_w]; congr 1; rw [Real.log_exp]; exact Complex.re_add_im w
    have hanc_in : (Real.log r_anc : ℂ) + (w.im : ℂ) * I ∈ cm1LogBand r₂ R_old θ₁ θ₂ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact Real.log_lt_log hr₂ (hr0.trans hranc_gt)
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        exact Real.log_lt_log hranc_pos hranc_lt
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact hw.2.2.1
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        exact hw.2.2.2
    have hanc_ht := hht_old _ hanc_in
    have hanc_exp : Real.exp ((Real.log r_anc : ℂ) + (w.im : ℂ) * I).re = r_anc := by
      have : ((Real.log r_anc : ℂ) + (w.im : ℂ) * I).re = Real.log r_anc := by simp
      rw [this, Real.exp_log hranc_pos]
    rw [hanc_exp] at hanc_ht
    rw [hgw] at hmvt
    have htri := abs_add_le (u w - g r_anc) (g r_anc)
    simp only [sub_add_cancel] at htri
    change |u w| ≤ r₂ / 2 + ε * r_w
    have : ε * (r_w - r_anc) + (r₂ / 2 + ε * r_anc) = r₂ / 2 + ε * r_w := by ring
    linarith only [htri, hmvt, hanc_ht, this]

/-- Angular MVT: a slope bound `≤ ε * exp w.re` on a `cm1LogBand` bounds any `k`-turn height
difference by `2π * k * ε * exp w.re`. -/
theorem cm1_thmII021_mvt_angle_gap
    {u : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ ε : ℝ} (hε0 : 0 ≤ ε)
    (hsm : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ContDiffAt ℝ ∞ u w)
    (hsl : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ∀ d : ℂ, |fderiv ℝ u w d| ≤ ε * Real.exp w.re * ‖d‖)
    {w : ℂ} {k : ℕ} (hw : w ∈ cm1LogBand r₁ r₂ θ₁ θ₂)
    (hwk : w + (k : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₁ r₂ θ₁ θ₂) :
    |u (w + (k : ℂ) * logarithmicGraphStep) - u w| ≤
      2 * Real.pi * (k : ℝ) * ε * Real.exp w.re := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (C := ε * Real.exp w.re)
    (s := segment ℝ w (w + (k : ℂ) * logarithmicGraphStep))
    (fun z hz => (hsm z ((cm1LogBand_convex r₁ r₂ θ₁ θ₂).segment_subset hw hwk hz)).differentiableAt (by simp))
    (fun z hz => by
      have hz_re : z.re = w.re := by
        obtain ⟨a, b, _, _, hab, rfl⟩ := hz
        have hstep_re : ((k : ℂ) * logarithmicGraphStep).re = 0 := by
          simp [logarithmicGraphStep]
        simp only [add_re, smul_re, smul_eq_mul, hstep_re, add_zero]
        rw [← add_mul, hab, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => by
        rw [Real.norm_eq_abs]; have := hsl z ((cm1LogBand_convex r₁ r₂ θ₁ θ₂).segment_subset hw hwk hz) d
        rwa [hz_re] at this)
    (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs, add_sub_cancel_left] at h1
  have hnorm : ‖(k : ℂ) * logarithmicGraphStep‖ = 2 * Real.pi * (k : ℝ) := by
    unfold logarithmicGraphStep
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  rw [hnorm] at h1
  have hcomm : ε * Real.exp w.re * (2 * Real.pi * (k : ℝ)) = 2 * Real.pi * (k : ℝ) * ε * Real.exp w.re := by ring
  linarith only [h1, hcomm]

/-- Moves a `CM1SpacerEscape` witness along a constant-radius circular arc inside a continuous
horizontal lift `Ψ` on `cm1LogBand r₂ r_E θ₁ θ₂` to angle `θ_target ∈ (θ₁, θ₂)`. -/
theorem cm1_thmII021_escape_shift_angle
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {r₂ r_E θ₁ θ₂ θ_target : ℝ}
    (hr₂ : 0 < r₂) (hrE : r₂ < r_E)
    (hcont : ContinuousOn Ψ (cm1LogBand r₂ r_E θ₁ θ₂))
    (hproj : ∀ w ∈ cm1LogBand r₂ r_E θ₁ θ₂,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ w)) = Complex.exp w)
    {w_η : ℂ} (hwη : w_η ∈ cm1LogBand r₂ r_E θ₁ θ₂)
    (hθt_lo : θ₁ < θ_target) (hθt_hi : θ_target < θ₂)
    (hesc : CM1SpacerEscape ctx r_E (Ψ w_η : ℂ)) :
    CM1SpacerEscape ctx r_E (Ψ ((w_η.re : ℂ) + (θ_target : ℂ) * I) : ℂ) := by
  obtain ⟨K, hKconn, hwK, ⟨e, heK, heSph⟩, hKball, hKNear, hKrad⟩ := hesc
  let seg : ℝ → ℂ := fun θ => (w_η.re : ℂ) + (θ : ℂ) * I
  let arc : ℝ → ℂ := fun θ => (Ψ (seg θ) : ℂ)
  set a := min w_η.im θ_target
  set b := max w_η.im θ_target
  have hmaps : MapsTo seg (Icc a b) (cm1LogBand r₂ r_E θ₁ θ₂) := by
    intro θ hθ
    have hre : (seg θ).re = w_η.re := by simp [seg]
    have him : (seg θ).im = θ := by simp [seg]
    exact ⟨by rw [hre]; exact hwη.1, by rw [hre]; exact hwη.2.1,
      by rw [him]; exact lt_of_lt_of_le (lt_min hwη.2.2.1 hθt_lo) hθ.1,
      by rw [him]; exact lt_of_le_of_lt hθ.2 (max_lt hwη.2.2.2 hθt_hi)⟩
  have hseg_cont : Continuous seg := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have harc_cont : ContinuousOn arc (Icc a b) :=
    continuous_subtype_val.comp_continuousOn (hcont.comp hseg_cont.continuousOn hmaps)
  set A : Set ℂ := arc '' Icc a b
  have hAconn : IsPreconnected A := (convex_Icc a b).isPreconnected.image arc harc_cont
  have hwη_A : (Ψ w_η : ℂ) ∈ A :=
    ⟨w_η.im, ⟨min_le_left _ _, le_max_left _ _⟩, by
      dsimp only [arc, seg]; congr 2; exact Complex.re_add_im w_η⟩
  have htg_A : (Ψ ((w_η.re : ℂ) + (θ_target : ℂ) * I) : ℂ) ∈ A :=
    ⟨θ_target, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
  have hA_ball : A ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨θ, _, rfl⟩; exact barrierRegularLocus_inside ctx.Q (Ψ (seg θ)).2
  refine ⟨K ∪ A, hKconn.union' ⟨(Ψ w_η : ℂ), hwK, hwη_A⟩ hAconn, Or.inr htg_A,
    ⟨e, Or.inl heK, heSph⟩, union_subset hKball (hA_ball.trans ball_subset_closedBall), ?_, ?_⟩
  · rintro z ⟨hzK | hzA, hzSph⟩
    · exact hKNear ⟨hzK, hzSph⟩
    · have hlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hA_ball hzA
      have heq : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hzSph
      linarith only [hlt, heq]
  · rintro z (hzK | ⟨θ, hθ, rfl⟩)
    · exact hKrad z hzK
    · have hp := hproj (seg θ) (hmaps hθ)
      change ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ (seg θ)))‖ ≤ r_E
      rw [hp, Complex.norm_exp]
      have hre : (seg θ).re = w_η.re := by simp [seg]
      rw [hre, ← Real.exp_log (hr₂.trans hrE)]
      exact (Real.exp_lt_exp.mpr hwη.2.1).le

/-! ## 2. Even-`2π` rescaled gradient reset (`cm1_thmII021_reset_even_pi`) -/

/-- Exact equivalence between `‖gradientResetLogGrad u ζ‖ ≤ c` and directional log-slope
`∀ d, |fderiv ℝ u ζ d| ≤ c * exp ζ.re * ‖d‖`. -/
theorem cm1_thmII021_logGrad_le_iff {u : ℂ → ℝ} {ζ : ℂ} {c : ℝ}
    (hc : 0 ≤ c) :
    ‖gradientResetLogGrad u ζ‖ ≤ c ↔
      ∀ d : ℂ, |fderiv ℝ u ζ d| ≤ c * Real.exp ζ.re * ‖d‖ := by
  have hexp_pos : 0 < Real.exp ζ.re := Real.exp_pos ζ.re
  have hnorm_div : ‖gradientResetLogGrad u ζ‖ = ‖gradientResetCartGrad u ζ‖ / Real.exp ζ.re := by
    unfold gradientResetLogGrad
    rw [norm_div, Complex.norm_conj, Complex.norm_exp]
  have hfd_apply : ∀ d : ℂ, fderiv ℝ u ζ d =
      d.re * (gradientResetCartGrad u ζ).re + d.im * (gradientResetCartGrad u ζ).im := by
    intro d
    have hdecomp : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold gradientResetCartGrad graphSlope
    simp
  rw [hnorm_div, div_le_iff₀ hexp_pos]
  constructor
  · intro hbound d
    rw [hfd_apply d]
    have hcs : |d.re * (gradientResetCartGrad u ζ).re + d.im * (gradientResetCartGrad u ζ).im| ≤
        ‖d‖ * ‖gradientResetCartGrad u ζ‖ := by
      have hsq1 : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsq2 : ‖gradientResetCartGrad u ζ‖ ^ 2 =
          (gradientResetCartGrad u ζ).re ^ 2 + (gradientResetCartGrad u ζ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hcs_sq : (d.re * (gradientResetCartGrad u ζ).re + d.im * (gradientResetCartGrad u ζ).im) ^ 2 ≤
          (‖d‖ * ‖gradientResetCartGrad u ζ‖) ^ 2 := by
        rw [mul_pow, hsq1, hsq2]
        nlinarith only [sq_nonneg (d.re * (gradientResetCartGrad u ζ).im -
          d.im * (gradientResetCartGrad u ζ).re)]
      exact abs_le_of_sq_le_sq hcs_sq (mul_nonneg (norm_nonneg d) (norm_nonneg _))
    have hmul : ‖d‖ * ‖gradientResetCartGrad u ζ‖ ≤ ‖d‖ * (c * Real.exp ζ.re) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg d)
    linarith only [hcs, hmul]
  · intro hdir
    set g := gradientResetCartGrad u ζ
    have hval : fderiv ℝ u ζ g = ‖g‖ ^ 2 := by
      rw [hfd_apply g, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 := hdir g
    rw [hval, abs_of_nonneg (sq_nonneg ‖g‖)] at h1
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0]; positivity
    · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      nlinarith only [h1, hgpos]

/-- **Even-`2π` rescaled gradient reset**: resets `|fderiv ℝ u w d| ≤ spacerThmII021Tau0 τ * exp w.re * ‖d‖`
on `[r_base, r_top] × [2π k, 2π (k + 1)]` directly via `spacer_thmII021_gradient_reset_step` and
`minimal_chart_curvature_scale_positive_dilation` (zero spatial rotation because `exp (2π k i) = 1`!). -/
theorem cm1_thmII021_reset_even_pi
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ}
    {r_lo r_hi r_base r_top θ_lo θ_hi τ : ℝ} {k : ℤ}
    (hr_lo : 0 < r_lo) (hτ : 0 < τ)
    (hr_base_lo : r_lo < r_base * Real.exp (-1))
    (hr_base_le : r_base ≤ r_top)
    (hr_top_hi : r_top * Real.exp 1 < r_hi)
    (hθ_lo : θ_lo < (k : ℝ) * (2 * Real.pi) - 1)
    (hθ_hi : (k : ℝ) * (2 * Real.pi) + 2 * Real.pi + 1 < θ_hi)
    (hcont : ContinuousOn Ψ (cm1LogBand r_lo r_hi θ_lo θ_hi))
    (hgr : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hsm : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, ContDiffAt ℝ ∞ u w)
    (hmin : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (hsl : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      ∀ d : ℂ, |fderiv ℝ u w d| ≤ (1 / 2 : ℝ) * Real.exp w.re * ‖d‖)
    (hord : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      w + logarithmicGraphStep ∈ cm1LogBand r_lo r_hi θ_lo θ_hi →
      u w < u (w + logarithmicGraphStep))
    (hstart : ∀ d : ℂ,
      |fderiv ℝ u ((Real.log r_base : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) d| ≤
        (2 * spacerThmII021Eps1 τ) * r_base * ‖d‖)
    (hcurv : ∀ w : ℂ, Real.log r_base ≤ w.re → w.re ≤ Real.log r_top →
      (k : ℝ) * (2 * Real.pi) ≤ w.im → w.im ≤ (k : ℝ) * (2 * Real.pi) + 2 * Real.pi →
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ w) * Real.exp w.re ≤
        spacerThmII021Eps1 τ)
    (hsep : ∀ t ∈ Icc r_base r_top,
      |u ((Real.log t : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep) -
        u ((Real.log t : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)| ≤
        4 * Real.pi * spacerThmII021Eps1 τ * r_base * Real.sqrt (t / r_base)) :
    ∀ w : ℂ, Real.log r_base ≤ w.re → w.re ≤ Real.log r_top →
      (k : ℝ) * (2 * Real.pi) ≤ w.im → w.im ≤ (k : ℝ) * (2 * Real.pi) + 2 * Real.pi →
      ∀ d : ℂ, |fderiv ℝ u w d| ≤ spacerThmII021Tau0 τ * Real.exp w.re * ‖d‖ := by
  have hr_base_pos : 0 < r_base := by
    have h1 := hr_lo.trans hr_base_lo
    have h2 : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith only [h1, h2]
  have hr_top_pos : 0 < r_top := hr_base_pos.trans_le hr_base_le
  set L : ℝ := Real.log (r_top / r_base)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hr_base_pos).mpr hr_base_le)
  set c_sh : ℂ := (Real.log r_base : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I
  let u' : ℂ → ℝ := fun ζ => (1 / r_base) * u (ζ + c_sh)
  have hexp_sh : ∀ ζ : ℂ, Complex.exp (ζ + c_sh) = (r_base : ℂ) * Complex.exp ζ := fun ζ => by
    dsimp only [c_sh]
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_base_pos]
    have h2pi : Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
      have h1 : ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) = (k : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [h1, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [h2pi, mul_one, mul_comm]
  have hlog_eq : ∀ ζ : ℂ, logarithmicGraph u' ζ = (1 / r_base) • logarithmicGraph u (ζ + c_sh) := fun ζ => by
    ext j; fin_cases j
    · simp [logarithmicGraph, hexp_sh]
      field_simp [hr_base_pos.ne']
    · simp [logarithmicGraph, hexp_sh]
      field_simp [hr_base_pos.ne']
    · simp [logarithmicGraph, u']
  have hcol_maps : ∀ ζ ∈ gradientResetAppCollar L, ζ + c_sh ∈ cm1LogBand r_lo r_hi θ_lo θ_hi := by
    intro ζ hζ
    have hre : (ζ + c_sh).re = ζ.re + Real.log r_base := by simp [c_sh]
    have him : (ζ + c_sh).im = ζ.im + (k : ℝ) * (2 * Real.pi) := by simp [c_sh]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : Real.log r_lo < Real.log (r_base * Real.exp (-1)) := Real.log_lt_log hr_lo hr_base_lo
      rw [Real.log_mul hr_base_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      rw [hre]; linarith only [hζ.1, h1]
    · have h1 : Real.log (r_top * Real.exp 1) < Real.log r_hi :=
        Real.log_lt_log (by positivity) hr_top_hi
      rw [Real.log_mul hr_top_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      have hL_eq : L + Real.log r_base = Real.log r_top := by
        dsimp only [L]; rw [Real.log_div hr_top_pos.ne' hr_base_pos.ne']; ring
      rw [hre]; linarith only [hζ.2.1, h1, hL_eq]
    · rw [him]; linarith only [hζ.2.2.1, hθ_lo]
    · rw [him]; linarith only [hζ.2.2.2, hθ_hi]
  have hcol_open : IsOpen (gradientResetAppCollar L) := by
    unfold gradientResetAppCollar
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hsm' : ∀ ζ ∈ gradientResetAppCollar L, ContDiffAt ℝ ∞ u' ζ := fun ζ hζ =>
    contDiffAt_const.mul ((hsm _ (hcol_maps ζ hζ)).comp ζ (contDiffAt_id.add contDiffAt_const))
  have hmin' : ∀ ζ ∈ gradientResetAppCollar L, coordinateMeanCurvature (logarithmicGraph u') ζ = 0 := fun ζ hζ => by
    have hre := minimal_surface_reparametrization (f := fun z => z + c_sh)
      ((logarithmicGraph_contDiffAt (hsm _ (hcol_maps ζ hζ))).of_le (by norm_num))
      ((contDiffAt_id (n := (2 : WithTop ℕ∞))).add contDiffAt_const) (hmin _ (hcol_maps ζ hζ))
    have hdil := coordinate_minimal_dilation_translation (Y := fun z => logarithmicGraph u (z + c_sh))
      (a := 1 / r_base) (by positivity) 0 hre
    have hgerm : logarithmicGraph u' =ᶠ[𝓝 ζ] fun z => (1 / r_base) • (logarithmicGraph u (z + c_sh) - 0) :=
      Filter.Eventually.of_forall fun z => by dsimp only; rw [sub_zero, hlog_eq z]
    rwa [coordinateMeanCurvature_congr hgerm]
  have hfd_u' : ∀ ζ ∈ gradientResetAppCollar L, ∀ d : ℂ,
      fderiv ℝ u' ζ d = (1 / r_base) * fderiv ℝ u (ζ + c_sh) d := fun ζ hζ d => by
    have h1 := (((hsm _ (hcol_maps ζ hζ)).differentiableAt (by simp)).hasFDerivAt.comp ζ
      ((hasFDerivAt_id ζ).add_const c_sh)).const_mul (1 / r_base)
    have h2 : fderiv ℝ u' ζ = (1 / r_base) • ((fderiv ℝ u (ζ + c_sh)).comp (ContinuousLinearMap.id ℝ ℂ)) :=
      h1.fderiv
    rw [h2]; simp
  have hsl' : ∀ ζ ∈ gradientResetAppCollar L, ‖gradientResetLogGrad u' ζ‖ ≤ 1 / 2 := fun ζ hζ => by
    rw [cm1_thmII021_logGrad_le_iff (by norm_num)]
    intro d
    rw [hfd_u' ζ hζ d, abs_mul, abs_of_pos (by positivity : 0 < 1 / r_base)]
    have h1 := hsl _ (hcol_maps ζ hζ) d
    have hre : (ζ + c_sh).re = ζ.re + Real.log r_base := by simp [c_sh]
    rw [hre, Real.exp_add, Real.exp_log hr_base_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / r_base)
    have hsimp : 1 / r_base * (1 / 2 * (Real.exp ζ.re * r_base) * ‖d‖) = 1 / 2 * Real.exp ζ.re * ‖d‖ := by
      field_simp [hr_base_pos.ne']
    linarith only [hmul, hsimp]
  have hord' : ∀ ζ ∈ gradientResetAppSlitCollar L, u' ζ < u' (ζ + logarithmicGraphStep) := fun ζ hζ => by
    have h1 : ζ ∈ gradientResetAppCollar L := ⟨hζ.1, hζ.2.1, hζ.2.2.1, by linarith only [hζ.2.2.2, Real.pi_pos]⟩
    have h2 : ζ + logarithmicGraphStep ∈ gradientResetAppCollar L := by
      have hre : (ζ + logarithmicGraphStep).re = ζ.re := by simp [logarithmicGraphStep]
      have him : (ζ + logarithmicGraphStep).im = ζ.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      exact ⟨by rw [hre]; exact hζ.1, by rw [hre]; exact hζ.2.1,
        by rw [him]; linarith only [hζ.2.2.1, Real.pi_pos], by rw [him]; linarith only [hζ.2.2.2]⟩
    have ho := hord (ζ + c_sh) (hcol_maps ζ h1) (by
      have heq : ζ + c_sh + logarithmicGraphStep = ζ + logarithmicGraphStep + c_sh := by ring
      rw [heq]; exact hcol_maps _ h2)
    have heq : ζ + c_sh + logarithmicGraphStep = ζ + logarithmicGraphStep + c_sh := by ring
    rw [heq] at ho
    exact mul_lt_mul_of_pos_left ho (by positivity)
  have hstart' : ‖gradientResetLogGrad u' 0‖ ≤ 2 * spacerThmII021Eps1 τ := by
    have h0_col : (0 : ℂ) ∈ gradientResetAppCollar L :=
      ⟨by simp, by simp; linarith only [hL], by simp, by simp; linarith only [Real.pi_pos]⟩
    rw [cm1_thmII021_logGrad_le_iff (by linarith only [spacerThmII021Eps1_pos hτ])]
    intro d
    rw [hfd_u' 0 h0_col d, zero_add, abs_mul, abs_of_pos (by positivity : 0 < 1 / r_base)]
    have h1 := hstart d
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / r_base)
    have hsimp : 1 / r_base * (2 * spacerThmII021Eps1 τ * r_base * ‖d‖) =
        2 * spacerThmII021Eps1 τ * Real.exp (0 : ℂ).re * ‖d‖ := by
      simp only [zero_re, Real.exp_zero, mul_one]; field_simp [hr_base_pos.ne']
    linarith only [hmul, hsimp]
  -- Curvature on `gradientResetRect L` via `minimal_chart_curvature_scale_positive_dilation`!
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ
      ctx.core ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  have hcurv' : ∀ ζ ∈ gradientResetRect L,
      Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u') ζ ≤ spacerThmII021Eps1 τ := by
    intro ζ hζ
    have hζ_col : ζ ∈ gradientResetAppCollar L := gradient_reset_app_rect_subset_collar hζ
    let X_sh : ℂ → Fin 3 → ℝ := logarithmicGraph u ∘ fun z => z + c_sh
    let e_col := OpenPartialHomeomorph.ofSet (gradientResetAppCollar L) hcol_open
    have hX_comp : X_sh ∘ e_col.symm = X_sh := funext fun z => by
      simp [e_col]
    have hreg_sh_plain : ∀ z ∈ gradientResetAppCollar L,
        ContDiffAt ℝ ∞ X_sh z ∧ Function.Injective (fderiv ℝ X_sh z) := fun z hz_col => by
      refine ⟨(logarithmicGraph_contDiffAt (hsm _ (hcol_maps z hz_col))).comp z
          (contDiffAt_id.add contDiffAt_const), ?_⟩
      have hfd := (((logarithmicGraph_contDiffAt (hsm _ (hcol_maps z hz_col))).differentiableAt (by simp)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).add_const c_sh)).fderiv
      change Function.Injective (fderiv ℝ (logarithmicGraph u ∘ fun x => id x + c_sh) z)
      rw [hfd, ContinuousLinearMap.comp_id]
      exact logarithmicGraph_immersion ((hsm _ (hcol_maps z hz_col)).differentiableAt (by simp))
    have hreg_sh : RegularImmersionChart X_sh e_col := fun z hz => by
      rw [hX_comp]; exact hreg_sh_plain z hz
    have hmin_sh_plain : coordinateMeanCurvature X_sh ζ = 0 :=
      minimal_surface_reparametrization (f := fun z => z + c_sh)
        ((logarithmicGraph_contDiffAt (hsm _ (hcol_maps ζ hζ_col))).of_le (by norm_num))
        ((contDiffAt_id (n := (2 : WithTop ℕ∞))).add contDiffAt_const) (hmin _ (hcol_maps ζ hζ_col))
    have hmin_sh : coordinateMeanCurvature (X_sh ∘ e_col.symm) ζ = 0 := by
      rw [hX_comp]; exact hmin_sh_plain
    have hdil := minimal_chart_curvature_scale_positive_dilation hreg_sh hζ_col hmin_sh
      (a := 1 / r_base) (by positivity) 0
    have hcs_eq1 : chartCurvatureScale (logarithmicGraph u') ζ = chartCurvatureScale X_sh ζ * r_base := by
      have hfun : ((fun q => (1 / r_base) • (X_sh q - 0)) ∘ e_col.symm) = logarithmicGraph u' :=
        funext fun z => by
          simp only [Function.comp_apply, e_col, OpenPartialHomeomorph.ofSet_symm,
            OpenPartialHomeomorph.ofSet_apply, sub_zero]
          exact (hlog_eq z).symm
      rw [hfun, hX_comp, div_div_eq_mul_div, div_one] at hdil
      exact hdil
    -- Identify `chartCurvatureScale X_sh ζ = surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ (ζ + c_sh))`
    let φ_sh : ℂ → barrierRegularLocus ctx.Q := fun x => Ψ (x + c_sh)
    have hreg_par : ∀ z ∈ gradientResetAppCollar L,
        ContDiffAt ℝ ∞ (regularLocusCartesian ctx.Q ∘ φ_sh) z ∧
        Function.Injective (fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ_sh) z) := fun z hz => by
      have hgerm_z : regularLocusCartesian ctx.Q ∘ φ_sh =ᶠ[𝓝 z] X_sh :=
        Filter.eventually_of_mem (hcol_open.mem_nhds hz) fun x hx => hgr _ (hcol_maps x hx)
      exact ⟨(hreg_sh_plain z hz).1.congr_of_eventuallyEq hgerm_z,
        by rw [hgerm_z.fderiv_eq]; exact (hreg_sh_plain z hz).2⟩
    have hφ_cont : ContinuousAt φ_sh ζ :=
      (hcont.continuousAt ((cm1LogBand_isOpen _ _ _ _).mem_nhds (hcol_maps ζ hζ_col))).comp
        (f := fun x => x + c_sh) (continuous_id.add continuous_const).continuousAt
    have hpar := continuous_minimal_parameter_curvature_scale regX minimalX hcol_open hζ_col
      hφ_cont hreg_par
    have hgerm_ζ : X_sh =ᶠ[𝓝 ζ] regularLocusCartesian ctx.Q ∘ φ_sh :=
      Filter.eventually_of_mem (hcol_open.mem_nhds hζ_col) fun x hx => (hgr _ (hcol_maps x hx)).symm
    have hmin_par : coordinateMeanCurvature (regularLocusCartesian ctx.Q ∘ φ_sh) ζ = 0 := by
      rw [coordinateMeanCurvature_congr hgerm_ζ.symm]
      exact hmin_sh_plain
    have hcs_eq2 : chartCurvatureScale X_sh ζ =
        surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ (ζ + c_sh)) := by
      have hpar' : chartCurvatureScale (regularLocusCartesian ctx.Q ∘ φ_sh) ζ =
          surfaceCurvatureScale (regularLocusCartesian ctx.Q) (φ_sh ζ) := hpar
      change chartCurvatureScale X_sh ζ = surfaceCurvatureScale (regularLocusCartesian ctx.Q) (φ_sh ζ)
      rw [← hpar']
      exact local_minimal_curvature_scale_of_change (X := X_sh)
        (Y := regularLocusCartesian ctx.Q ∘ φ_sh) (k := id)
        hcol_open hcol_open hreg_sh_plain hreg_par
        hζ_col hζ_col hmin_sh_plain hmin_par hgerm_ζ contDiffAt_id
    have hre_w : (ζ + c_sh).re = ζ.re + Real.log r_base := by simp [c_sh]
    have him_w : (ζ + c_sh).im = ζ.im + (k : ℝ) * (2 * Real.pi) := by simp [c_sh]
    have hL_eq : L + Real.log r_base = Real.log r_top := by
      dsimp only [L]; rw [Real.log_div hr_top_pos.ne' hr_base_pos.ne']; ring
    have hc := hcurv (ζ + c_sh) (by rw [hre_w]; linarith only [hζ.1])
      (by rw [hre_w]; linarith only [hζ.2.1, hL_eq])
      (by rw [him_w]; linarith only [hζ.2.2.1])
      (by rw [him_w]; linarith only [hζ.2.2.2])
    rw [hre_w, Real.exp_add, Real.exp_log hr_base_pos] at hc
    rw [hcs_eq1, hcs_eq2]
    have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hκ0 : 0 ≤ surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ (ζ + c_sh)) *
        (Real.exp ζ.re * r_base) := by unfold surfaceCurvatureScale chartCurvatureScale; positivity
    have hmul : surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ (ζ + c_sh)) *
        (Real.exp ζ.re * r_base) ≤
        Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ (ζ + c_sh)) *
        (Real.exp ζ.re * r_base) := by nlinarith only [hsqrt2_ge1, hκ0]
    linarith only [hmul, hc]
  have hsep' : ∀ s ∈ Icc (0 : ℝ) L, |u' ((s : ℂ) + 2 * Real.pi * I) - u' s| ≤
      4 * Real.pi * spacerThmII021Eps1 τ * Real.exp (s / 2) := by
    intro s hs
    set t := r_base * Real.exp s
    have ht_lo : r_base ≤ t := by
      dsimp only [t]; nlinarith only [hr_base_pos, Real.one_le_exp hs.1]
    have ht_hi : t ≤ r_top := by
      dsimp only [t]
      have h1 : Real.exp s ≤ r_top / r_base := by
        rw [← Real.exp_log (div_pos hr_top_pos hr_base_pos)]; exact Real.exp_le_exp.mpr hs.2
      exact (le_div_iff₀ hr_base_pos).mp h1 |> fun h => by linarith only [h]
    have hlog_t : Real.log t = s + Real.log r_base := by
      dsimp only [t]; rw [Real.log_mul hr_base_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have h1 := hsep t ⟨ht_lo, ht_hi⟩
    have hpt1 : (s : ℂ) + c_sh = (Real.log t : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
      dsimp only [c_sh]; rw [hlog_t]; push_cast; ring
    have hpt2 : ((s : ℂ) + 2 * Real.pi * I) + c_sh =
        (Real.log t : ℂ) + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep := by
      dsimp only [c_sh, logarithmicGraphStep]; rw [hlog_t]; push_cast; ring
    have hsqrt_eq : Real.sqrt (t / r_base) = Real.exp (s / 2) := by
      have : t / r_base = Real.exp s := by dsimp only [t]; field_simp [hr_base_pos.ne']
      rw [this, ← Real.sqrt_sq (Real.exp_pos (s / 2)).le, sq, ← Real.exp_add, add_halves]
    rw [hsqrt_eq] at h1
    dsimp only [u']; rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / r_base), hpt1, hpt2]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / r_base)
    have hsimp : 1 / r_base * (4 * Real.pi * spacerThmII021Eps1 τ * r_base * Real.exp (s / 2)) =
        4 * Real.pi * spacerThmII021Eps1 τ * Real.exp (s / 2) := by field_simp [hr_base_pos.ne']
    linarith only [hmul, hsimp]
  -- Apply `spacer_thmII021_gradient_reset_step` and translate back to `u`!
  have hreset := spacer_thmII021_gradient_reset_step hτ hL hsm' hmin' hsl' (Or.inl hord')
    hstart' hcurv' hsep'
  intro w hw1 hw2 hw3 hw4 d
  set ζ := w - c_sh
  have hζ_rect : ζ ∈ gradientResetRect L := by
    have hre : ζ.re = w.re - Real.log r_base := by simp [ζ, c_sh]
    have him : ζ.im = w.im - (k : ℝ) * (2 * Real.pi) := by simp [ζ, c_sh]
    have hL_eq : L = Real.log r_top - Real.log r_base := Real.log_div hr_top_pos.ne' hr_base_pos.ne'
    exact ⟨by rw [hre]; linarith only [hw1], by rw [hre, hL_eq]; linarith only [hw2],
      by rw [him]; linarith only [hw3], by rw [him]; linarith only [hw4]⟩
  have hζ_col : ζ ∈ gradientResetAppCollar L := gradient_reset_app_rect_subset_collar hζ_rect
  have hlg := (cm1_thmII021_logGrad_le_iff (spacerThmII021Tau0_pos hτ).le).mp (hreset ζ hζ_rect) d
  rw [hfd_u' ζ hζ_col d, sub_add_cancel, abs_mul, abs_of_pos (by positivity : 0 < 1 / r_base)] at hlg
  have hre : ζ.re = w.re - Real.log r_base := by simp [ζ, c_sh]
  rw [hre, Real.exp_sub, Real.exp_log hr_base_pos] at hlg
  have hmul := mul_le_mul_of_nonneg_left hlg hr_base_pos.le
  have hsimp1 : r_base * (1 / r_base * |fderiv ℝ u w d|) = |fderiv ℝ u w d| := by field_simp [hr_base_pos.ne']
  have hsimp2 : r_base * (spacerThmII021Tau0 τ * (Real.exp w.re / r_base) * ‖d‖) =
      spacerThmII021Tau0 τ * Real.exp w.re * ‖d‖ := by field_simp [hr_base_pos.ne']
  linarith only [hmul, hsimp1, hsimp2]

/-! ## 3. Base-sheet trapped presence (`cm1_thmII021_base_trapped_presence`) -/

/-- Propagates `CM1SpacerVerticalPresence` over `(r₂, r_E)` along the base sheet `(Ψ_M, u_M)` via
`cm1_spacer_sector_trapped_walls` + shrunk `TrappedScale` at `‖z‖ / 128` to discharge `hpres_M` for
`cm1_spacer_lemmaII38_advance`. -/
theorem cm1_thmII021_base_trapped_presence
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_M : ℂ → ℝ}
    {r₂ r_E R₂ α_M α_mid τ_M : ℝ} {m : ℕ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hrE_R₂ : r_E < R₂)
    (hτ0 : 0 ≤ τ_M) (hτ_le : τ_M ≤ 1 / 1600)
    (hRf : 4 * R₂ < ctx.Rf)
    (hα_lo : α_M + Real.pi / 3 ≤ α_mid)
    (hα_hi : α_mid + 3 * Real.pi + Real.pi / 3 ≤ α_M + 2 * Real.pi * (m : ℝ))
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (2 * R₂) α_M m τ_M)
    (hgap_M : ∀ w ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m →
      |u_M (w + logarithmicGraphStep) - u_M w| ≤ (1 / 12800 : ℝ) * Real.exp w.re)
    (hht_M : ∀ w ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m,
      |u_M w| ≤ r₂ / 2 + τ_M * Real.exp w.re)
    (hpres_init : CM1SpacerVerticalPresence ctx u_M r₂ r_E α_M m) :
    ∀ (r θ : ℝ), (3 / 5 : ℝ) * R₂ ≤ r → r ≤ (3 / 2 : ℝ) * R₂ →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
      ∃ y : M, ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
        u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
        ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y))) := by
  intro r θ hr1 hr2 hθ1 hθ2
  have hR₂ : 0 < R₂ := by linarith only [hr₂, h2r₂, hrE_R₂]
  set θ₀ := θ - 2 * Real.pi
  have hθ₀_lo : α_M + Real.pi / 3 ≤ θ₀ := by dsimp only [θ₀]; linarith only [hα_lo, hθ1]
  have hθ₀_hi : θ₀ + 2 * Real.pi + Real.pi / 3 ≤ α_M + 2 * Real.pi * (m : ℝ) := by
    dsimp only [θ₀]; linarith only [hα_hi, hθ2]
  obtain ⟨hwalls, hsc64, hVconn, _, _, _⟩ :=
    cm1_spacer_sector_trapped_walls ctx hr₂ hτ0 hτ_le hmg_M
      (fun w hw hw' => (hgap_M w hw hw').trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le))
      hht_M (by linarith only [hRf]) hθ₀_lo hθ₀_hi
  set U_sec := cm1PolarSector r₂ (2 * R₂) θ₀ (Real.pi / 3)
  set V_sec := cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * (2 * R₂)) θ₀ (Real.pi / 4)
  let v₁ : ℂ → ℝ := fun z => u_M (cm1SectorLog θ₀ z)
  let v₂ : ℂ → ℝ := fun z => u_M (cm1SectorLog θ₀ z + logarithmicGraphStep)
  -- Shrink `TrappedScale` from `‖z‖ / 64` to `‖z‖ / 128`!
  have hsc128 : TrappedScale ctx.Y U_sec v₁ v₂ V_sec (fun z => ‖z‖ / 128) :=
    { continuousR := (continuous_norm.div_const 128).continuousOn
      positive := fun x hx => by have : 0 < ‖x‖ := lt_trans (by positivity) hx.1; positivity
      margin := fun x hx =>
        (closedBall_subset_closedBall (by have : 0 ≤ ‖x‖ := norm_nonneg x; linarith only [this])).trans
          (hsc64.margin x hx)
      thin := fun x hx => by
        have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx.1
        have hx_log : cm1SectorLog θ₀ x ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m := by
          have hre : (cm1SectorLog θ₀ x).re = Real.log ‖x‖ := by
            unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
          have him : (cm1SectorLog θ₀ x).im = θ₀ + Complex.arg (x * Complex.exp (-((θ₀ : ℂ) * I))) := by
            unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
          exact ⟨by rw [hre]; exact Real.log_lt_log hr₂ (by linarith only [hx.1, hr₂]),
            by rw [hre]; exact Real.log_lt_log hx_pos (by linarith only [hx.2.1, hR₂]),
            by rw [him]; linarith only [(abs_lt.mp hx.2.2.2).1, hθ₀_lo, Real.pi_pos],
            by rw [him]; linarith only [(abs_lt.mp hx.2.2.2).2, hθ₀_hi, Real.pi_pos]⟩
        have hx_log2 : cm1SectorLog θ₀ x + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m := by
          have hre : (cm1SectorLog θ₀ x + logarithmicGraphStep).re = (cm1SectorLog θ₀ x).re := by
            simp [logarithmicGraphStep]
          have him : (cm1SectorLog θ₀ x + logarithmicGraphStep).im =
              θ₀ + Complex.arg (x * Complex.exp (-((θ₀ : ℂ) * I))) + 2 * Real.pi := by
            unfold cm1SectorLog logarithmicGraphStep; rw [add_im, add_im, Complex.log_im]; simp; ring
          exact ⟨by rw [hre]; exact hx_log.1, by rw [hre]; exact hx_log.2.1,
            by rw [him]; linarith only [(abs_lt.mp hx.2.2.2).1, hθ₀_lo, Real.pi_pos],
            by rw [him]; linarith only [(abs_lt.mp hx.2.2.2).2, hθ₀_hi, Real.pi_pos]⟩
        have hg := hgap_M _ hx_log hx_log2
        have hexp : Real.exp (cm1SectorLog θ₀ x).re = ‖x‖ := by
          have hre : (cm1SectorLog θ₀ x).re = Real.log ‖x‖ := by
            unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
          rw [hre, Real.exp_log hx_pos]
        rw [hexp] at hg; dsimp only [v₁, v₂]; linarith only [hg]
      proper := fun x hx =>
        IsCompact.of_isClosed_subset (hsc64.proper x hx)
          (isClosed_le ((continuous_norm.comp (coordinateToEuclidean.continuous.comp
            (ctx.continuousY.sub continuous_const)))) continuous_const)
          (fun q hq => by
            change ‖coordinateToEuclidean (ctx.Y q - wallMidpoint v₁ v₂ x)‖ ≤ 8 * (‖x‖ / 64)
            change ‖coordinateToEuclidean (ctx.Y q - wallMidpoint v₁ v₂ x)‖ ≤ 8 * (‖x‖ / 128) at hq
            have : 0 ≤ ‖x‖ := norm_nonneg x
            linarith only [hq, this]) }
  -- Seed `TrappedPresence` at `x_seed = param_disk_minp_polar ((3 / 2) * r₂, θ₀)`
  set r_seed := (3 / 2 : ℝ) * r₂
  set x_seed := param_disk_minp_polar (r_seed, θ₀)
  have hrseed_pos : 0 < r_seed := by dsimp only [r_seed]; positivity
  have hxseed_rot : x_seed * Complex.exp (-((θ₀ : ℂ) * I)) = (r_seed : ℂ) := by
    dsimp only [x_seed, param_disk_minp_polar]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hxseed_norm : ‖x_seed‖ = r_seed := by
    dsimp only [x_seed, param_disk_minp_polar]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrseed_pos.le]
  have hxseed_V : x_seed ∈ V_sec :=
    ⟨by rw [hxseed_norm]; dsimp only [r_seed]; linarith only [hr₂],
      by rw [hxseed_norm]; dsimp only [r_seed]; linarith only [hr₂, h2r₂, hrE_R₂],
      by rw [hxseed_rot]; simpa using hrseed_pos,
      by rw [hxseed_rot, Complex.arg_ofReal_of_nonneg hrseed_pos.le, abs_zero]; positivity⟩
  set w_seed : ℂ := (Real.log r_seed : ℂ) + (θ₀ : ℂ) * I
  have hwseed_exp : Complex.exp w_seed = x_seed := by
    dsimp only [w_seed, x_seed, param_disk_minp_polar]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrseed_pos]
  have hwseed_log : cm1SectorLog θ₀ x_seed = w_seed := by
    unfold cm1SectorLog; rw [hxseed_rot]; apply Complex.ext
    · rw [add_re, Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hrseed_pos.le]; simp [w_seed]
    · rw [add_im, Complex.log_im, Complex.arg_ofReal_of_nonneg hrseed_pos.le]; simp [w_seed]
  have hwseed_in : w_seed ∈ almostFlatLogRegion r₂ r_E α_M m :=
    ⟨by simp only [w_seed, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by dsimp only [r_seed]; linarith only [hr₂]),
      by simp only [w_seed, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]; exact Real.log_lt_log hrseed_pos (by dsimp only [r_seed]; linarith only [hr₂, h2r₂]),
      by simp only [w_seed, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; linarith only [hθ₀_lo, Real.pi_pos],
      by simp only [w_seed, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]; linarith only [hθ₀_hi, Real.pi_pos]⟩
  have hwseed_im2 : (w_seed + logarithmicGraphStep).im = θ₀ + 2 * Real.pi := by
    simp [w_seed, logarithmicGraphStep]
  have hwseed_in2 : w_seed + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α_M m :=
    ⟨by simpa [logarithmicGraphStep] using hwseed_in.1,
      by simpa [logarithmicGraphStep] using hwseed_in.2.1,
      by rw [hwseed_im2]; linarith only [hθ₀_lo, Real.pi_pos],
      by rw [hwseed_im2]; linarith only [hθ₀_hi, Real.pi_pos]⟩
  obtain ⟨q_seed, hq_proj, hq_lo, hq_hi⟩ := hpres_init w_seed hwseed_in hwseed_in2
  rw [hwseed_exp] at hq_proj
  have hpres_seed : TrappedPresence ctx.Y U_sec v₁ v₂ x_seed (‖x_seed‖ / 128) := by
    refine ⟨q_seed, ⟨⟨by rw [hq_proj, hxseed_norm]; dsimp only [r_seed]; linarith only [hr₂],
        by rw [hq_proj, hxseed_norm]; dsimp only [r_seed]; linarith only [hr₂, h2r₂, hrE_R₂],
        by rw [hq_proj, hxseed_rot]; simpa using hrseed_pos,
        by rw [hq_proj, hxseed_rot, Complex.arg_ofReal_of_nonneg hrseed_pos.le, abs_zero]; positivity⟩,
      by dsimp only [v₁]; rw [hq_proj, hwseed_log]; exact hq_lo,
      by dsimp only [v₂]; rw [hq_proj, hwseed_log]; exact hq_hi⟩, ?_⟩
    have hbd := physical_norm_le_radius_add_height (ctx.Y q_seed - wallMidpoint v₁ v₂ x_seed)
    have hrad : catenoidSpatialRadius (ctx.Y q_seed - wallMidpoint v₁ v₂ x_seed) = 0 := by
      change ‖spatialGraphProjection 0 1 (ctx.Y q_seed - wallMidpoint v₁ v₂ x_seed)‖ = 0
      rw [spatialGraphProjection_sub_wallMidpoint, hq_proj, sub_self, norm_zero]
    have hht_diff : |(ctx.Y q_seed - wallMidpoint v₁ v₂ x_seed) 2| ≤ (v₂ x_seed - v₁ x_seed) / 2 := by
      rw [Pi.sub_apply, wallMidpoint_height]
      have h1 : v₁ x_seed < ctx.Y q_seed 2 := by dsimp only [v₁]; rw [hwseed_log]; exact hq_lo
      have h2 : ctx.Y q_seed 2 < v₂ x_seed := by dsimp only [v₂]; rw [hwseed_log]; exact hq_hi
      rw [abs_le]; constructor <;> linarith only [h1, h2]
    have hthin := hsc128.thin x_seed hxseed_V
    have hpos_x : 0 < ‖x_seed‖ := by rw [hxseed_norm]; exact hrseed_pos
    rw [hrad, zero_add] at hbd
    have hle_abs : v₂ x_seed - v₁ x_seed ≤ |v₂ x_seed - v₁ x_seed| := le_abs_self _
    linarith only [hbd, hht_diff, hthin, hle_abs, hpos_x]
  -- Propagate to `x_tgt = param_disk_minp_polar (r, θ₀) = param_disk_minp_polar (r, θ)`!
  set x_tgt := param_disk_minp_polar (r, θ₀)
  have hr_pos : 0 < r := by linarith only [hr1, hR₂]
  have hxtgt_rot : x_tgt * Complex.exp (-((θ₀ : ℂ) * I)) = (r : ℂ) := by
    dsimp only [x_tgt, param_disk_minp_polar]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hxtgt_norm : ‖x_tgt‖ = r := by
    dsimp only [x_tgt, param_disk_minp_polar]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  have hxtgt_V : x_tgt ∈ V_sec :=
    ⟨by rw [hxtgt_norm]; linarith only [hr1, hr₂, h2r₂, hrE_R₂],
      by rw [hxtgt_norm]; linarith only [hr2, hR₂],
      by rw [hxtgt_rot]; simpa using hr_pos,
      by rw [hxtgt_rot, Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero]; positivity⟩
  have hpres_tgt := trapped_presence_connected hwalls hsc128 hVconn hxseed_V hpres_seed x_tgt hxtgt_V
  obtain ⟨y, ⟨_, hy_lo, hy_hi⟩, hy_close⟩ := hpres_tgt
  have hpol_eq : param_disk_minp_polar (r, θ) = x_tgt := by
    dsimp only [x_tgt, θ₀, param_disk_minp_polar]
    have h1 : (((θ - 2 * Real.pi : ℝ) : ℂ) * I) = ((θ : ℂ) * I) - (2 * Real.pi * I) := by push_cast; ring
    rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hdist_y : ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 := by
    have hb := horizontal_complex_projection_norm_le (ctx.Y y - wallMidpoint v₁ v₂ x_tgt)
    rw [spatialGraphProjection_sub_wallMidpoint] at hb
    rw [hxtgt_norm] at hy_close
    rw [hpol_eq]
    exact lt_of_le_of_lt hb hy_close
  have hlog_shift : cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) =
      cm1SectorLog θ₀ (spatialGraphProjection 0 1 (ctx.Y y)) + logarithmicGraphStep := by
    unfold cm1SectorLog logarithmicGraphStep; dsimp only [θ₀]
    have h1 : -(((θ - 2 * Real.pi : ℝ) : ℂ) * I) = -((θ : ℂ) * I) + (2 * Real.pi * I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    push_cast; ring
  refine ⟨y, hdist_y, ?_, ?_⟩
  · rw [hlog_shift, add_sub_cancel_right]; exact hy_lo
  · rw [hlog_shift]; exact hy_hi

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thmII021_mvt_height
#print axioms TwoAxisHelicoid.cm1_thmII021_mvt_angle_gap
#print axioms TwoAxisHelicoid.cm1_thmII021_escape_shift_angle
#print axioms TwoAxisHelicoid.cm1_thmII021_logGrad_le_iff
#print axioms TwoAxisHelicoid.cm1_thmII021_reset_even_pi
#print axioms TwoAxisHelicoid.cm1_thmII021_base_trapped_presence
