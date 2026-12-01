import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.SpacerLemmaII38

/-!
# Node H7 (Part 1): Unified Small-Anchor Wedge Recovery & Overlapping Wedge Chains

Provides the core surface-level wedge recovery engine for CM I Lemma II.3.8-R1 with ZERO angular
shrinkage at `± N π` and ZERO `k`-dependent constant degradation across `(3/2)^k` rounds:

1. `cm1LogBand` & `cm1_spacer_escape_extend_radial`: open log-polar band helper and radial
   extension of `CM1SpacerEscape` along a horizontal multigraph lift `Ψ`.
2. Small-anchor & boundary-cap geometry for `spacerRecoveryWedge s θ₀`:
   * shifted anchor `k₀ = spacerRecoveryCenter s θ_k` (`|θ_k - θ₀| ≤ 1/16`) with diameter `≤ 2 s`,
     working at any recovery scale `R = s / (16 * K_scale)` (`1 ≤ K_scale`) with ceiling factor
     `spacerCeilingFactor (2 * K_scale)`;
   * `closedBall (spacerRecoveryCenter s θ_k) (s / 64) ⊆ spacerRecoveryWedge s θ₀` for
     `|θ_k - θ₀| ≤ 1/32`;
   * negative-`x₁` boundary-cap discharge: for `Odd N` and `|θ_k - ± N π| ≤ 3/8`,
     `k₀.re ≤ -(7 * s / 4)`, forcing `u.re ≤ -(11 * s / 8)` on the entire wedge.
3. `cm1_spacer_recovery_wedge_unified_of_TI`: unified 2-case `swept` + `ceiling` single-wedge
   recovery handling BOTH interior wedges (via straight-segment
   `param_disk_recov_lemmaII38_meets_of_joinedIn` anchored at `φstrip (2 * s, θ_k)`) AND
   boundary-cap wedges past `± N π` (via `u.re ≤ -(11 * s / 8)`), exporting compact `2 R`-balls
   directly for `spacer_recovered_lift_minimal_graph`.
4. `cm1_spacer_wedge_strip_arc_agree` & `cm1_spacer_recover_chain_up`: finite induction recovering
   a chain of `p + 1` overlapping wedges stepping by `+1/16` in angle over a log-polar lower wall,
   with automatic `TrappedPresence` and anchor transfer across both interior and boundary-cap wedges.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Open log-polar bands and radial escape extension -/

/-- Open log-polar band `{w : ℂ | Real.log r₁ < w.re < Real.log r₂ ∧ θ₁ < w.im < θ₂}`. -/
def cm1LogBand (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  {w : ℂ | Real.log r₁ < w.re ∧ w.re < Real.log r₂ ∧ θ₁ < w.im ∧ w.im < θ₂}

theorem cm1LogBand_isOpen (r₁ r₂ θ₁ θ₂ : ℝ) : IsOpen (cm1LogBand r₁ r₂ θ₁ θ₂) := by
  unfold cm1LogBand
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

theorem cm1LogBand_convex (r₁ r₂ θ₁ θ₂ : ℝ) : Convex ℝ (cm1LogBand r₁ r₂ θ₁ θ₂) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have hlt : ∀ {c u v : ℝ}, c < u → c < v → c < a * u + b * v := by
    intro c u v hu hv
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith only [hab]
      rw [hb1, zero_mul, zero_add, one_mul]; exact hv
    · have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
  have hgt : ∀ {c u v : ℝ}, u < c → v < c → a * u + b * v < c := by
    intro c u v hu hv
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith only [hab]
      rw [hb1, zero_mul, zero_add, one_mul]; exact hv
    · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
  exact ⟨by rw [hre]; exact hlt hx1 hy1, by rw [hre]; exact hgt hx2 hy2,
    by rw [him]; exact hlt hx3 hy3, by rw [him]; exact hgt hx4 hy4⟩

theorem cm1LogBand_eq_almostFlatLogRegion (r₁ r₂ α : ℝ) (N : ℕ) :
    cm1LogBand r₁ r₂ α (α + 2 * Real.pi * (N : ℝ)) = almostFlatLogRegion r₁ r₂ α N := rfl

/-- Extends a connected escape path in `{‖Π ∘ F‖ ≤ r_E}` from `Ψ w_η` to
`Ψ (Real.log s + w_η.im * I)` along the radial ray `t ↦ Ψ (Real.log t + w_η.im * I)`. -/
theorem cm1_spacer_escape_extend_radial
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {r₂ R₂ θ₁ θ₂ : ℝ}
    (hr₂ : 0 < r₂)
    (hcont : ContinuousOn Ψ (cm1LogBand r₂ R₂ θ₁ θ₂))
    (hproj : ∀ w ∈ cm1LogBand r₂ R₂ θ₁ θ₂,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ w)) = Complex.exp w)
    {r_E s : ℝ} (hrE : 0 < r_E) (hs_lo : r_E ≤ s) (hs_hi : s < R₂)
    {w_η : ℂ} (hw_re_lo : Real.log r₂ < w_η.re) (hw_re_hi : w_η.re < Real.log r_E)
    (hw_im_lo : θ₁ < w_η.im) (hw_im_hi : w_η.im < θ₂)
    (hesc : CM1SpacerEscape ctx r_E (Ψ w_η : ℂ)) :
    param_disk_recov_escape ctx.F ctx.Near s
      (Ψ ((Real.log s : ℂ) + (w_η.im : ℂ) * I) : ℂ) := by
  obtain ⟨K, hKconn, hwK, ⟨e, heK, heSph⟩, _, hKNear, hKrad⟩ := hesc
  set r₀ : ℝ := Real.exp w_η.re with hr₀def
  have hr₀_gt : r₂ < r₀ := by
    rw [hr₀def, ← Real.exp_log hr₂]
    exact Real.exp_lt_exp.mpr hw_re_lo
  have hr₀_pos : 0 < r₀ := hr₂.trans hr₀_gt
  have hr₀_lt_rE : r₀ < r_E := by
    rw [hr₀def, ← Real.exp_log hrE]
    exact Real.exp_lt_exp.mpr hw_re_hi
  have hr₀_le_s : r₀ ≤ s := hr₀_lt_rE.le.trans hs_lo
  let seg : ℝ → ℂ := fun t => (Real.log t : ℂ) + (w_η.im : ℂ) * I
  let ray : ℝ → ℂ := fun t => (Ψ (seg t) : ℂ)
  have hseg_maps : MapsTo seg (Icc r₀ s) (cm1LogBand r₂ R₂ θ₁ θ₂) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hr₀_pos ht.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [seg, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log hr₂ (lt_of_lt_of_le hr₀_gt ht.1)
    · simp only [seg, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log ht_pos (lt_of_le_of_lt ht.2 hs_hi)
    · simp only [seg, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact hw_im_lo
    · simp only [seg, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact hw_im_hi
  have hseg_cont : ContinuousOn seg (Icc r₀ s) := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hr₀_pos ht.1).ne')
  have hray_cont : ContinuousOn ray (Icc r₀ s) :=
    continuous_subtype_val.comp_continuousOn (hcont.comp hseg_cont hseg_maps)
  set E : Set ℂ := ray '' Icc r₀ s with hEdef
  have hEconn : IsPreconnected E := (convex_Icc r₀ s).isPreconnected.image ray hray_cont
  have hseg_r₀ : seg r₀ = w_η := by
    apply Complex.ext
    · simp [seg, hr₀def]
    · simp [seg]
  have hwE : (Ψ w_η : ℂ) ∈ E :=
    ⟨r₀, ⟨le_rfl, hr₀_le_s⟩, by simp only [ray, hseg_r₀]⟩
  have hsE : (Ψ ((Real.log s : ℂ) + (w_η.im : ℂ) * I) : ℂ) ∈ E :=
    ⟨s, ⟨hr₀_le_s, le_rfl⟩, rfl⟩
  have hE_ball : E ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    exact barrierRegularLocus_inside ctx.Q (Ψ (seg t)).2
  refine ⟨K ∪ E, hKconn.union' ⟨(Ψ w_η : ℂ), hwK, hwE⟩ hEconn, Or.inr hsE,
    ⟨e, Or.inl heK, heSph⟩, ?_, ?_⟩
  · rintro z ⟨hzK | hzE, hzSph⟩
    · exact hKNear ⟨hzK, hzSph⟩
    · have hlt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hE_ball hzE
      have heq : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hzSph
      linarith only [hlt, heq]
  · rintro z (hzK | ⟨t, ht, rfl⟩)
    · exact (hKrad z hzK).trans hs_lo
    · have hp := hproj (seg t) (hseg_maps ht)
      change ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ (seg t)))‖ ≤ s
      rw [hp, Complex.norm_exp]
      have hre : (seg t).re = Real.log t := by
        simp [seg]
      rw [hre, Real.exp_log (lt_of_lt_of_le hr₀_pos ht.1)]
      exact ht.2

/-! ## 2. Small-anchor, scale-`K`, and boundary-cap geometry on `spacerRecoveryWedge` -/

/-- Recovery radius `s / (16 * K_scale)` stays positive and `≤ s / 16`. -/
theorem cm1_spacer_R_bounds {s : ℝ} (hs : 0 < s) {K_scale : ℕ} (hK : 1 ≤ K_scale) :
    0 < s / (16 * (K_scale : ℝ)) ∧ s / (16 * (K_scale : ℝ)) ≤ s / 16 := by
  have hKR : (1 : ℝ) ≤ (K_scale : ℝ) := by exact_mod_cast hK
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hs, hKR]

/-- `spacerR1 R ≤ s / 64` whenever `0 < R ≤ s / 16`. -/
theorem cm1_spacerR1_le_s_div_64 {s R : ℝ} (hs : 0 < s) (hR_le : R ≤ s / 16) :
    spacerR1 R ≤ s / 64 := by
  have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  unfold spacerR1 spacerRS spacerRho
  have h1 : R / universalStableCurvatureConstant ≤ s / 16 := by
    by_cases hR0 : 0 ≤ R
    · exact (div_le_self hR0 hCS).trans hR_le
    · push Not at hR0
      have hCS0 : 0 < universalStableCurvatureConstant := by linarith only [hCS]
      have hneg : R / universalStableCurvatureConstant ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hR0.le hCS0.le
      linarith only [hneg, hs]
  nlinarith only [h1, hs]

/-- `spacerRS R ≤ s / 2` whenever `0 < R ≤ s / 16`. -/
theorem cm1_spacerRS_le_s_div_2 {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hR_le : R ≤ s / 16) :
    spacerRS R ≤ s / 2 := by
  have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  unfold spacerRS spacerRho
  have h1 : R / universalStableCurvatureConstant ≤ R := div_le_self hR.le hCS
  nlinarith only [h1, hR_le, hs]

/-- For any shifted anchor `k₀ = spacerRecoveryCenter s θ_k` with `|θ_k - θ₀| ≤ 1 / 16` and any
`0 < R ≤ s / 16`: `k₀ ∈ spacerRecoveryWedge s θ₀`, and every point of
`thickening (spacerRS R) (spacerRecoveryWedge s θ₀)` lies within distance `2 * s` of `k₀`. -/
theorem cm1_spacerRecoveryWedge_diam_shift {s θ₀ θ_k R : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hR_le : R ≤ s / 16) (hθk : |θ_k - θ₀| ≤ 1 / 16) :
    spacerRecoveryCenter s θ_k ∈ spacerRecoveryWedge s θ₀ ∧
      ∀ w ∈ thickening (spacerRS R) (spacerRecoveryWedge s θ₀),
        ‖spacerRecoveryCenter s θ_k - w‖ ≤ 2 * s := by
  have hk_mem : spacerRecoveryCenter s θ_k ∈ spacerRecoveryWedge s θ₀ :=
    (spacerRecoveryWedge_contains_arc hs (le_refl (2 * s)) (by linarith only [hs]) hθk).1
  refine ⟨hk_mem, fun w hw => ?_⟩
  obtain ⟨z, hz, hdwz⟩ := mem_thickening_iff.mp hw
  have hrSmall : spacerRS R ≤ s / 2 := cm1_spacerRS_le_s_div_2 hs hR hR_le
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  let u : ℂ := z * e
  let v : ℂ := spacerRecoveryCenter s θ_k * e
  have hv_eq : v = ((2 * s : ℝ) : ℂ) * Complex.exp (((θ_k - θ₀ : ℝ) : ℂ) * I) := by
    dsimp only [v, e, spacerRecoveryCenter]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hv_re : v.re = 2 * s * Real.cos (θ_k - θ₀) := by
    rw [hv_eq, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hv_im : v.im = 2 * s * Real.sin (θ_k - θ₀) := by
    rw [hv_eq, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hcos : (19 / 20 : ℝ) ≤ Real.cos (θ_k - θ₀) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_k - θ₀)
    have hsq : (θ_k - θ₀) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθk 2
    linarith only [h1, hsq]
  have hcos_le : Real.cos (θ_k - θ₀) ≤ 1 := Real.cos_le_one _
  have hsin : |Real.sin (θ_k - θ₀)| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hθk
  have hvre_lo : (19 / 10 : ℝ) * s ≤ v.re := by rw [hv_re]; nlinarith only [hs, hcos]
  have hvre_hi : v.re ≤ 2 * s := by rw [hv_re]; nlinarith only [hs, hcos_le]
  have hvim_abs : |v.im| ≤ (1 / 8 : ℝ) * s := by
    rw [hv_im, abs_mul, abs_of_pos (by linarith only [hs] : 0 < 2 * s)]
    nlinarith only [hs, hsin]
  have huNorm : ‖u‖ = ‖z‖ := spacer_norm_rot θ₀ z
  have hure_lo : (19 / 10 : ℝ) * s ≤ u.re := hz.1
  have hure_hi : u.re ≤ 3 * s := (Complex.re_le_norm u).trans (huNorm.le.trans hz.2.1)
  have huim_abs : |u.im| ≤ (3 / 10 : ℝ) * s := by
    have h1 : |u.im| ≤ (1 / 10 : ℝ) * u.re := hz.2.2
    linarith only [h1, hure_hi]
  have hdiff_im : |v.im - u.im| ≤ (17 / 40 : ℝ) * s := by
    have h1 := abs_sub v.im u.im
    linarith only [h1, hvim_abs, huim_abs]
  have hzk : ‖spacerRecoveryCenter s θ_k - z‖ ≤ (3 / 2 : ℝ) * s := by
    have hEq : ‖spacerRecoveryCenter s θ_k - z‖ = ‖v - u‖ := by
      rw [← spacer_norm_rot θ₀ (spacerRecoveryCenter s θ_k - z), sub_mul]
    rw [hEq]
    have hsq : ‖v - u‖ ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im]
      have himSq : (v.im - u.im) * (v.im - u.im) ≤ ((17 / 40 : ℝ) * s) ^ 2 := by
        rw [← sq, ← sq_abs (v.im - u.im)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_im 2
      nlinarith only [hvre_lo, hvre_hi, hure_lo, hure_hi, himSq, hs]
    nlinarith only [hsq, hs, norm_nonneg (v - u)]
  have htri := norm_sub_le_norm_sub_add_norm_sub (spacerRecoveryCenter s θ_k) z w
  rw [dist_eq_norm, norm_sub_rev] at hdwz
  linarith only [htri, hzk, hdwz, hrSmall]

/-- If `|θ_k - θ₀| ≤ 1 / 32`, then `closedBall (spacerRecoveryCenter s θ_k) (s / 64)` sits strictly
inside `spacerRecoveryWedge s θ₀`. -/
theorem cm1_spacerRecoveryWedge_anchor_ball_subset {s θ₀ θ_k : ℝ} (hs : 0 < s)
    (hθk : |θ_k - θ₀| ≤ 1 / 32) :
    closedBall (spacerRecoveryCenter s θ_k) (s / 64) ⊆ spacerRecoveryWedge s θ₀ := by
  intro z hz
  have hdist : ‖z - spacerRecoveryCenter s θ_k‖ ≤ s / 64 := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  let w : ℂ := z * e
  let v : ℂ := spacerRecoveryCenter s θ_k * e
  have hdiff_norm : ‖w - v‖ ≤ s / 64 := by
    have : w - v = (z - spacerRecoveryCenter s θ_k) * e := (sub_mul _ _ _).symm
    rw [this, spacer_norm_rot]
    exact hdist
  have hv_eq : v = ((2 * s : ℝ) : ℂ) * Complex.exp (((θ_k - θ₀ : ℝ) : ℂ) * I) := by
    dsimp only [v, e, spacerRecoveryCenter]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hv_re : v.re = 2 * s * Real.cos (θ_k - θ₀) := by
    rw [hv_eq, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hv_im : v.im = 2 * s * Real.sin (θ_k - θ₀) := by
    rw [hv_eq, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hcos : (99 / 100 : ℝ) ≤ Real.cos (θ_k - θ₀) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_k - θ₀)
    have hsq : (θ_k - θ₀) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθk 2
    linarith only [h1, hsq]
  have hsin : |Real.sin (θ_k - θ₀)| ≤ 1 / 32 := Real.abs_sin_le_abs.trans hθk
  have hvre : (99 / 50 : ℝ) * s ≤ v.re := by rw [hv_re]; nlinarith only [hs, hcos]
  have hvim : |v.im| ≤ (1 / 16 : ℝ) * s := by
    rw [hv_im, abs_mul, abs_of_pos (by linarith only [hs] : 0 < 2 * s)]
    nlinarith only [hs, hsin]
  have hre_diff : |w.re - v.re| ≤ s / 64 :=
    (Complex.abs_re_le_norm (w - v)).trans hdiff_norm
  have him_diff : |w.im - v.im| ≤ s / 64 :=
    (Complex.abs_im_le_norm (w - v)).trans hdiff_norm
  have hwre : (19 / 10 : ℝ) * s ≤ w.re := by
    have h1 := (abs_le.mp hre_diff).1
    linarith only [h1, hvre, hs]
  have hwim : |w.im| ≤ (5 / 64 : ℝ) * s := by
    have h1 : |w.im| ≤ |w.im - v.im| + |v.im| := by
      have := abs_add_le (w.im - v.im) v.im
      simpa only [sub_add_cancel] using this
    linarith only [h1, him_diff, hvim]
  have hznorm : ‖z‖ ≤ 3 * s := by
    have hknorm : ‖spacerRecoveryCenter s θ_k‖ = 2 * s := by
      unfold spacerRecoveryCenter
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hs])]
    have htri : ‖z‖ ≤ ‖z - spacerRecoveryCenter s θ_k‖ + ‖spacerRecoveryCenter s θ_k‖ := by
      have := norm_add_le (z - spacerRecoveryCenter s θ_k) (spacerRecoveryCenter s θ_k)
      simpa only [sub_add_cancel] using this
    linarith only [htri, hdist, hknorm, hs]
  refine ⟨hwre, hznorm, ?_⟩
  change |w.im| ≤ (1 / 10 : ℝ) * w.re
  linarith only [hwim, hwre, hs]

/-- **Boundary-cap cosine discharge**: for `Odd N` and `θ_k` within `3 / 8` of `± N π`,
`(spacerRecoveryCenter s θ_k).re ≤ -(7 * s / 4)`. -/
theorem cm1_spacerRecoveryWedge_cos_boundary_cap {s θ_k : ℝ} {N : ℕ}
    (hs : 0 < s) (oddN : Odd N)
    (hcap : |θ_k - (N : ℝ) * Real.pi| ≤ 3 / 8 ∨ |θ_k + (N : ℝ) * Real.pi| ≤ 3 / 8) :
    (spacerRecoveryCenter s θ_k).re ≤ -(7 * s / 4) := by
  have oddNZ : Odd (N : ℤ) := by
    obtain ⟨m, hm⟩ := oddN
    exact ⟨(m : ℤ), by rw [hm]; push_cast; ring⟩
  have hcos_Npi : Real.cos ((N : ℝ) * Real.pi) = -1 := by
    rw [show (N : ℝ) * Real.pi = ((N : ℤ) : ℝ) * Real.pi by rw [Int.cast_natCast]]
    exact param_disk_sep_cos_odd oddNZ
  have hsin_Npi : Real.sin ((N : ℝ) * Real.pi) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq ((N : ℝ) * Real.pi)
    rw [hcos_Npi] at hsq
    nlinarith only [hsq]
  have hre : (spacerRecoveryCenter s θ_k).re = 2 * s * Real.cos θ_k := by
    unfold spacerRecoveryCenter
    rw [mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  rw [hre]
  have hcos_le : Real.cos θ_k ≤ -(7 / 8 : ℝ) := by
    rcases hcap with hplus | hminus
    · have hdecomp : Real.cos θ_k = -Real.cos (θ_k - (N : ℝ) * Real.pi) := by
        have h1 : θ_k = (θ_k - (N : ℝ) * Real.pi) + (N : ℝ) * Real.pi := by ring
        rw [h1, Real.cos_add, hcos_Npi, hsin_Npi]; ring
      have h2 := Real.one_sub_sq_div_two_le_cos (x := θ_k - (N : ℝ) * Real.pi)
      have hsq : (θ_k - (N : ℝ) * Real.pi) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hplus 2
      linarith only [hdecomp, h2, hsq]
    · have hdecomp : Real.cos θ_k = -Real.cos (θ_k + (N : ℝ) * Real.pi) := by
        have h1 : θ_k = (θ_k + (N : ℝ) * Real.pi) - (N : ℝ) * Real.pi := by ring
        rw [h1, Real.cos_sub, hcos_Npi, hsin_Npi]; ring
      have h2 := Real.one_sub_sq_div_two_le_cos (x := θ_k + (N : ℝ) * Real.pi)
      have hsq : (θ_k + (N : ℝ) * Real.pi) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hminus 2
      linarith only [hdecomp, h2, hsq]
  nlinarith only [hs, hcos_le]

/-- **Whole-wedge negative-`x₁` confinement**: if `|θ_k - θ₀| ≤ 1 / 16` and
`(spacerRecoveryCenter s θ_k).re ≤ -(7 * s / 4)`, then EVERY `u ∈ spacerRecoveryWedge s θ₀`
satisfies `u.re ≤ -(11 * s / 8)`. -/
theorem cm1_spacerRecoveryWedge_re_le_neg_11_8_of_anchor {s θ₀ θ_k : ℝ} (hs : 0 < s)
    (hθk : |θ_k - θ₀| ≤ 1 / 16)
    (hk_re : (spacerRecoveryCenter s θ_k).re ≤ -(7 * s / 4))
    {u : ℂ} (hu : u ∈ spacerRecoveryWedge s θ₀) :
    u.re ≤ -(11 * s / 8) := by
  have hk_eq : (spacerRecoveryCenter s θ_k).re = 2 * s * Real.cos θ_k := by
    unfold spacerRecoveryCenter
    rw [mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hcos_k : Real.cos θ_k ≤ -(7 / 8 : ℝ) := by
    rw [hk_eq] at hk_re; nlinarith only [hs, hk_re]
  have hsin_k_abs : |Real.sin θ_k| ≤ 1 / 2 := by
    have hsq := Real.sin_sq_add_cos_sq θ_k
    have h1 : Real.sin θ_k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hsq, hcos_k]
    rw [← sq_abs] at h1
    nlinarith only [h1, abs_nonneg (Real.sin θ_k)]
  obtain ⟨hpolarEq, hangleBound, _⟩ := spacerRecoveryWedge_polar_angle (s := s) (θ₀ := θ₀) hs
  set θ_u : ℝ := spacerRecoveryAngle θ₀ u
  have hΔ : |θ_u - θ_k| ≤ 3 / 16 := by
    have h1 : |θ_u - θ₀| ≤ 1 / 8 := hangleBound u hu
    have h2 : θ_u - θ_k = (θ_u - θ₀) - (θ_k - θ₀) := by ring
    rw [h2]
    have h3 := abs_sub (θ_u - θ₀) (θ_k - θ₀)
    linarith only [h1, hθk, h3]
  have hcos_Δ : (31 / 32 : ℝ) ≤ Real.cos (θ_u - θ_k) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_u - θ_k)
    have hsq : (θ_u - θ_k) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    linarith only [h1, hsq]
  have hsin_Δ : |Real.sin (θ_u - θ_k)| ≤ 3 / 16 := Real.abs_sin_le_abs.trans hΔ
  have hcos_u : Real.cos θ_u ≤ -(193 / 256 : ℝ) := by
    have hadd : Real.cos θ_u =
        Real.cos θ_k * Real.cos (θ_u - θ_k) - Real.sin θ_k * Real.sin (θ_u - θ_k) := by
      have : θ_u = θ_k + (θ_u - θ_k) := by ring
      conv_lhs => rw [this]
      rw [Real.cos_add]
    have hterm1 : Real.cos θ_k * Real.cos (θ_u - θ_k) ≤ -(7 / 8 : ℝ) * (31 / 32 : ℝ) := by
      nlinarith only [hcos_k, hcos_Δ]
    have hterm2 : -(Real.sin θ_k * Real.sin (θ_u - θ_k)) ≤ (1 / 2 : ℝ) * (3 / 16 : ℝ) := by
      have hprod : |Real.sin θ_k * Real.sin (θ_u - θ_k)| ≤ (1 / 2 : ℝ) * (3 / 16 : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul hsin_k_abs hsin_Δ (abs_nonneg _) (by norm_num)
      have hneg := neg_le_abs (Real.sin θ_k * Real.sin (θ_u - θ_k))
      linarith only [hneg, hprod]
    linarith only [hadd, hterm1, hterm2]
  have hunorm_ge : (19 / 10 : ℝ) * s ≤ ‖u‖ := by
    have h1 : (u * Complex.exp (-((θ₀ : ℂ) * I))).re ≤ ‖u * Complex.exp (-((θ₀ : ℂ) * I))‖ :=
      Complex.re_le_norm _
    rw [spacer_norm_rot] at h1
    linarith only [hu.1, h1]
  have hure : u.re = ‖u‖ * Real.cos θ_u := by
    have hp := congrArg Complex.re (hpolarEq u hu)
    rw [param_disk_minp_polar_re] at hp
    exact hp.symm
  rw [hure]
  nlinarith only [hs, hunorm_ge, hcos_u]

/-! ## 3. Unified 2-case `swept` + `ceiling` single-wedge recovery -/

/-- **Unified small-anchor wedge recovery (`cm1_spacer_recovery_wedge_unified_of_TI`)**.
Works for ANY anchor `k₀ = spacerRecoveryCenter s θ_k` (`|θ_k - θ₀| ≤ 1/16`), ANY `ρ₀ ≥ 0`,
and ANY recovery scale `R = s / (16 * K_scale)` (`1 ≤ K_scale`), handling BOTH interior wedges
and negative-`x₁` boundary-cap wedges past `± N π` via a single disjunctive anchor hypothesis! -/
theorem cm1_spacer_recovery_wedge_unified_of_TI
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ω : Set ℂ} {u₁ : ℂ → ℝ}
    (smooth₁ : ∀ z ∈ Ω, ContDiffAt ℝ ∞ u₁ z)
    (minimal₁ : ∀ z ∈ Ω, MinimalGraphEquation u₁ z)
    {δw : ℝ} (nonnegativeδ : 0 ≤ δw) (smallδ : δw ≤ spacerDeltaW)
    (slope₁ : ∀ z ∈ Ω, ∀ d : ℂ, |fderiv ℝ u₁ z d| ≤ δw * ‖d‖)
    (lipschitz₁ : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (ctx.Q a : 𝔼) = wallGraphPoint u₁ z)
    {s θ₀ θ_k ρ₀ : ℝ} {K_scale : ℕ}
    (hs : 0 < s) (hK : 1 ≤ K_scale) (hρ₀ : 0 ≤ ρ₀) (hθk : |θ_k - θ₀| ≤ 1 / 16)
    (marginK : thickening (spacerRS (s / (16 * (K_scale : ℝ)))) (spacerRecoveryWedge s θ₀) ⊆ Ω)
    (room : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ ≤
        9 * spacerR1 (s / (16 * (K_scale : ℝ))) → P ∈ ctx.O)
    {φstrip : ℝ × ℝ → ℂ} {N : ℕ} (oddN : Odd N)
    (strip : param_disk_minp_strip ctx.F φstrip s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (haBound : ctx.a_slab < 5 * s / 4)
    {Mh : ℝ} (heightBound : ∀ u ∈ spacerRecoveryWedge s θ₀, |u₁ u| ≤ Mh)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near s (φstrip (s, θη)))
    {winit w₀ : ℝ}
    (hwCeil : spacerCeilingFactor (2 * (K_scale : ℝ)) * winit ≤ w₀)
    (hwStar : w₀ ≤ spacerW0Star (s / (16 * (K_scale : ℝ))))
    (hRfBound : 3 * s + Mh + w₀ + s / 8 < ctx.Rf)
    (φ₀ : ℂ → barrierRegularLocus ctx.Q)
    (continuous₀ : ContinuousOn φ₀
      (spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ_k) ρ₀))
    (initial : ∀ u ∈ spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ_k) ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian ctx.Q (φ₀ u) 2 ∧
        regularLocusCartesian ctx.Q (φ₀ u) 2 - u₁ u ≤ winit) ∧
      ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ₀ u))
    (hanchor : (spacerRecoveryCenter s θ_k).re ≤ -(7 * s / 4) ∨
      (θ_k ∈ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) ∧
        (φ₀ (spacerRecoveryCenter s θ_k) : ℂ) = φstrip (2 * s, θ_k)))
    (present : ∃ y, ctx.Y y ∈ trappedRegion
      (spacerRecoveryWedge s θ₀ ∩ closedBall (spacerRecoveryCenter s θ_k) ρ₀) u₁
      (fun z => regularLocusCartesian ctx.Q (φ₀ z) 2)) :
    let R := s / (16 * (K_scale : ℝ))
    let k₀ := spacerRecoveryCenter s θ_k
    ∃ φ : ℂ → barrierRegularLocus ctx.Q,
      ContinuousOn φ (spacerRecoveryWedge s θ₀) ∧
      EqOn φ φ₀ (spacerRecoveryWedge s θ₀ ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ spacerRecoveryWedge s θ₀,
        spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian ctx.Q (φ u) 2 ∧
        regularLocusCartesian ctx.Q (φ u) 2 - u₁ u ≤ w₀ ∧
        ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ u) ∧
        IsCompact {y : barrierRegularLocus ctx.Q |
          riemannianEDistOf (barrierRegularMetric ctx.hQ) (φ u) y ≤ ENNReal.ofReal (2 * R)}) ∧
      (∀ x, closedBall x (spacerR1 R) ⊆ spacerRecoveryWedge s θ₀ →
        TrappedPresence ctx.Y (spacerRecoveryWedge s θ₀) u₁
          (fun z => regularLocusCartesian ctx.Q (φ z) 2) x (spacerR1 R)) := by
  intro R k₀
  have hKR : (1 : ℝ) ≤ (K_scale : ℝ) := by exact_mod_cast hK
  have ⟨hRpos, hRle⟩ := cm1_spacer_R_bounds hs hK
  set s_eff : ℝ := s / (K_scale : ℝ) with hs_eff_def
  have hs_eff_pos : 0 < s_eff := by positivity
  have hR_eq : R = s_eff / 16 := by
    dsimp only [R, s_eff]; field_simp [(by linarith only [hKR] : (K_scale : ℝ) ≠ 0)]
  set K := spacerRecoveryWedge s θ₀ with hKdef
  have convK : Convex ℝ K := spacerRecoveryWedge_convex s θ₀
  have bddK : Bornology.IsBounded K := spacerRecoveryWedge_isBounded s θ₀
  obtain ⟨hk₀, hdiamK⟩ := cm1_spacerRecoveryWedge_diam_shift hs hRpos hRle hθk
  have hwInitLe : winit ≤ w₀ := by
    have h1 := spacerCeilingFactor_ge_one (2 * (K_scale : ℝ))
    have hwin0 : 0 ≤ winit := by
      have hkA₀ : k₀ ∈ K ∩ closedBall k₀ ρ₀ := ⟨hk₀, mem_closedBall_self hρ₀⟩
      linarith only [(initial k₀ hkA₀).2.1.1, (initial k₀ hkA₀).2.1.2]
    nlinarith only [h1, hwin0, hwCeil]
  have hcont₁ : ContinuousOn u₁ Ω := fun z hz => (smooth₁ z hz).continuousAt.continuousWithinAt
  have hgrad₁ : ∀ z ∈ Ω, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4 := fun z hz =>
    spacer_gradSq_le_quarter_of_slope
      (smallδ.trans (by norm_num [spacerDeltaW] : spacerDeltaW ≤ 1 / 4)) (slope₁ z hz)
  have hdiamK_eff : ∀ w ∈ thickening (spacerRS (s_eff / 16)) K,
      ‖k₀ - w‖ ≤ (2 * (K_scale : ℝ)) * s_eff := by
    intro w hw
    rw [← hR_eq] at hw
    have h1 := hdiamK w hw
    have h2 : (2 * (K_scale : ℝ)) * s_eff = 2 * s := by
      dsimp only [s_eff]; field_simp [(by linarith only [hKR] : (K_scale : ℝ) ≠ 0)]
    linarith only [h1, h2]
  have hceiling := spacer_recovery_ceiling_scale_invariant
    (fun z hz => (smooth₁ z hz).of_le (by simp)) minimal₁ hgrad₁ hs_eff_pos
    (by rwa [← hR_eq]) hk₀ hρ₀ hdiamK_eff hwCeil
  rw [← hR_eq] at hceiling
  -- Continuous & harmonic helpers for `ctx.F`
  have contF : ContinuousOn ctx.F (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := ctx.hQ
    have hcontQ : ContinuousOn (fun z => (ctx.Q z : 𝔼)) (closedBall (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  have harm₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => ctx.F w 0) z := fun z hz =>
    ((ctx.harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  have oddNZ : Odd (N : ℤ) := by
    obtain ⟨m, hm⟩ := oddN
    exact ⟨(m : ℤ), by rw [hm]; push_cast; ring⟩
  have cosEnd : ∀ θ, θ = -((N : ℝ) * Real.pi) ∨ θ = (N : ℝ) * Real.pi → Real.cos θ = -1 := by
    rintro θ (rfl | rfl)
    · rw [Real.cos_neg, show (N : ℝ) * Real.pi = ((N : ℤ) : ℝ) * Real.pi by rw [Int.cast_natCast]]
      exact param_disk_sep_cos_odd oddNZ
    · rw [show (N : ℝ) * Real.pi = ((N : ℤ) : ℝ) * Real.pi by rw [Int.cast_natCast]]
      exact param_disk_sep_cos_odd oddNZ
  -- Unified 2-case `swept` discharge
  have hswept : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus ctx.Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn ψ S →
      EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian ctx.Q (ψ u) 2 ∧
        regularLocusCartesian ctx.Q (ψ u) 2 - u₁ u ≤ w₀) →
      ∀ u ∈ S, IsCompact {y | riemannianEDistOf (barrierRegularMetric ctx.hQ) (ψ u) y ≤
        ENNReal.ofReal (2 * R)} := by
    intro S ψ convS subSK initSubS contψ eqψ betψ u huS
    have huK : u ∈ K := subSK huS
    have huNorm := spacerRecoveryWedge_norm_bounds hs huK
    have hQnorm : ‖(ctx.Q (ψ u : ℂ) : 𝔼)‖ ≤ 3 * s + Mh + w₀ := by
      have hcoord : coordinateToEuclidean (regularLocusCartesian ctx.Q (ψ u)) =
          (ctx.Q (ψ u : ℂ) : 𝔼) := surfaceEuclidean_toCartesian _
      have hle := physical_norm_le_radius_add_height (regularLocusCartesian ctx.Q (ψ u))
      rw [hcoord] at hle
      have hrad : catenoidSpatialRadius (regularLocusCartesian ctx.Q (ψ u)) = ‖u‖ := by
        change ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ u))‖ = ‖u‖
        rw [(betψ u huS).1]
      have hht : |regularLocusCartesian ctx.Q (ψ u) 2| ≤ Mh + w₀ := by
        have h1 := abs_le.mp (heightBound u huK)
        rw [abs_le]
        exact ⟨by linarith only [h1.1, (betψ u huS).2.1, (betψ u huS).2.2],
          by linarith only [h1.2, (betψ u huS).2.1, (betψ u huS).2.2]⟩
      rw [hrad] at hle
      linarith only [hle, hht, huNorm.2.1]
    set D : ℝ := min (min (s / 4) (11 * s / 8 - ctx.a_slab)) (ctx.Rf - (3 * s + Mh + w₀))
    have h2RD : 2 * R < D := by
      refine lt_min (lt_min ?_ ?_) ?_
      · linarith only [hs, hRle]
      · linarith only [hs, hRle, haBound]
      · linarith only [hs, hRle, hRfBound]
    refine spacer_compact_intrinsic_ball_of_boundary_distance ctx.hQ ctx.hReg (ψ u) hRpos.le h2RD ?_
    intro b ν hbSph hνDisk
    by_cases hbNear : b ∈ ctx.Near
    · have hF0_u : ctx.F (ψ u : ℂ) 0 = u.re := by
        have hp := congrArg Complex.re (betψ u huS).1
        simpa [CM1SpacerDiskContext.F, spatialGraphProjection, regularLocusCartesian] using hp
      by_cases hu_low : u.re ≤ -(11 * s / 8)
      · -- Case 1: `u.re ≤ -(11 * s / 8)` (covers ALL boundary-cap wedges!)
        have h3 := param_disk_sep_lemmaII38_three ctx.nearSlab
          (c := -(11 * s / 8)) (by change ctx.F (ψ u : ℂ) 0 ≤ -(11 * s / 8); rw [hF0_u]; exact hu_low) hbNear ν
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
        have h1 := min_le_left (min (s / 4) (11 * s / 8 - ctx.a_slab))
          (ctx.Rf - (3 * s + Mh + w₀))
        have h2 := min_le_right (s / 4) (11 * s / 8 - ctx.a_slab)
        linarith only [h1, h2]
      · -- Case 2: `-(11 * s / 8) < u.re` ⇒ `-(7 * s / 4) < k₀.re` AND `-(7 * s / 4) < u.re`
        have hu_high : -(11 * s / 8) < u.re := lt_of_not_ge hu_low
        have hk_not_low : ¬ k₀.re ≤ -(7 * s / 4) := fun hkle =>
          not_le_of_gt hu_high (cm1_spacerRecoveryWedge_re_le_neg_11_8_of_anchor hs hθk hkle huK)
        have hk_high : -(7 * s / 4) < k₀.re := lt_of_not_ge hk_not_low
        obtain ⟨hθk_int, hφk_eq⟩ := hanchor.resolve_left hk_not_low
        -- Straight segment `[k₀, u]` inside convex `S`
        have hkA₀ : k₀ ∈ K ∩ closedBall k₀ ρ₀ := ⟨hk₀, mem_closedBall_self hρ₀⟩
        have hkS : k₀ ∈ S := initSubS hkA₀
        have hψk_eq : (ψ k₀ : ℂ) = φstrip (2 * s, θ_k) := by
          rw [eqψ hkA₀]; exact hφk_eq
        let seg : unitInterval → ℂ := fun t => (1 - (t : ℝ)) • k₀ + (t : ℝ) • u
        have hseg_S : ∀ t : unitInterval, seg t ∈ S := fun t =>
          convS hkS huS (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
        have hseg_cont : Continuous seg :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        have hγ_cont : Continuous (fun t : unitInterval => (ψ (seg t) : ℂ)) :=
          continuous_subtype_val.comp (contψ.comp_continuous hseg_cont hseg_S)
        let γ : Path (φstrip (2 * s, θ_k)) (ψ u : ℂ) :=
          { toFun := fun t => (ψ (seg t) : ℂ)
            continuous_toFun := hγ_cont
            source' := by
              change (ψ ((1 - (0 : ℝ)) • k₀ + (0 : ℝ) • u) : ℂ) = φstrip (2 * s, θ_k)
              simp only [sub_zero, one_smul, zero_smul, add_zero]
              exact hψk_eq
            target' := by
              change (ψ ((1 - (1 : ℝ)) • k₀ + (1 : ℝ) • u) : ℂ) = (ψ u : ℂ)
              simp only [sub_self, zero_smul, one_smul, zero_add] }
        have hreach : JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧
            3 * s / 2 < ‖spatialGraphProjection 0 1 (ctx.F z)‖ ∧
            -(7 * s / 4) ≤ ctx.F z 0 ∧
            z ∉ φstrip '' (Icc (3 * s / 2) (2 * s) ×ˢ {-((N : ℝ) * Real.pi), (N : ℝ) * Real.pi})}
            (φstrip (2 * s, θ_k)) (ψ u : ℂ) := by
          refine ⟨γ, fun t => ?_⟩
          have htS : seg t ∈ S := hseg_S t
          have htK : seg t ∈ K := subSK htS
          have htNorm := spacerRecoveryWedge_norm_bounds hs htK
          have hproj_t : spatialGraphProjection 0 1 (ctx.F (ψ (seg t) : ℂ)) = seg t :=
            (betψ (seg t) htS).1
          have hF0_t : ctx.F (ψ (seg t) : ℂ) 0 = (seg t).re := by
            have hp := congrArg Complex.re hproj_t
            simpa [CM1SpacerDiskContext.F, spatialGraphProjection] using hp
          have hre_t : -(7 * s / 4) < (seg t).re := by
            have h1 : (seg t).re = (1 - (t : ℝ)) * k₀.re + (t : ℝ) * u.re := by
              simp [seg]
            rw [h1]
            have h1mt : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
            have hu_gt74 : -(7 * s / 4) < u.re := by linarith only [hs, hu_high]
            rcases h1mt.eq_or_lt with h0 | h1mt'
            · nlinarith only [h0, ht0, hsum1, hk_high, hu_gt74]
            · nlinarith only [h1mt', ht0, hsum1, hk_high, hu_gt74]
          refine ⟨barrierRegularLocus_inside ctx.Q (ψ (seg t)).2,
            by change 3 * s / 2 < ‖spatialGraphProjection 0 1 (ctx.F (ψ (seg t) : ℂ))‖; rw [hproj_t]; linarith only [hs, htNorm.1],
            by change -(7 * s / 4) ≤ ctx.F (ψ (seg t) : ℂ) 0; rw [hF0_t]; exact hre_t.le, ?_⟩
          rintro ⟨x, ⟨hx1, hx2⟩, hx_eq⟩
          have hxD : x ∈ Icc s (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
            refine ⟨⟨by linarith only [hs, hx1.1], hx1.2⟩, ?_⟩
            rcases hx2 with h | h
            · rw [h]; exact ⟨le_rfl, by nlinarith only [Real.pi_pos, Nat.cast_nonneg (α := ℝ) N]⟩
            · rw [mem_singleton_iff.mp h]
              exact ⟨by nlinarith only [Real.pi_pos, Nat.cast_nonneg (α := ℝ) N], le_rfl⟩
          have hrad_x : x.1 = ‖seg t‖ := by
            have hr := param_disk_minp_strip_radius strip hxD
            rw [hx_eq] at hr
            change ‖spatialGraphProjection 0 1 (ctx.F (ψ (seg t) : ℂ))‖ = x.1 at hr
            rw [hproj_t] at hr; exact hr.symm
          have hval_x : ctx.F (φstrip x) 0 = x.1 * Real.cos x.2 :=
            param_disk_minp_strip_coord0 strip hxD
          rw [hx_eq] at hval_x
          have hcos_x : Real.cos x.2 = -1 := cosEnd x.2 (by
            rcases hx2 with h | h
            · exact Or.inl h
            · exact Or.inr (mem_singleton_iff.mp h))
          rw [hcos_x, hrad_x] at hval_x
          change ctx.F (ψ (seg t) : ℂ) 0 = ‖seg t‖ * -1 at hval_x
          rw [hF0_t] at hval_x
          linarith only [hval_x, htNorm.1, hre_t]
        have hmeets := param_disk_recov_lemmaII38_meets_of_joinedIn contF harm₁ oddN strip
          ctx.nearSub ctx.connNear ctx.nearSlab (by linarith only [hs, haBound]) hθη eta
          hθk_int (ρ' := 2 * s) ⟨by linarith only [hs], le_rfl⟩ hreach hbNear ν hνDisk
        obtain ⟨t, ht0 | htrad⟩ := hmeets
        · have hstep := param_disk_sep_length_coord0 (F := ctx.F) ν t 1
          rw [ν.target] at hstep
          have hqb := neg_abs_le (ctx.F b 0)
          have hqle : |ctx.F b 0| ≤ ctx.a_slab := ctx.nearSlab b hbNear
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) hstep
          have h1 := min_le_left (min (s / 4) (11 * s / 8 - ctx.a_slab))
            (ctx.Rf - (3 * s + Mh + w₀))
          have h2 := min_le_right (s / 4) (11 * s / 8 - ctx.a_slab)
          linarith only [h1, h2, ht0, hqb, hqle, hs]
        · have hstep := param_disk_sep_length_radius (F := ctx.F) ν t 0
          rw [ν.source] at hstep
          have hrad0 : ‖spatialGraphProjection 0 1 (ctx.F (ψ u : ℂ))‖ = ‖u‖ := by
            change ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ u))‖ = ‖u‖
            rw [(betψ u huS).1]
          rw [hrad0, htrad] at hstep
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) hstep
          have h1 := min_le_left (min (s / 4) (11 * s / 8 - ctx.a_slab))
            (ctx.Rf - (3 * s + Mh + w₀))
          have h2 := min_le_left (s / 4) (11 * s / 8 - ctx.a_slab)
          linarith only [h1, h2, huNorm.1]
    · -- Far boundary case (`b ∉ ctx.Near`)
      have hfar := param_disk_recov_far_length (F := ctx.F) (Far := sphere (0 : ℂ) 1 \ ctx.Near)
        (Rf := ctx.Rf)
        (fun z hz => by
          have heq : coordinateToEuclidean (ctx.F z) = (ctx.Q z : 𝔼) := surfaceEuclidean_toCartesian _
          rw [heq]; exact ctx.farBig z hz.1 hz.2)
        ⟨hbSph, hbNear⟩ ν
      have heqP : coordinateToEuclidean (ctx.F (ψ u : ℂ)) = (ctx.Q (ψ u : ℂ) : 𝔼) :=
        surfaceEuclidean_toCartesian _
      rw [heqP] at hfar
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hfar
      have h1 := min_le_right (min (s / 4) (11 * s / 8 - ctx.a_slab))
        (ctx.Rf - (3 * s + Mh + w₀))
      linarith only [h1, hQnorm]
  obtain ⟨φ, hcontφ, heqφ, hpropsφ, hpresφ⟩ := f6_sheet_recovery ctx.hδ ctx.U ctx.hU ctx.flat
    ctx.hγ ctx.hq ctx.hQ ctx.core ctx.harmonic ctx.continuousY ctx.regularY ctx.minimalY
    ctx.properY ctx.avoid hcont₁ nonnegativeδ lipschitz₁ lower room convK bddK hRpos
    spacerRho_pos spacer_master_insideRho spacerKappa_nonneg spacer_master_smallS1 marginK
    (spacerSex_pos hRpos) (spacerT_pos hRpos) (spacerRhoH_pos hRpos) (spacerR1_pos hRpos)
    (spacerM_pos hRpos) (spacer_master_fit_recovery hRpos) (smallδ.trans spacer_master_small)
    (spacer_master_thin hRpos hwStar smallδ) (spacer_master_slope hRpos hwStar smallδ)
    hk₀ hρ₀ φ₀ continuous₀ initial hwInitLe present hswept hceiling
  have hcompφ := hswept K φ convK Subset.rfl inter_subset_left hcontφ heqφ
    (fun u hu => ⟨(hpropsφ u hu).1, (hpropsφ u hu).2.1, (hpropsφ u hu).2.2.1⟩)
  exact ⟨φ, hcontφ, heqφ, fun u hu => ⟨(hpropsφ u hu).1, (hpropsφ u hu).2.1,
    (hpropsφ u hu).2.2.1, (hpropsφ u hu).2.2.2, hcompφ u hu⟩, hpresφ⟩

/-! ## 4. Arc unique continuation with `φstrip` and wedge-chain induction -/

/-- Unique continuation along the circular arc `{2 * s * e^{i τ} | τ ∈ [θ_a, θ_b]}` inside
`spacerRecoveryWedge s θ_c`: if a horizontal lift `φ` on `spacerRecoveryWedge s θ_c` agrees with
`φstrip (2 * s, θ_a)` at `spacerRecoveryCenter s θ_a`, then it agrees with `φstrip (2 * s, θ_b)`
at `spacerRecoveryCenter s θ_b` whenever `θ_a, θ_b ∈ Ioo (-N π) (N π)` and
`|θ_a - θ_c|, |θ_b - θ_c| ≤ 1 / 16`. -/
theorem cm1_spacer_wedge_strip_arc_agree
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {φstrip : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (hs : 0 < s)
    (strip : param_disk_minp_strip ctx.F φstrip s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    {θ_c θ_a θ_b : ℝ} (hθa_w : |θ_a - θ_c| ≤ 1 / 16) (hθb_w : |θ_b - θ_c| ≤ 1 / 16)
    (hθa_s : θ_a ∈ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (hθb_s : θ_b ∈ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    {φ : ℂ → barrierRegularLocus ctx.Q}
    (hcont : ContinuousOn φ (spacerRecoveryWedge s θ_c))
    (hproj : ∀ u ∈ spacerRecoveryWedge s θ_c,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ u)) = u)
    (htilt : ∀ u ∈ spacerRecoveryWedge s θ_c,
      ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ u))
    (hstart : (φ (spacerRecoveryCenter s θ_a) : ℂ) = φstrip (2 * s, θ_a)) :
    (φ (spacerRecoveryCenter s θ_b) : ℂ) = φstrip (2 * s, θ_b) := by
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  let t₁ := min θ_a θ_b
  let t₂ := max θ_a θ_b
  let arc : ℝ → ℂ := fun τ => param_disk_minp_polar (2 * s, τ)
  set E : Set ℂ := arc '' Icc t₁ t₂ with hEdef
  have harc_cont : Continuous arc := by
    unfold arc param_disk_minp_polar
    dsimp only
    exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hEconn : IsPreconnected E := (convex_Icc t₁ t₂).isPreconnected.image arc harc_cont.continuousOn
  have hτ_wedge : ∀ τ ∈ Icc t₁ t₂, |τ - θ_c| ≤ 1 / 16 := by
    intro τ hτ
    dsimp only [t₁, t₂] at hτ
    rw [abs_le] at hθa_w hθb_w ⊢
    have hlo : -(1 / 16 : ℝ) + θ_c ≤ min θ_a θ_b :=
      le_min (by linarith only [hθa_w.1]) (by linarith only [hθb_w.1])
    have hhi : max θ_a θ_b ≤ (1 / 16 : ℝ) + θ_c :=
      max_le (by linarith only [hθa_w.2]) (by linarith only [hθb_w.2])
    exact ⟨by linarith only [hτ.1, hlo], by linarith only [hτ.2, hhi]⟩
  have hτ_strip : ∀ τ ∈ Icc t₁ t₂, τ ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
    intro τ hτ
    dsimp only [t₁, t₂] at hτ
    exact ⟨by linarith only [hτ.1, le_min hθa_s.1.le hθb_s.1.le],
      by linarith only [hτ.2, max_le hθa_s.2.le hθb_s.2.le]⟩
  have hEsub : E ⊆ spacerRecoveryWedge s θ_c := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact (spacerRecoveryWedge_contains_arc hs le_rfl (by linarith only [hs]) (hτ_wedge τ hτ)).1
  have hang_eq : ∀ τ ∈ Icc t₁ t₂, spacerRecoveryAngle θ_c (arc τ) = τ := fun τ hτ =>
    (spacerRecoveryWedge_contains_arc hs le_rfl (by linarith only [hs]) (hτ_wedge τ hτ)).2
  -- Build the second lift `ψ : ℂ → barrierRegularLocus ctx.Q` on `E` from `φstrip`
  have hmem_reg : ∀ z ∈ E, φstrip (2 * s, spacerRecoveryAngle θ_c z) ∈ (barrierRegularLocus ctx.Q : Set ℂ) := by
    rintro _ ⟨τ, hτ, rfl⟩
    rw [ctx.hReg, hang_eq τ hτ]
    exact strip.disk ⟨⟨by linarith only [hs], le_rfl⟩, hτ_strip τ hτ⟩
  classical
  let ψ : ℂ → barrierRegularLocus ctx.Q := fun z =>
    if hz : z ∈ E then ⟨φstrip (2 * s, spacerRecoveryAngle θ_c z), hmem_reg z hz⟩
    else φ (spacerRecoveryCenter s θ_a)
  have hψ_val : ∀ z ∈ E, (ψ z : ℂ) = φstrip (2 * s, spacerRecoveryAngle θ_c z) := fun z hz => by
    simp only [ψ, dite_eq_left hz]
  have hψ_cont : ContinuousOn ψ E := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hcont_ang : ContinuousOn (spacerRecoveryAngle θ_c) E :=
      (spacerRecoveryWedge_polar_angle hs).2.2.mono hEsub
    have hpair_cont : ContinuousOn (fun z : ℂ => (2 * s, spacerRecoveryAngle θ_c z)) E :=
      continuousOn_const.prodMk hcont_ang
    have hpair_maps : MapsTo (fun z : ℂ => (2 * s, spacerRecoveryAngle θ_c z)) E
        (Icc s (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) := by
      rintro _ ⟨τ, hτ, rfl⟩
      dsimp only
      rw [hang_eq τ hτ]
      exact ⟨⟨by linarith only [hs], le_rfl⟩, hτ_strip τ hτ⟩
    have hcomp : ContinuousOn (fun z => φstrip (2 * s, spacerRecoveryAngle θ_c z)) E :=
      strip.cont.comp hpair_cont hpair_maps
    have hcongr : EqOn (fun z => (ψ z : ℂ)) (fun z => φstrip (2 * s, spacerRecoveryAngle θ_c z)) E :=
      hψ_val
    exact (hcomp.congr hcongr).domRestrict
  have hψ_proj : ∀ z ∈ E, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ z)) = z := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hzE : arc τ ∈ E := ⟨τ, hτ, rfl⟩
    change spatialGraphProjection 0 1 (ctx.F (ψ (arc τ) : ℂ)) = arc τ
    rw [hψ_val _ hzE, hang_eq τ hτ]
    exact strip.polar (x := (2 * s, τ)) ⟨⟨by linarith only [hs], le_rfl⟩, hτ_strip τ hτ⟩
  have haE : spacerRecoveryCenter s θ_a ∈ E := ⟨θ_a, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  have hbE : spacerRecoveryCenter s θ_b ∈ E := ⟨θ_b, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
  have hagree_a : φ (spacerRecoveryCenter s θ_a) = ψ (spacerRecoveryCenter s θ_a) := by
    apply Subtype.ext
    rw [hstart, hψ_val _ haE]
    change φstrip (2 * s, θ_a) = φstrip (2 * s, spacerRecoveryAngle θ_c (arc θ_a))
    rw [hang_eq θ_a ⟨min_le_left _ _, le_max_left _ _⟩]
  have hκlt : spacerKappa < 1 := by norm_num [spacerKappa]
  have heqOn := @lift_eqOn_of_isPreconnected (barrierRegularLocus ctx.Q) ℂ _ _ _
    (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) E hEconn φ ψ
    (hcont.mono hEsub) hψ_cont
    (fun z hz => (hproj z (hEsub hz)).trans (hψ_proj z hz).symm)
    (fun z hz => horizontal_locally_injective_of_chart_tilt regX hκlt (htilt z (hEsub hz)))
    (spacerRecoveryCenter s θ_a) haE hagree_a
  have hgb := congrArg Subtype.val (heqOn hbE)
  rw [hψ_val _ hbE] at hgb
  change (φ (spacerRecoveryCenter s θ_b) : ℂ) = φstrip (2 * s, spacerRecoveryAngle θ_c (arc θ_b)) at hgb
  rwa [hang_eq θ_b ⟨min_le_right _ _, le_max_right _ _⟩] at hgb

/-! ## 5. Sector log-branch helpers for log-polar lower walls -/

/-- Every point of `thickening (spacerRS R) (spacerRecoveryWedge s θ₀)` (with `0 < R ≤ s / 16`)
lies inside `cm1PolarSector ((7/4) * s) (3 * s + 2 * spacerRS R) θ₀ (1 / 4)`. -/
theorem cm1_wedge_thickening_subset_polarSector {s θ₀ R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (hR_le : R ≤ s / 16) :
    thickening (spacerRS R) (spacerRecoveryWedge s θ₀) ⊆
      cm1PolarSector ((7 / 4 : ℝ) * s) (3 * s + 2 * spacerRS R) θ₀ (1 / 4) := by
  intro w hw
  obtain ⟨z, hz, hdwz⟩ := mem_thickening_iff.mp hw
  have hRS_pos : 0 < spacerRS R := spacerRS_pos hR
  have hRS_tiny : spacerRS R ≤ s / 100 := by
    have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    unfold spacerRS spacerRho
    have h1 : R / universalStableCurvatureConstant ≤ R := div_le_self hR.le hCS
    nlinarith only [h1, hR_le, hs]
  rw [dist_eq_norm] at hdwz
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hdiff_rot : ‖w * e - z * e‖ < spacerRS R := by
    rw [← sub_mul, spacer_norm_rot]; exact hdwz
  have hre_diff : |(w * e).re - (z * e).re| < spacerRS R :=
    (Complex.abs_re_le_norm (w * e - z * e)).trans_lt hdiff_rot
  have him_diff : |(w * e).im - (z * e).im| < spacerRS R :=
    (Complex.abs_im_le_norm (w * e - z * e)).trans_lt hdiff_rot
  have hwre_lo : (189 / 100 : ℝ) * s < (w * e).re := by
    have h1 := (abs_lt.mp hre_diff).1
    linarith only [h1, hz.1, hRS_tiny, hs]
  have hwre_pos : 0 < (w * e).re := by linarith only [hwre_lo, hs]
  have hwnorm_lo : (7 / 4 : ℝ) * s < ‖w‖ := by
    have h1 := Complex.re_le_norm (w * e)
    rw [spacer_norm_rot] at h1
    linarith only [h1, hwre_lo, hs]
  have hwnorm_hi : ‖w‖ < 3 * s + 2 * spacerRS R := by
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      have := norm_add_le (w - z) z
      simpa only [sub_add_cancel] using this
    linarith only [htri, hdwz, hz.2.1, hRS_pos]
  have hwim_le : |(w * e).im| ≤ (1 / 5 : ℝ) * (w * e).re := by
    have h1 : |(w * e).im| ≤ |(w * e).im - (z * e).im| + |(z * e).im| := by
      have := abs_add_le ((w * e).im - (z * e).im) (z * e).im
      simpa only [sub_add_cancel] using this
    have hzre_le : (z * e).re < (w * e).re + spacerRS R := by
      have := (abs_lt.mp hre_diff).1; linarith only [this]
    have h2 : |(z * e).im| ≤ (1 / 10 : ℝ) * (z * e).re := hz.2.2
    linarith only [h1, him_diff, h2, hzre_le, hRS_tiny, hwre_lo, hs]
  have harg_lt : |Complex.arg (w * e)| < 1 / 4 := by
    have hne : w * e ≠ 0 := fun h0 => by rw [h0, zero_re] at hwre_pos; exact lt_irrefl 0 hwre_pos
    have hnorm_pos : 0 < ‖w * e‖ := norm_pos_iff.mpr hne
    have harg_pi2 : |Complex.arg (w * e)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre_pos)
    have hsin_le : Real.sin |Complex.arg (w * e)| ≤ 1 / 5 := by
      have hsinEq : |Real.sin (Complex.arg (w * e))| = |(w * e).im| / ‖w * e‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos hnorm_pos]
      have hsinAbs : Real.sin |Complex.arg (w * e)| = |Real.sin (Complex.arg (w * e))| := by
        rcases le_total 0 (Complex.arg (w * e)) with hge | hle
        · rw [abs_of_nonneg hge,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
              (by linarith only [(abs_lt.mp harg_pi2).2, Real.pi_pos]))]
        · rw [abs_of_nonpos hle, Real.sin_neg,
            abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
              (by linarith only [(abs_lt.mp harg_pi2).1, Real.pi_pos]))]
      rw [hsinAbs, hsinEq, div_le_iff₀ hnorm_pos]
      have hreLe := Complex.re_le_norm (w * e)
      linarith only [hwim_le, hreLe]
    have hsin_qtr : (1 / 5 : ℝ) < Real.sin (1 / 4) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4)
      linarith only [h]
    by_contra hge
    push Not at hge
    have hmono := Real.strictMonoOn_sin
      (⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_gt_three]⟩ :
        (1 / 4 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨by linarith only [abs_nonneg (Complex.arg (w * e)), Real.pi_pos], harg_pi2.le⟩
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hsin_le; linarith only [hsin_le, hsin_qtr]
    · have := hmono hlt; linarith only [this, hsin_le, hsin_qtr]
  exact ⟨hwnorm_lo, hwnorm_hi, hwre_pos, harg_lt⟩

/-- On the intersection of two overlapping wedges with `|θ₁ - θ₂| ≤ 1 / 8`, their sector logs
agree identically. -/
theorem cm1_sectorLog_eqOn_wedges {s θ₁ θ₂ : ℝ} (hs : 0 < s) (hθ : |θ₁ - θ₂| ≤ 1 / 8)
    {z : ℂ} (hz₁ : z ∈ spacerRecoveryWedge s θ₁) (hz₂ : z ∈ spacerRecoveryWedge s θ₂) :
    cm1SectorLog θ₁ z = cm1SectorLog θ₂ z := by
  have hre₁ : 0 < (z * Complex.exp (-((θ₁ : ℂ) * I))).re :=
    lt_of_lt_of_le (by linarith only [hs]) hz₁.1
  have hre₂ : 0 < (z * Complex.exp (-((θ₂ : ℂ) * I))).re :=
    lt_of_lt_of_le (by linarith only [hs]) hz₂.1
  have hne₁ : z * Complex.exp (-((θ₁ : ℂ) * I)) ≠ 0 := fun h0 => by
    rw [h0, zero_re] at hre₁; exact lt_irrefl 0 hre₁
  have hne₂ : z * Complex.exp (-((θ₂ : ℂ) * I)) ≠ 0 := fun h0 => by
    rw [h0, zero_re] at hre₂; exact lt_irrefl 0 hre₂
  have hexp₁ : Complex.exp (cm1SectorLog θ₁ z) = z := by
    unfold cm1SectorLog
    rw [Complex.exp_add, Complex.exp_log hne₁, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  have hexp₂ : Complex.exp (cm1SectorLog θ₂ z) = z := by
    unfold cm1SectorLog
    rw [Complex.exp_add, Complex.exp_log hne₂, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  have hre_eq : (cm1SectorLog θ₁ z).re = (cm1SectorLog θ₂ z).re := by
    unfold cm1SectorLog
    rw [add_re, add_re, Complex.log_re, Complex.log_re, spacer_norm_rot, spacer_norm_rot]
    simp
  have him₁ : (cm1SectorLog θ₁ z).im = spacerRecoveryAngle θ₁ z := by
    unfold cm1SectorLog spacerRecoveryAngle
    rw [add_im, Complex.log_im]
    simp [add_comm]
  have him₂ : (cm1SectorLog θ₂ z).im = spacerRecoveryAngle θ₂ z := by
    unfold cm1SectorLog spacerRecoveryAngle
    rw [add_im, Complex.log_im]
    simp [add_comm]
  have hdiff_im : |(cm1SectorLog θ₁ z).im - (cm1SectorLog θ₂ z).im| < Real.pi := by
    rw [him₁, him₂]
    have h1 := (spacerRecoveryWedge_polar_angle hs).2.1 z hz₁
    have h2 := (spacerRecoveryWedge_polar_angle hs).2.1 z hz₂
    have htri : |spacerRecoveryAngle θ₁ z - spacerRecoveryAngle θ₂ z| ≤
        |spacerRecoveryAngle θ₁ z - θ₁| + |θ₁ - θ₂| + |spacerRecoveryAngle θ₂ z - θ₂| := by
      have ha := abs_add_le (spacerRecoveryAngle θ₁ z - θ₁) (θ₁ - θ₂)
      have hb := abs_add_le ((spacerRecoveryAngle θ₁ z - θ₁) + (θ₁ - θ₂))
        (θ₂ - spacerRecoveryAngle θ₂ z)
      rw [abs_sub_comm θ₂ (spacerRecoveryAngle θ₂ z)] at hb
      have heq : (spacerRecoveryAngle θ₁ z - θ₁) + (θ₁ - θ₂) + (θ₂ - spacerRecoveryAngle θ₂ z) =
          spacerRecoveryAngle θ₁ z - spacerRecoveryAngle θ₂ z := by ring
      rw [heq] at hb
      linarith only [ha, hb]
    linarith only [htri, h1, h2, hθ, Real.pi_gt_three]
  have hexp_eq : Complex.exp (cm1SectorLog θ₁ z) = Complex.exp (cm1SectorLog θ₂ z) :=
    hexp₁.trans hexp₂.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hk_im : (cm1SectorLog θ₁ z).im = (cm1SectorLog θ₂ z).im + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [mul_assoc] using h
  have hk_zero : k = 0 := by
    by_contra hk0
    have habs_k : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hbig : 2 * Real.pi ≤ |(cm1SectorLog θ₁ z).im - (cm1SectorLog θ₂ z).im| := by
      have : (cm1SectorLog θ₁ z).im - (cm1SectorLog θ₂ z).im = (k : ℝ) * (2 * Real.pi) := by
        linarith only [hk_im]
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith only [habs_k, Real.pi_pos]
    linarith only [hbig, hdiff_im, Real.pi_pos]
  rw [hk, hk_zero]; simp

/-! ## 6. Finite overlapping wedge-chain recovery (`cm1_spacer_recover_chain_up`) -/

/-- **Upward overlapping wedge chain**: given a log-polar smooth minimal lower wall
`(Ψ_lo, u_lo)` on `cm1LogBand r_lo r_hi θ_lo θ_hi` (with slope `≤ δw` and height `|u_lo| ≤ Mh`),
an initial lift `φ₀` on `spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64)`
with initial gap `≤ w_start` and trapped spacer presence, recovers a chain of `p + 1` overlapping
wedges `θ_i = θ_start + i / 16` (`i = 0, ..., p`) covering `[2 * s, 3 * s] × [θ_start, θ_start + p / 16]`
(including crossing `N π` out to `N π + 3 / 8` without losing `swept`!), gluing consecutive wedges
and transferring both `TrappedPresence` and the `hanchor` invariant automatically! -/
theorem cm1_spacer_recover_chain_up
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_lo : ℂ → barrierRegularLocus ctx.Q} {u_lo : ℂ → ℝ}
    {r_lo r_hi θ_lo θ_hi δw Mh : ℝ}
    (hr_lo : 0 < r_lo) (hδ0 : 0 ≤ δw) (hδsmall : δw ≤ spacerDeltaW)
    (hlo_graph : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      regularLocusCartesian ctx.Q (Ψ_lo w) = logarithmicGraph u_lo w)
    (hlo_smooth : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, ContDiffAt ℝ ∞ u_lo w)
    (hlo_min : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      coordinateMeanCurvature (logarithmicGraph u_lo) w = 0)
    (hlo_slope : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      ∀ d : ℂ, |fderiv ℝ u_lo w d| ≤ δw * Real.exp w.re * ‖d‖)
    (hlo_height : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, |u_lo w| ≤ Mh)
    {s θ_start : ℝ} {K_scale p : ℕ}
    (hs : 0 < s) (hK : 1 ≤ K_scale)
    (hsub_rad_lo : r_lo < (7 / 4 : ℝ) * s)
    (hsub_rad_hi : 3 * s + 2 * spacerRS (s / (16 * (K_scale : ℝ))) < r_hi)
    (hsub_ang_lo : θ_lo < θ_start - 1 / 4)
    (hsub_ang_hi : θ_start + (p : ℝ) * (1 / 16) + 1 / 4 < θ_hi)
    {φstrip : ℝ × ℝ → ℂ} {N : ℕ} (oddN : Odd N)
    (strip : param_disk_minp_strip ctx.F φstrip s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (haBound : ctx.a_slab < 5 * s / 4)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near s (φstrip (s, θη)))
    (hθ_start_strip : -((N : ℝ) * Real.pi) < θ_start)
    (hθ_end_cap : θ_start + (p : ℝ) * (1 / 16) ≤ (N : ℝ) * Real.pi + 3 / 8)
    {w_start : ℝ}
    (hw_top_star : spacerCeilingFactor (2 * (K_scale : ℝ)) ^ (p + 1) * w_start ≤
      spacerW0Star (s / (16 * (K_scale : ℝ))))
    (hRf_chain : 3 * s + Mh + spacerCeilingFactor (2 * (K_scale : ℝ)) ^ (p + 1) * w_start +
      s / 8 < ctx.Rf)
    (hroom_lo : 3 * s + Mh + 9 * spacerR1 (s / (16 * (K_scale : ℝ))) +
      2 * spacerRS (s / (16 * (K_scale : ℝ))) < ctx.Rf)
    (φ₀ : ℂ → barrierRegularLocus ctx.Q)
    (hcont₀ : ContinuousOn φ₀
      (spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64)))
    (hinit₀ : ∀ u ∈ spacerRecoveryWedge s θ_start ∩
        closedBall (spacerRecoveryCenter s θ_start) (s / 64),
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₀ u)) = u ∧
      (u_lo (cm1SectorLog θ_start u) < regularLocusCartesian ctx.Q (φ₀ u) 2 ∧
        regularLocusCartesian ctx.Q (φ₀ u) 2 - u_lo (cm1SectorLog θ_start u) ≤ w_start) ∧
      ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ₀ u))
    (hanchor₀ : θ_start < (N : ℝ) * Real.pi →
      (φ₀ (spacerRecoveryCenter s θ_start) : ℂ) = φstrip (2 * s, θ_start))
    (hpres₀ : ∃ y, ctx.Y y ∈ trappedRegion
      (spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64))
      (fun u => u_lo (cm1SectorLog θ_start u))
      (fun z => regularLocusCartesian ctx.Q (φ₀ z) 2)) :
    let R := s / (16 * (K_scale : ℝ))
    let C_ceil := spacerCeilingFactor (2 * (K_scale : ℝ))
    let θ : ℕ → ℝ := fun i => θ_start + (i : ℝ) * (1 / 16)
    ∃ Φ : Fin (p + 1) → ℂ → barrierRegularLocus ctx.Q,
      (EqOn (Φ ⟨0, Nat.zero_lt_succ p⟩) φ₀
        (spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64))) ∧
      (∀ i : Fin (p + 1),
        ContinuousOn (Φ i) (spacerRecoveryWedge s (θ i)) ∧
        (∀ u ∈ spacerRecoveryWedge s (θ i),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ i u)) = u ∧
          u_lo (cm1SectorLog (θ i) u) < regularLocusCartesian ctx.Q (Φ i u) 2 ∧
          regularLocusCartesian ctx.Q (Φ i u) 2 - u_lo (cm1SectorLog (θ i) u) ≤
            C_ceil ^ (i.1 + 1) * w_start ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ i u) ∧
          IsCompact {y : barrierRegularLocus ctx.Q |
            riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ i u) y ≤
              ENNReal.ofReal (2 * R)}) ∧
        (∀ x, closedBall x (spacerR1 R) ⊆ spacerRecoveryWedge s (θ i) →
          TrappedPresence ctx.Y (spacerRecoveryWedge s (θ i))
            (fun u => u_lo (cm1SectorLog (θ i) u))
            (fun z => regularLocusCartesian ctx.Q (Φ i z) 2) x (spacerR1 R))) ∧
      (∀ i : Fin (p + 1), ∀ (hi : i.1 + 1 < p + 1),
        EqOn (Φ i) (Φ ⟨i.1 + 1, hi⟩)
          (spacerRecoveryWedge s (θ i.1) ∩ spacerRecoveryWedge s (θ (i.1 + 1)))) := by
  intro R C_ceil θ
  have ⟨hRpos, hRle⟩ := cm1_spacer_R_bounds hs hK
  have hC_ge1 : 1 ≤ C_ceil := spacerCeilingFactor_ge_one _
  have hC_pos : 0 < C_ceil := spacerCeilingFactor_pos _
  have hwin0 : 0 ≤ w_start := by
    have hk := spacerRecoveryCenter_mem_wedge hs θ_start
    have hmem : spacerRecoveryCenter s θ_start ∈
        spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64) :=
      ⟨hk, mem_closedBall_self (by positivity)⟩
    linarith only [(hinit₀ _ hmem).2.1.1, (hinit₀ _ hmem).2.1.2]
  -- Helper: lower-wall hypotheses on `Ω_c = cm1PolarSector ((7/4)*s) (3*s + 2*spacerRS R) θ_c (1/4)`
  have hwall_data : ∀ θ_c : ℝ, θ_lo < θ_c - 1 / 4 → θ_c + 1 / 4 < θ_hi →
      let Ω_c := cm1PolarSector ((7 / 4 : ℝ) * s) (3 * s + 2 * spacerRS R) θ_c (1 / 4)
      let u₁ : ℂ → ℝ := fun z => u_lo (cm1SectorLog θ_c z)
      (∀ z ∈ Ω_c, cm1SectorLog θ_c z ∈ cm1LogBand r_lo r_hi θ_lo θ_hi) ∧
      (∀ z ∈ Ω_c, ContDiffAt ℝ ∞ u₁ z) ∧
      (∀ z ∈ Ω_c, MinimalGraphEquation u₁ z) ∧
      (∀ z ∈ Ω_c, ∀ d : ℂ, |fderiv ℝ u₁ z d| ≤ δw * ‖d‖) ∧
      (∀ x ρ, closedBall x ρ ⊆ Ω_c → ∀ z ∈ closedBall x ρ, |u₁ z - u₁ x| ≤ δw * ‖z - x‖) ∧
      (∀ z ∈ Ω_c, ∃ a ∈ ball (0 : ℂ) 1, surfaceCartesianEquiv (ctx.Q a : 𝔼) = wallGraphPoint u₁ z) ∧
      (∀ z ∈ Ω_c, ∀ P, ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ ≤ 9 * spacerR1 R → P ∈ ctx.O) ∧
      (∀ u ∈ spacerRecoveryWedge s θ_c, |u₁ u| ≤ Mh) := by
    intro θ_c hlo_c hhi_c Ω_c u₁
    have hlog_maps : ∀ z ∈ Ω_c, cm1SectorLog θ_c z ∈ cm1LogBand r_lo r_hi θ_lo θ_hi := by
      intro z hz
      have hre_eq : (cm1SectorLog θ_c z).re = Real.log ‖z‖ := by
        unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
      have him_eq : (cm1SectorLog θ_c z).im = θ_c + Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I))) := by
        unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
      have hznorm_pos : 0 < ‖z‖ := lt_trans (by positivity) hz.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre_eq]; exact Real.log_lt_log hr_lo (hsub_rad_lo.trans hz.1)
      · rw [hre_eq]; exact Real.log_lt_log hznorm_pos (hz.2.1.trans hsub_rad_hi)
      · rw [him_eq]; have := (abs_lt.mp hz.2.2.2).1; linarith only [this, hlo_c]
      · rw [him_eq]; have := (abs_lt.mp hz.2.2.2).2; linarith only [this, hhi_c]
    have hlog_exp : ∀ z ∈ Ω_c, Complex.exp (cm1SectorLog θ_c z) = z := by
      intro z hz
      have hne : z * Complex.exp (-((θ_c : ℂ) * I)) ≠ 0 := fun h0 => by
        have hre := hz.2.2.1; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
      unfold cm1SectorLog
      rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    have hlog_sm : ∀ z ∈ Ω_c, ContDiffAt ℝ ∞ (cm1SectorLog θ_c) z := by
      intro z hz
      have hslit : z * Complex.exp (-((θ_c : ℂ) * I)) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hz.2.2.1)
      exact (((analyticAt_id (𝕜 := ℂ) (z := z * Complex.exp (-((θ_c : ℂ) * I)))).clog hslit).contDiffAt.restrict_scalars ℝ
        |>.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
    have hlog_fderiv : ∀ z ∈ Ω_c, HasFDerivAt (cm1SectorLog θ_c)
        ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := by
      intro z hz
      let e : ℂ := Complex.exp (-((θ_c : ℂ) * I))
      have he : e ≠ 0 := Complex.exp_ne_zero _
      have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz.2.2.1)
      have hcomp := (((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp z
        ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).hasFDerivAt).add_const ((θ_c : ℂ) * I)
      have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
          ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ) := by
        ext d; change d * z⁻¹ = (d * e) * (z * e)⁻¹; field_simp [he]
      rwa [hL]
    have hsm : ∀ z ∈ Ω_c, ContDiffAt ℝ ∞ u₁ z := fun z hz =>
      (hlo_smooth _ (hlog_maps z hz)).comp z (hlog_sm z hz)
    have hslope : ∀ z ∈ Ω_c, ∀ d : ℂ, |fderiv ℝ u₁ z d| ≤ δw * ‖d‖ := by
      intro z hz d
      have hznorm_pos : 0 < ‖z‖ := lt_trans (by positivity) hz.1
      have hfd := ((hlo_smooth _ (hlog_maps z hz)).differentiableAt (by simp)).hasFDerivAt.comp z
        (hlog_fderiv z hz) |>.fderiv
      change |fderiv ℝ (u_lo ∘ cm1SectorLog θ_c) z d| ≤ δw * ‖d‖
      rw [hfd, ContinuousLinearMap.comp_apply]
      have h1 := hlo_slope _ (hlog_maps z hz) (d * z⁻¹)
      have hre_eq : (cm1SectorLog θ_c z).re = Real.log ‖z‖ := by
        unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
      have hexp_re : Real.exp (cm1SectorLog θ_c z).re = ‖z‖ := by
        rw [hre_eq, Real.exp_log hznorm_pos]
      rw [hexp_re, norm_mul, norm_inv] at h1
      have hcancel : δw * ‖z‖ * (‖d‖ * ‖z‖⁻¹) = δw * ‖d‖ := by
        field_simp [hznorm_pos.ne']
      change |fderiv ℝ u_lo (cm1SectorLog θ_c z) (d * z⁻¹)| ≤ δw * ‖d‖
      linarith only [h1, hcancel]
    have hmin : ∀ z ∈ Ω_c, MinimalGraphEquation u₁ z := by
      intro z hz
      have hopen : IsOpen Ω_c := by
        rw [Metric.isOpen_iff]
        intro x hx
        have hre_o : IsOpen {w : ℂ | 0 < (w * Complex.exp (-((θ_c : ℂ) * I))).re} :=
          isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
        have hno : IsOpen {w : ℂ | (7 / 4 : ℝ) * s < ‖w‖ ∧ ‖w‖ < 3 * s + 2 * spacerRS R} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        have hslit : x * Complex.exp (-((θ_c : ℂ) * I)) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl hx.2.2.1)
        have harg_c : ContinuousAt (fun w : ℂ => |Complex.arg (w * Complex.exp (-((θ_c : ℂ) * I)))|) x :=
          continuous_abs.continuousAt.comp
            ((Complex.continuousAt_arg hslit).comp (f := fun w : ℂ => w * Complex.exp (-((θ_c : ℂ) * I)))
              (continuous_id.mul continuous_const).continuousAt)
        have hnhds : Ω_c ∈ 𝓝 x := by
          filter_upwards [hno.mem_nhds ⟨hx.1, hx.2.1⟩, hre_o.mem_nhds hx.2.2.1,
            harg_c.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hx.2.2.2)]
            with w hw1 hw2 hw3
          exact ⟨hw1.1, hw1.2, hw2, hw3⟩
        exact Metric.mem_nhds_iff.mp hnhds
      have hgerm : euclideanGraph u₁ =ᶠ[𝓝 z] (logarithmicGraph u_lo) ∘ cm1SectorLog θ_c := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        ext i; fin_cases i <;> simp [euclideanGraph, logarithmicGraph, u₁, hlog_exp w hw]
      have hre := minimal_surface_reparametrization (f := cm1SectorLog θ_c)
        ((logarithmicGraph_contDiffAt (hlo_smooth _ (hlog_maps z hz))).of_le (by norm_num))
        ((hlog_sm z hz).of_le (by norm_num)) (hlo_min _ (hlog_maps z hz))
      exact (euclideanGraph_zero_mean_curvature_iff ((hsm z hz).of_le (by norm_num))).mp
        (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
    have hlip : ∀ x ρ, closedBall x ρ ⊆ Ω_c → ∀ z ∈ closedBall x ρ, |u₁ z - u₁ x| ≤ δw * ‖z - x‖ := by
      intro x ρ hball z hz
      have hconv := convex_closedBall x ρ
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u₁) (s := closedBall x ρ)
        (fun w hw => (hsm w (hball hw)).differentiableAt (by simp))
        (fun w hw => ContinuousLinearMap.opNorm_le_bound _ hδ0 (hslope w (hball hw)))
        hconv (mem_closedBall_self (le_trans dist_nonneg hz)) hz
      simpa [Real.norm_eq_abs] using h1
    have hlower : ∀ z ∈ Ω_c, ∃ a ∈ ball (0 : ℂ) 1,
        surfaceCartesianEquiv (ctx.Q a : 𝔼) = wallGraphPoint u₁ z := by
      intro z hz
      refine ⟨(Ψ_lo (cm1SectorLog θ_c z) : ℂ),
        barrierRegularLocus_inside ctx.Q (Ψ_lo (cm1SectorLog θ_c z)).2, ?_⟩
      change regularLocusCartesian ctx.Q (Ψ_lo (cm1SectorLog θ_c z)) = wallGraphPoint u₁ z
      rw [hlo_graph _ (hlog_maps z hz)]
      ext i; fin_cases i
      · simp [logarithmicGraph, wallGraphPoint, hlog_exp z hz]
      · simp [logarithmicGraph, wallGraphPoint, hlog_exp z hz]
      · simp [logarithmicGraph, wallGraphPoint, u₁]
    have hroom : ∀ z ∈ Ω_c, ∀ P,
        ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ ≤ 9 * spacerR1 R → P ∈ ctx.O := by
      intro z hz P hP
      apply ctx.roomO P
      have htri : ‖coordinateToEuclidean P‖ ≤
          ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ +
          ‖coordinateToEuclidean (wallGraphPoint u₁ z)‖ := by
        have h1 : coordinateToEuclidean P =
            coordinateToEuclidean (P - wallGraphPoint u₁ z) +
            coordinateToEuclidean (wallGraphPoint u₁ z) := by
          rw [← map_add]; congr 1; abel
        rw [h1]; exact norm_add_le _ _
      have hwall_norm : ‖coordinateToEuclidean (wallGraphPoint u₁ z)‖ ≤ ‖z‖ + |u₁ z| := by
        have h1 := physical_norm_le_radius_add_height (wallGraphPoint u₁ z)
        have hrad : catenoidSpatialRadius (wallGraphPoint u₁ z) = ‖z‖ := by
          unfold catenoidSpatialRadius
          have hp : spatialGraphProjection 0 1 (wallGraphPoint u₁ z) = z := by
            apply Complex.ext <;> simp [spatialGraphProjection, wallGraphPoint]
          rw [hp]
        rw [hrad] at h1; exact h1
      have hht := hlo_height _ (hlog_maps z hz)
      linarith only [htri, hP, hwall_norm, hz.2.1, hht, hroom_lo]
    have hht_w : ∀ u ∈ spacerRecoveryWedge s θ_c, |u₁ u| ≤ Mh := fun u hu =>
      hlo_height _ (hlog_maps u (cm1_wedge_thickening_subset_polarSector hs hRpos hRle
        (self_subset_thickening (spacerRS_pos hRpos) _ hu)))
    exact ⟨hlog_maps, hsm, hmin, hslope, hlip, hlower, hroom, hht_w⟩
  -- Step-by-step finite induction over `n ≤ p`
  have hbuild : ∀ n : ℕ, (hn : n ≤ p) →
      ∃ Φ : Fin (n + 1) → ℂ → barrierRegularLocus ctx.Q,
        EqOn (Φ ⟨0, Nat.zero_lt_succ n⟩) φ₀
          (spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64)) ∧
        (∀ i : Fin (n + 1),
          ContinuousOn (Φ i) (spacerRecoveryWedge s (θ i)) ∧
          (∀ u ∈ spacerRecoveryWedge s (θ i),
            spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ i u)) = u ∧
            u_lo (cm1SectorLog (θ i) u) < regularLocusCartesian ctx.Q (Φ i u) 2 ∧
            regularLocusCartesian ctx.Q (Φ i u) 2 - u_lo (cm1SectorLog (θ i) u) ≤
              C_ceil ^ (i.1 + 1) * w_start ∧
            ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ i u) ∧
            IsCompact {y : barrierRegularLocus ctx.Q |
              riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ i u) y ≤
                ENNReal.ofReal (2 * R)}) ∧
          (∀ x, closedBall x (spacerR1 R) ⊆ spacerRecoveryWedge s (θ i) →
            TrappedPresence ctx.Y (spacerRecoveryWedge s (θ i))
              (fun u => u_lo (cm1SectorLog (θ i) u))
              (fun z => regularLocusCartesian ctx.Q (Φ i z) 2) x (spacerR1 R))) ∧
        (∀ i : Fin (n + 1), ∀ (hi : i.1 + 1 < n + 1),
          EqOn (Φ i) (Φ ⟨i.1 + 1, hi⟩)
            (spacerRecoveryWedge s (θ i.1) ∩ spacerRecoveryWedge s (θ (i.1 + 1)))) ∧
        (let θ_last_k := if n = 0 then θ_start else θ (n - 1) + 1 / 32
         θ_last_k < (N : ℝ) * Real.pi →
          (Φ ⟨n, Nat.lt_succ_self n⟩ (spacerRecoveryCenter s θ_last_k) : ℂ) =
            φstrip (2 * s, θ_last_k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hθ0_eq : θ 0 = θ_start := by simp [θ]
      have hθ0_lo : θ_lo < θ_start - 1 / 4 := hsub_ang_lo
      have hθ0_hi : θ_start + 1 / 4 < θ_hi := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        linarith only [hsub_ang_hi, hp0]
      obtain ⟨_, hsm, hmin, hslope, hlip, hlower, hroom, hht_w⟩ := hwall_data θ_start hθ0_lo hθ0_hi
      have hpow_le : C_ceil ^ 1 * w_start ≤ C_ceil ^ (p + 1) * w_start :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 (Nat.succ_le_succ (Nat.zero_le p))) hwin0
      have hanc0 : (spacerRecoveryCenter s θ_start).re ≤ -(7 * s / 4) ∨
          (θ_start ∈ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) ∧
            (φ₀ (spacerRecoveryCenter s θ_start) : ℂ) = φstrip (2 * s, θ_start)) := by
        by_cases hlt : θ_start < (N : ℝ) * Real.pi
        · exact Or.inr ⟨⟨hθ_start_strip, hlt⟩, hanchor₀ hlt⟩
        · push Not at hlt
          have hle_cap : θ_start ≤ (N : ℝ) * Real.pi + 3 / 8 := by
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            linarith only [hθ_end_cap, hp0]
          exact Or.inl (cm1_spacerRecoveryWedge_cos_boundary_cap hs oddN
            (Or.inl (abs_le.mpr ⟨by linarith only [hlt], by linarith only [hle_cap]⟩)))
      obtain ⟨φ, hcontφ, heqφ, hpropsφ, hpresφ⟩ := cm1_spacer_recovery_wedge_unified_of_TI ctx
        hsm hmin hδ0 hδsmall hslope hlip hlower hs hK (by positivity : (0 : ℝ) ≤ s / 64)
        (by simp : |θ_start - θ_start| ≤ 1 / 16)
        (cm1_wedge_thickening_subset_polarSector hs hRpos hRle) hroom oddN strip haBound hht_w
        hθη eta (by rw [pow_one] : C_ceil * w_start ≤ C_ceil ^ 1 * w_start)
        (hpow_le.trans hw_top_star) (by linarith only [hpow_le, hRf_chain])
        φ₀ hcont₀ hinit₀ hanc0 hpres₀
      refine ⟨fun _ => φ, heqφ, fun i => ?_, fun i hi => absurd hi (by omega), ?_⟩
      · have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
        rw [hi0, hθ0_eq]
        exact ⟨hcontφ, hpropsφ, hpresφ⟩
      · simp only [↓reduceIte]
        intro hlt
        have hmem : spacerRecoveryCenter s θ_start ∈
            spacerRecoveryWedge s θ_start ∩ closedBall (spacerRecoveryCenter s θ_start) (s / 64) :=
          ⟨spacerRecoveryCenter_mem_wedge hs θ_start, mem_closedBall_self (by positivity)⟩
        rw [heqφ hmem, hanchor₀ hlt]
    | succ m ih =>
      intro hmp
      obtain ⟨Φprev, heq0_prev, hprops_prev, hglue_prev, hanc_prev⟩ := ih (Nat.le_of_succ_le hmp)
      let i_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let θ_cur : ℝ := θ (m + 1)
      let θ_prev : ℝ := θ m
      let θ_k_new : ℝ := θ_prev + 1 / 32
      have hθ_step : θ_cur = θ_prev + 1 / 16 := by
        dsimp only [θ_cur, θ_prev, θ]; push_cast; ring
      have hθk_dist_prev : |θ_k_new - θ_prev| ≤ 1 / 32 := by
        dsimp only [θ_k_new]; rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]
      have hθk_dist_cur : |θ_k_new - θ_cur| ≤ 1 / 32 := by
        dsimp only [θ_k_new]; rw [hθ_step]
        rw [show θ_prev + 1 / 32 - (θ_prev + 1 / 16) = -(1 / 32 : ℝ) by ring, abs_neg,
          abs_of_nonneg (by norm_num)]
      have hθcur_lo : θ_lo < θ_cur - 1 / 4 := by
        dsimp only [θ_cur, θ]
        have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hsub_ang_lo, hm0]
      have hθcur_hi : θ_cur + 1 / 4 < θ_hi := by
        dsimp only [θ_cur, θ]
        have hmpR : ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
        linarith only [hsub_ang_hi, hmpR]
      obtain ⟨_, hsm, hmin, hslope, hlip, hlower, hroom, hht_w⟩ := hwall_data θ_cur hθcur_lo hθcur_hi
      set k_new := spacerRecoveryCenter s θ_k_new
      have hball_prev : closedBall k_new (s / 64) ⊆ spacerRecoveryWedge s θ_prev :=
        cm1_spacerRecoveryWedge_anchor_ball_subset hs hθk_dist_prev
      have hball_cur : closedBall k_new (s / 64) ⊆ spacerRecoveryWedge s θ_cur :=
        cm1_spacerRecoveryWedge_anchor_ball_subset hs hθk_dist_cur
      have hsect_agree : ∀ u ∈ closedBall k_new (s / 64),
          cm1SectorLog θ_cur u = cm1SectorLog θ_prev u := fun u hu =>
        cm1_sectorLog_eqOn_wedges hs
          (by rw [hθ_step, show θ_prev + 1 / 16 - θ_prev = 1 / 16 by ring,
            abs_of_nonneg (by norm_num)]; norm_num)
          (hball_cur hu) (hball_prev hu)
      have hprev_data := hprops_prev i_m
      -- Transfer initial conditions on `wedge_cur ∩ closedBall k_new (s / 64)` from `Φprev i_m`
      have hcont_new0 : ContinuousOn (Φprev i_m)
          (spacerRecoveryWedge s θ_cur ∩ closedBall k_new (s / 64)) :=
        hprev_data.1.mono (inter_subset_right.trans hball_prev)
      have hinit_new0 : ∀ u ∈ spacerRecoveryWedge s θ_cur ∩ closedBall k_new (s / 64),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φprev i_m u)) = u ∧
          (u_lo (cm1SectorLog θ_cur u) < regularLocusCartesian ctx.Q (Φprev i_m u) 2 ∧
            regularLocusCartesian ctx.Q (Φprev i_m u) 2 - u_lo (cm1SectorLog θ_cur u) ≤
              C_ceil ^ (m + 1) * w_start) ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φprev i_m u) := by
        intro u hu
        have huP := hprev_data.2.1 u (hball_prev hu.2)
        rw [hsect_agree u hu.2]
        exact ⟨huP.1, ⟨huP.2.1, huP.2.2.1⟩, huP.2.2.2.1⟩
      -- Transfer `TrappedPresence` from `Φprev i_m` at `k_new`
      have hR1_sub : closedBall k_new (spacerR1 R) ⊆ spacerRecoveryWedge s θ_prev :=
        (closedBall_subset_closedBall (cm1_spacerR1_le_s_div_64 hs hRle)).trans hball_prev
      have hpres_new0 : ∃ y, ctx.Y y ∈ trappedRegion
          (spacerRecoveryWedge s θ_cur ∩ closedBall k_new (s / 64))
          (fun u => u_lo (cm1SectorLog θ_cur u))
          (fun z => regularLocusCartesian ctx.Q (Φprev i_m z) 2) := by
        obtain ⟨y, ⟨_, hlow_y, hhigh_y⟩, hclose_y⟩ := hprev_data.2.2 k_new hR1_sub
        have hproj_dist : ‖spatialGraphProjection 0 1 (ctx.Y y) - k_new‖ < spacerR1 R := by
          have hb := horizontal_complex_projection_norm_le
            (ctx.Y y - wallMidpoint (fun u => u_lo (cm1SectorLog θ_prev u))
              (fun z => regularLocusCartesian ctx.Q (Φprev i_m z) 2) k_new)
          rw [spatialGraphProjection_sub_wallMidpoint] at hb
          linarith only [hb, hclose_y]
        have hy_ball : spatialGraphProjection 0 1 (ctx.Y y) ∈ closedBall k_new (s / 64) := by
          rw [mem_closedBall, dist_eq_norm]
          exact hproj_dist.le.trans (cm1_spacerR1_le_s_div_64 hs hRle)
        refine ⟨y, ⟨hball_cur hy_ball, hy_ball⟩, ?_, hhigh_y⟩
        dsimp only
        rw [hsect_agree _ hy_ball]
        exact hlow_y
      -- Transfer `hanchor` to `θ_k_new` (interior via circular arc, or boundary cap!)
      have hθk_gt : -((N : ℝ) * Real.pi) < θ_k_new := by
        dsimp only [θ_k_new, θ_prev, θ]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith only [hθ_start_strip, hm0]
      have hstrip_new : θ_k_new < (N : ℝ) * Real.pi →
          (Φprev i_m k_new : ℂ) = φstrip (2 * s, θ_k_new) := by
        intro hlt_N
        let θ_last_k := if m = 0 then θ_start else θ (m - 1) + 1 / 32
        have hlast_dist : |θ_last_k - θ_prev| ≤ 1 / 16 := by
          by_cases hm0 : m = 0
          · subst hm0; simp [θ_last_k, θ_prev, θ]
          · simp only [θ_last_k, hm0, ↓reduceIte, θ_prev, θ]
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
              exact_mod_cast this
            rw [show θ_start + ((m - 1 : ℕ) : ℝ) * (1 / 16) + 1 / 32 -
                (θ_start + (m : ℝ) * (1 / 16)) = -(1 / 32 : ℝ) by nlinarith only [hcast],
              abs_neg, abs_of_nonneg (by norm_num)]
            norm_num
        have hlast_lt_new : θ_last_k < θ_k_new := by
          by_cases hm0 : m = 0
          · subst hm0; simp [θ_last_k, θ_k_new, θ_prev, θ]
          · simp only [θ_last_k, hm0, ↓reduceIte, θ_k_new, θ_prev, θ]
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
              exact_mod_cast this
            nlinarith only [hcast]
        have hlast_gt : -((N : ℝ) * Real.pi) < θ_last_k := by
          by_cases hm0 : m = 0
          · subst hm0; simp only [θ_last_k, ↓reduceIte]; exact hθ_start_strip
          · simp only [θ_last_k, hm0, ↓reduceIte, θ]
            have h0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith only [hθ_start_strip, h0]
        have hlast_eq := hanc_prev (hlast_lt_new.trans hlt_N)
        exact cm1_spacer_wedge_strip_arc_agree ctx hs strip hlast_dist
          (hθk_dist_prev.trans (by norm_num)) ⟨hlast_gt, hlast_lt_new.trans hlt_N⟩ ⟨hθk_gt, hlt_N⟩
          hprev_data.1 (fun u hu => (hprev_data.2.1 u hu).1)
          (fun u hu => (hprev_data.2.1 u hu).2.2.2.1) hlast_eq
      have hanc_new : k_new.re ≤ -(7 * s / 4) ∨
          (θ_k_new ∈ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) ∧
            (Φprev i_m k_new : ℂ) = φstrip (2 * s, θ_k_new)) := by
        by_cases hlt_N : θ_k_new < (N : ℝ) * Real.pi
        · exact Or.inr ⟨⟨hθk_gt, hlt_N⟩, hstrip_new hlt_N⟩
        · push Not at hlt_N
          have hle_cap : θ_k_new ≤ (N : ℝ) * Real.pi + 3 / 8 := by
            have hmpR : ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
            have h1 : θ_k_new ≤ θ_cur := by dsimp only [θ_k_new]; linarith only [hθ_step]
            dsimp only [θ_cur, θ] at h1
            linarith only [h1, hmpR, hθ_end_cap]
          exact Or.inl (cm1_spacerRecoveryWedge_cos_boundary_cap hs oddN
            (Or.inl (abs_le.mpr ⟨by linarith only [hlt_N], by linarith only [hle_cap]⟩)))
      have hpow_next : C_ceil ^ (m + 2) * w_start ≤ C_ceil ^ (p + 1) * w_start :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 (Nat.succ_le_succ hmp)) hwin0
      obtain ⟨φ_new, hcont_new, heq_new, hprops_new, hpres_new⟩ :=
        cm1_spacer_recovery_wedge_unified_of_TI ctx hsm hmin hδ0 hδsmall hslope hlip hlower
          hs hK (by positivity : (0 : ℝ) ≤ s / 64) (hθk_dist_cur.trans (by norm_num))
          (cm1_wedge_thickening_subset_polarSector hs hRpos hRle) hroom oddN strip haBound hht_w
          hθη eta (by rw [show C_ceil * (C_ceil ^ (m + 1) * w_start) = C_ceil ^ (m + 2) * w_start by
            rw [pow_succ']; ring])
          (hpow_next.trans hw_top_star) (by linarith only [hpow_next, hRf_chain])
          (Φprev i_m) hcont_new0 hinit_new0 hanc_new hpres_new0
      -- Assemble `Φ : Fin (m + 2) → ...`
      let Φ : Fin (m + 2) → ℂ → barrierRegularLocus ctx.Q := fun j =>
        if hj : j.1 < m + 1 then Φprev ⟨j.1, hj⟩ else φ_new
      have hΦ_prev : ∀ j : Fin (m + 1), Φ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = Φprev j := fun j => by
        simp only [Φ, dite_eq_left j.2]
      have hΦ_last : Φ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = φ_new := by
        simp only [Φ, Nat.lt_irrefl, ↓reduceDIte]
      have hglue_last : EqOn (Φprev i_m) φ_new
          (spacerRecoveryWedge s θ_prev ∩ spacerRecoveryWedge s θ_cur) := by
        obtain ⟨_, _, regX, _, _, _⟩ :=
          canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ
            ctx.core ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
            (barrierRegularLocus_regular ctx.Q)
        have hκlt : spacerKappa < 1 := by norm_num [spacerKappa]
        have hk_both : k_new ∈ spacerRecoveryWedge s θ_prev ∩ spacerRecoveryWedge s θ_cur :=
          ⟨hball_prev (mem_closedBall_self (by positivity)),
            hball_cur (mem_closedBall_self (by positivity))⟩
        have hk_eq : Φprev i_m k_new = φ_new k_new :=
          (heq_new ⟨hk_both.2, mem_closedBall_self (by positivity)⟩).symm
        exact @lift_eqOn_of_isPreconnected (barrierRegularLocus ctx.Q) ℂ _ _ _
          (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y))
          (spacerRecoveryWedge s θ_prev ∩ spacerRecoveryWedge s θ_cur)
          ((spacerRecoveryWedge_convex s θ_prev).inter
            (spacerRecoveryWedge_convex s θ_cur)).isPreconnected
          (Φprev i_m) φ_new
          (hprev_data.1.mono inter_subset_left) (hcont_new.mono inter_subset_right)
          (fun u hu => (hprev_data.2.1 u hu.1).1.trans (hprops_new u hu.2).1.symm)
          (fun u hu => horizontal_locally_injective_of_chart_tilt regX hκlt
            (hprev_data.2.1 u hu.1).2.2.2.1)
          k_new hk_both hk_eq
      refine ⟨Φ, ?_, ?_, ?_, ?_⟩
      · simpa only [hΦ_prev ⟨0, Nat.zero_lt_succ m⟩] using heq0_prev
      · intro j
        by_cases hj : j.1 < m + 1
        · simp only [Φ, dite_eq_left hj]
          exact hprops_prev ⟨j.1, hj⟩
        · have hj_eq : j.1 = m + 1 := by omega
          simp only [Φ, dite_eq_right hj, hj_eq]
          exact ⟨hcont_new, hprops_new, hpres_new⟩
      · intro j hj
        by_cases hjm : j.1 + 1 < m + 1
        · have hj0 : j.1 < m + 1 := by omega
          simp only [Φ, dite_eq_left hj0, dite_eq_left hjm]
          exact hglue_prev ⟨j.1, hj0⟩ hjm
        · have hjeq : j.1 = m := by omega
          have hj0 : j.1 < m + 1 := by omega
          simp only [Φ, dite_eq_left hj0, hjeq, Nat.lt_irrefl, ↓reduceDIte]
          exact hglue_last
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hΦ_last]
        intro hlt
        have hk_mem : k_new ∈ spacerRecoveryWedge s θ_cur ∩ closedBall k_new (s / 64) :=
          ⟨hball_cur (mem_closedBall_self (by positivity)), mem_closedBall_self (by positivity)⟩
        rw [heq_new hk_mem, hstrip_new hlt]
  obtain ⟨Φ, heq0, hprops, hglue, _⟩ := hbuild p le_rfl
  exact ⟨Φ, heq0, hprops, hglue⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_escape_extend_radial
#print axioms TwoAxisHelicoid.cm1_spacer_recovery_wedge_unified_of_TI
#print axioms TwoAxisHelicoid.cm1_spacer_wedge_strip_arc_agree
#print axioms TwoAxisHelicoid.cm1_spacer_recover_chain_up
