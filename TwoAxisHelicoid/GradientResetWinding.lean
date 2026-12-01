import TwoAxisHelicoid.GradientResetEdge

/-!
# Gradient reset, part 8: Step 7 (winding) and the main estimate

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.3 Steps 2 (main
estimate) and 7 (task key `grlean`).

* `gradient_reset_mobius_im`: for `|Y| ≤ k|X|`, `k < 1`:
  `Im(-i (X - Y)/(X + Y)) ≤ -(1-k)/(1+k)` (the study's `|κ| ≤ k` Möbius bound).
* `gradient_reset_lin_ratio_im`: for the ellipse map, `Im(∂_θ h_lin / h_lin) ≤ -0.7069`
  (study: `-1/√2`).
* `gradient_reset_ratio_close`: the actual ratio `∂_θ h/(h - h₀)` is within `0.4045` of the
  ellipse ratio (study: `0.404`).
* `GradientResetCore.winding_lower`: `|Ω(c)| ≥ 2π · 0.3024` (study: `1.89`).
* `GradientResetCore.main_estimate`: the study's main estimate (Steps 3–7): if
  `|g - g*| ≤ 1/50` on `Q_L`, then `|g - g*| ≤ 39 α` on `Q_L`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The Möbius bound. -/
theorem gradient_reset_mobius_im {X Y : ℂ} {k : ℝ} (hk1 : k < 1) (hX : X ≠ 0)
    (hY : ‖Y‖ ≤ k * ‖X‖) : (-I * ((X - Y) / (X + Y))).im ≤ -((1 - k) / (1 + k)) := by
  have hx : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hy0 : 0 ≤ ‖Y‖ := norm_nonneg Y
  have hk0 : 0 ≤ k := by nlinarith [hy0.trans hY]
  have hyx : ‖Y‖ < ‖X‖ := by nlinarith
  have him : (-I * ((X - Y) / (X + Y))).im = -((X - Y) / (X + Y)).re := by simp
  rw [him, neg_le_neg_iff]
  have hXY : X + Y ≠ 0 := by
    intro h0
    have : ‖X‖ = ‖Y‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    linarith
  have hN : 0 < normSq (X + Y) := normSq_pos.mpr hXY
  have hre : ((X - Y) / (X + Y)).re = (‖X‖ ^ 2 - ‖Y‖ ^ 2) / normSq (X + Y) := by
    rw [div_re, ← add_div]
    congr 1
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im]
    ring
  have hNle : normSq (X + Y) ≤ (‖X‖ + ‖Y‖) ^ 2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  rw [hre, le_div_iff₀ hN]
  have h1 : (1 - k) / (1 + k) * normSq (X + Y) ≤ (1 - k) / (1 + k) * (‖X‖ + ‖Y‖) ^ 2 :=
    mul_le_mul_of_nonneg_left hNle (div_nonneg (by linarith) (by linarith))
  have h2 : (1 - k) / (1 + k) * (‖X‖ + ‖Y‖) ^ 2 ≤ ‖X‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (add_nonneg hx.le hy0) (sub_nonneg.mpr hY)]
  linarith

/-- The ellipse ratio: `Im(η_{g₀}(iE)/η_{g₀}(E)) ≤ -0.7069` for `|g₀| ≤ 0.4143`. -/
theorem gradient_reset_lin_ratio_im {g₀ : ℂ} (hg : ‖g₀‖ ≤ 0.4143) {E : ℂ} (hE : E ≠ 0) :
    (gradientResetForm g₀ (I * E) / gradientResetForm g₀ E).im ≤ -0.7069 := by
  have hF := gradient_reset_F_pos (by linarith : ‖g₀‖ < 1)
  have hrat : gradientResetForm g₀ (I * E) / gradientResetForm g₀ E =
      -I * (((gradientResetF g₀ : ℂ) * conj E - gradientResetG g₀ * E) /
        ((gradientResetF g₀ : ℂ) * conj E + gradientResetG g₀ * E)) := by
    rw [gradientResetForm_apply, gradientResetForm_apply, map_mul, conj_I]
    ring
  have hX : (gradientResetF g₀ : ℂ) * conj E ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hF.ne') ((map_ne_zero _).mpr hE)
  have hY : ‖gradientResetG g₀ * E‖ ≤ 0.1717 * ‖(gradientResetF g₀ : ℂ) * conj E‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hF, gradient_reset_norm_G (by linarith)]
    have hx := gradient_reset_norm_sq_le hg
    have hE0 := norm_nonneg E
    have hFE := mul_nonneg hF.le hE0
    nlinarith
  rw [hrat]
  refine (gradient_reset_mobius_im (by norm_num) hX hY).trans ?_
  norm_num

/-- The actual ratio is close to the ellipse ratio. -/
theorem gradient_reset_ratio_close {a a₀ b b₀ : ℂ} {E : ℝ} (hE : 0 < E)
    (hb : 0.677 * E ≤ ‖b‖) (hb₀ : 0.8534 * E ≤ ‖b₀‖) (ha : ‖a - a₀‖ ≤ 0.0242 * E)
    (ha₀ : ‖a₀‖ ≤ 1.2073 * E) (hbb : ‖b - b₀‖ ≤ 0.1763 * E) :
    ‖a / b - a₀ / b₀‖ ≤ 0.4045 := by
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb; nlinarith
  have hb₀0 : b₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb₀; nlinarith
  have hid : a / b - a₀ / b₀ = (a - a₀) * b⁻¹ - a₀ * b⁻¹ * b₀⁻¹ * (b - b₀) := by
    field_simp
    ring
  have hbi : ‖b⁻¹‖ ≤ (0.677 * E)⁻¹ := by rw [norm_inv]; exact inv_anti₀ (by positivity) hb
  have hb₀i : ‖b₀⁻¹‖ ≤ (0.8534 * E)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) hb₀
  have t1 : ‖(a - a₀) * b⁻¹‖ ≤ 0.0242 * E * (0.677 * E)⁻¹ := by
    rw [norm_mul]; gcongr
  have t2 : ‖a₀ * b⁻¹ * b₀⁻¹ * (b - b₀)‖ ≤
      1.2073 * E * (0.677 * E)⁻¹ * (0.8534 * E)⁻¹ * (0.1763 * E) := by
    rw [norm_mul, norm_mul, norm_mul]; gcongr
  have e1 : 0.0242 * E * (0.677 * E)⁻¹ = 0.0242 / 0.677 := by field_simp
  have e2 : 1.2073 * E * (0.677 * E)⁻¹ * (0.8534 * E)⁻¹ * (0.1763 * E) =
      1.2073 * 0.1763 / (0.677 * 0.8534) := by field_simp
  rw [hid]
  calc _ ≤ ‖(a - a₀) * b⁻¹‖ + ‖a₀ * b⁻¹ * b₀⁻¹ * (b - b₀)‖ := norm_sub_le _ _
    _ ≤ 0.0242 / 0.677 + 1.2073 * 0.1763 / (0.677 * 0.8534) := by
        rw [← e1, ← e2]; exact add_le_add t1 t2
    _ ≤ 0.4045 := by norm_num

namespace GradientResetCore

variable {L α : ℝ} {g h : ℂ → ℂ} {j : ℝ → ℝ}

/-- `h ≠ h₀` on `Q_L` under the bootstrap (from (3.1)). -/
theorem center_ne (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) :
    ∀ ζ ∈ gradientResetRect L, h ζ - (h 0 - gradientResetLin (g 0) 0) ≠ 0 := by
  intro ζ hζ h0
  have := gradient_reset_center_lower core.hL core.gbound core.hprim core.ηcont boot hζ
  rw [h0, norm_zero] at this
  nlinarith [Real.exp_pos ζ.re]

/-- **Step 7**, pointwise: `Im(∂_θ h/(h - h₀)) ≤ -0.3024` on `Q_L` under the bootstrap. -/
theorem omega_im_le (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {ζ : ℂ}
    (hζ : ζ ∈ gradientResetRect L) :
    ((h ζ - (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ζ I).im ≤ -0.3024 := by
  have hg0 := core.gbound 0 core.zero_mem
  have hE := Real.exp_pos ζ.re
  have hb := gradient_reset_center_lower core.hL core.gbound core.hprim core.ηcont boot hζ
  have hb₀ := gradient_reset_lin_norm_ge hg0 ζ
  have herr := gradient_reset_err_bound core.hL core.gbound core.hprim core.ηcont boot hζ
  have hnIE : ‖I * exp ζ‖ = Real.exp ζ.re := by rw [norm_mul, norm_I, one_mul, Complex.norm_exp]
  have ha : ‖gradientResetForm (g ζ) (I * exp ζ) - gradientResetForm (g 0) (I * exp ζ)‖ ≤
      0.0242 * Real.exp ζ.re := by
    refine (gradient_reset_form_sub_le (core.gbound ζ hζ) hg0 _).trans ?_
    rw [hnIE]
    have := boot ζ hζ
    nlinarith
  have ha₀ : ‖gradientResetForm (g 0) (I * exp ζ)‖ ≤ 1.2073 * Real.exp ζ.re := by
    refine (gradient_reset_form_norm_le (by linarith) _).trans ?_
    rw [hnIE]
    exact mul_le_mul_of_nonneg_right (gradient_reset_F_add_norm_G hg0) hE.le
  have hbb : ‖(h ζ - (h 0 - gradientResetLin (g 0) 0)) - gradientResetLin (g 0) ζ‖ ≤
      0.1763 * Real.exp ζ.re := herr
  have hclose := gradient_reset_ratio_close hE hb hb₀ ha ha₀ hbb
  have hlin := gradient_reset_lin_ratio_im hg0 (exp_ne_zero ζ)
  rw [gradientResetLogFormOf_apply, inv_mul_eq_div]
  have him := (abs_im_le_norm (gradientResetForm (g ζ) (I * exp ζ) /
      (h ζ - (h 0 - gradientResetLin (g 0) 0)) -
    gradientResetForm (g 0) (I * exp ζ) / gradientResetLin (g 0) ζ))
  rw [sub_im] at him
  have hlin' : (gradientResetForm (g 0) (I * exp ζ) / gradientResetLin (g 0) ζ).im ≤ -0.7069 :=
    hlin
  have habs := le_abs_self ((gradientResetForm (g ζ) (I * exp ζ) /
      (h ζ - (h 0 - gradientResetLin (g 0) 0))).im -
    (gradientResetForm (g 0) (I * exp ζ) / gradientResetLin (g 0) ζ).im)
  linarith

/-- The winding integrand along the circle `Re ζ = c` is continuous. -/
theorem omega_continuousOn (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {c : ℝ} (hc : c ∈ Icc (0:ℝ) L) :
    ContinuousOn (fun t : ℝ => (h ((c : ℂ) + (t : ℂ) * I) -
      (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I)
      (Icc 0 (2 * Real.pi)) := by
  have hseg : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), (c : ℂ) + (t : ℂ) * I ∈ gradientResetRect L :=
    fun t ht => gradient_reset_rect_vertical hc ht
  have hh := (gradient_reset_segment_continuousOn core.hcont hseg).sub
    (continuousOn_const (c := h 0 - gradientResetLin (g 0) 0))
  exact (hh.inv₀ fun t ht => core.center_ne boot _ (hseg t ht)).mul
    (gradient_reset_segment_continuousOn_clm core.ηcont hseg I)

/-- **Step 7**, winding: `|Ω(c)| = |∫₀^{2π} ∂_θ h/(h - h₀) dθ| ≥ 2π · 0.3024`. -/
theorem winding_lower (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {c : ℝ} (hc : c ∈ Icc (0:ℝ) L) :
    0.3024 * (2 * Real.pi) ≤ ‖∫ t in (0:ℝ)..2 * Real.pi, (h ((c : ℂ) + (t : ℂ) * I) -
      (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I‖ := by
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hcont := core.omega_continuousOn boot hc
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) h2pi
  have hcomm := imCLM.intervalIntegral_comp_comm hint
  have him : (∫ t in (0:ℝ)..2 * Real.pi, (h ((c : ℂ) + (t : ℂ) * I) -
      (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I).im
      ≤ ∫ _t in (0:ℝ)..2 * Real.pi, (-0.3024 : ℝ) := by
    rw [← imCLM_apply, ← hcomm]
    refine intervalIntegral.integral_mono_on h2pi
      ((imCLM.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc h2pi)
      intervalIntegrable_const fun t ht => ?_
    rw [imCLM_apply]
    exact core.omega_im_le boot (gradient_reset_rect_vertical hc ht)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at him
  have habs := abs_im_le_norm (∫ t in (0:ℝ)..2 * Real.pi, (h ((c : ℂ) + (t : ℂ) * I) -
      (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I)
  have hneg := neg_abs_le ((∫ t in (0:ℝ)..2 * Real.pi, (h ((c : ℂ) + (t : ℂ) * I) -
      (h 0 - gradientResetLin (g 0) 0))⁻¹ * gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I).im)
  linarith

/-- **The main estimate** (study §3.3 Step 2): if `|g - g*| ≤ 1/50` on `Q_L`, then
`|g - g*| ≤ 39 α` on `Q_L`. -/
theorem main_estimate (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) :
    ∀ p ∈ gradientResetRect L, ‖g p - g 0‖ ≤ 39 * α := by
  intro p hp
  set h₀ := h 0 - gradientResetLin (g 0) 0 with hh₀
  obtain ⟨⟨Ψ, hΨ⟩, hβc⟩ := gradient_reset_beta_primitive (h₀ := h₀) core.gderiv core.hprim
    core.formderiv (core.center_ne boot)
  have hc : p.re ∈ Icc (0:ℝ) L := ⟨hp.1, hp.2.1⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) L := ⟨le_rfl, core.hL⟩
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  set om : ℝ → ℝ → ℂ := fun c t => (h ((c : ℂ) + (t : ℂ) * I) - h₀)⁻¹ *
    gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I with hom
  -- the circle integrals as integrals of `(g - g*) om`
  have hβom : ∀ c t : ℝ, gradientResetBeta g h h₀ ((c : ℂ) + (t : ℂ) * I) I =
      (g ((c : ℂ) + (t : ℂ) * I) - g 0) * om c t := by
    intro c t; rw [gradientResetBeta_apply, hom]; ring
  have hIc := gradient_reset_circle_integral hΨ hβc hc
  have hI0 := gradient_reset_circle_integral hΨ hβc h0
  simp only [hβom] at hIc hI0
  -- drift: `|I(c) - I(0)| ≤ 2.21 α`
  have hdrift := gradient_reset_drift_identity hΨ hβc hc
  have hdb := core.drift_bound boot hc
  rw [← hdrift] at hdb
  have hI0' : Ψ ((((0:ℝ)) : ℂ) + 2 * Real.pi * I) - Ψ (((0:ℝ)) : ℂ) =
      Ψ (2 * Real.pi * I) - Ψ 0 := by simp
  -- `|I(0)| ≤ 2π πα 1.2073/0.677`
  have hosc0 := core.circle_osc_bound boot h0 (w := g 0) fun t ht => by
    have := core.circle _ (gradient_reset_rect_vertical h0 ht) 0 core.zero_mem (by simp)
    exact this
  -- the remainder at `c = Re p`
  have hoscp := core.circle_osc_bound boot hc (w := g p) fun t ht =>
    core.circle _ (gradient_reset_rect_vertical hc ht) p hp (by simp)
  -- decomposition `I(c) = (g p - g*) Ω(c) + R`
  have homint : IntervalIntegrable (om p.re) volume 0 (2 * Real.pi) :=
    (core.omega_continuousOn boot hc).intervalIntegrable_of_Icc h2pi
  have hRint : IntervalIntegrable (fun t => (g ((p.re : ℂ) + (t : ℂ) * I) - g p) * om p.re t)
      volume 0 (2 * Real.pi) := by
    have hseg : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), (p.re : ℂ) + (t : ℂ) * I ∈ gradientResetRect L :=
      fun t ht => gradient_reset_rect_vertical hc ht
    exact (((gradient_reset_segment_continuousOn core.gcont hseg).sub
      (continuousOn_const (c := g p))).mul
      (core.omega_continuousOn boot hc)).intervalIntegrable_of_Icc h2pi
  have hdecomp : ∫ t in (0:ℝ)..2 * Real.pi, (g ((p.re : ℂ) + (t : ℂ) * I) - g 0) * om p.re t =
      (g p - g 0) * (∫ t in (0:ℝ)..2 * Real.pi, om p.re t) +
        ∫ t in (0:ℝ)..2 * Real.pi, (g ((p.re : ℂ) + (t : ℂ) * I) - g p) * om p.re t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (homint.const_mul _) hRint]
    congr 1
    funext t
    ring
  have hwind := core.winding_lower boot hc
  -- combine
  have hmain : ‖g p - g 0‖ * ‖∫ t in (0:ℝ)..2 * Real.pi, om p.re t‖ ≤
      2.21 * α + 2 * (2 * Real.pi * (Real.pi * α * (1.2073 / 0.677))) := by
    rw [← norm_mul]
    have heq : (g p - g 0) * (∫ t in (0:ℝ)..2 * Real.pi, om p.re t) =
        ((Ψ ((p.re : ℂ) + 2 * Real.pi * I) - Ψ p.re) - (Ψ (2 * Real.pi * I) - Ψ 0)) +
          (Ψ (2 * Real.pi * I) - Ψ 0) -
          ∫ t in (0:ℝ)..2 * Real.pi, (g ((p.re : ℂ) + (t : ℂ) * I) - g p) * om p.re t := by
      rw [← hIc, hdecomp]; ring
    rw [heq]
    have hI0n : ‖Ψ (2 * Real.pi * I) - Ψ 0‖ ≤ 2 * Real.pi * (Real.pi * α * (1.2073 / 0.677)) := by
      rw [← hI0', ← hI0]; exact hosc0
    calc _ ≤ ‖((Ψ ((p.re : ℂ) + 2 * Real.pi * I) - Ψ p.re) - (Ψ (2 * Real.pi * I) - Ψ 0)) +
          (Ψ (2 * Real.pi * I) - Ψ 0)‖ +
          ‖∫ t in (0:ℝ)..2 * Real.pi, (g ((p.re : ℂ) + (t : ℂ) * I) - g p) * om p.re t‖ :=
          norm_sub_le _ _
      _ ≤ (‖(Ψ ((p.re : ℂ) + 2 * Real.pi * I) - Ψ p.re) - (Ψ (2 * Real.pi * I) - Ψ 0)‖ +
          ‖Ψ (2 * Real.pi * I) - Ψ 0‖) +
          ‖∫ t in (0:ℝ)..2 * Real.pi, (g ((p.re : ℂ) + (t : ℂ) * I) - g p) * om p.re t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_d4
  have hα := core.hα
  have hn0 := norm_nonneg (g p - g 0)
  have hlow : ‖g p - g 0‖ * (0.3024 * (2 * Real.pi)) ≤
      ‖g p - g 0‖ * ‖∫ t in (0:ℝ)..2 * Real.pi, om p.re t‖ :=
    mul_le_mul_of_nonneg_left hwind hn0
  have hR : 2 * (2 * Real.pi * (Real.pi * α * (1.2073 / 0.677))) ≤ 70.41 * α := by
    have hpp : Real.pi * Real.pi ≤ 9.8697 := by nlinarith [Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hpp hα.le]
  have hlow' : ‖g p - g 0‖ * 1.8999 ≤
      ‖g p - g 0‖ * ‖∫ t in (0:ℝ)..2 * Real.pi, om p.re t‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn0) hlow
    nlinarith
  linarith

end GradientResetCore

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_mobius_im
#print axioms TwoAxisHelicoid.gradient_reset_lin_ratio_im
#print axioms TwoAxisHelicoid.gradient_reset_ratio_close
#print axioms TwoAxisHelicoid.GradientResetCore.winding_lower
#print axioms TwoAxisHelicoid.GradientResetCore.main_estimate
