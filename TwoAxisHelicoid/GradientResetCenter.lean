import TwoAxisHelicoid.GradientResetSegment

/-!
# Gradient reset, part 5: Step 3 of the proof (the centre `h₀` and the bound (3.1))

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.3 Steps 3 and (6.3)
(task key `grlean`).

Let `g` be the Gauss field on `Q_L` with `|g| ≤ 0.4143`, `h` a primitive of
`η = gradientResetLogFormOf g`, `g* = g 0`, and `h_lin = gradientResetLin g*`,
`h_lin(ζ) = F* conj(e^ζ) + G* e^ζ` (the ellipse map). With `h₀ = h 0 - h_lin 0` and
`err = h - h₀ - h_lin`:
* `gradient_reset_err_bound`: if `|g - g*| ≤ 1/50` on `Q_L` then `|err ζ| ≤ 0.1763 e^{Re ζ}`
  (study: `Λ c* (1+2π) e^s ≤ 0.1763 e^s`);
* `gradient_reset_center_lower`: then `|h ζ - h₀| ≥ 0.677 e^{Re ζ}` (study (3.1));
* `gradient_reset_period_zero`: if `g` oscillates by at most `π α` on the circle `Re ζ = 0`,
  the period defect `P(0) = h(2πi) - h(0)` has `|P(0)| ≤ 2π·1.21·πα` (study (6.3)).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The ellipse map `h_lin(ζ) = F(g₀) conj(e^ζ) + G(g₀) e^ζ`. -/
def gradientResetLin (g₀ : ℂ) (ζ : ℂ) : ℂ := gradientResetForm g₀ (exp ζ)

theorem gradient_reset_lin_hasFDerivAt (g₀ ζ : ℂ) :
    HasFDerivAt (gradientResetLin g₀) (gradientResetLogFormOf (fun _ => g₀) ζ) ζ :=
  (gradientResetForm g₀).hasFDerivAt.comp ζ (sublinear_sep_exp_hasFDerivAt ζ)

theorem gradient_reset_lin_period (g₀ : ℂ) :
    gradientResetLin g₀ (2 * Real.pi * I) = gradientResetLin g₀ 0 := by
  simp only [gradientResetLin, exp_two_pi_mul_I, exp_zero]

theorem gradient_reset_lin_norm_ge {g₀ : ℂ} (hg : ‖g₀‖ ≤ 0.4143) (ζ : ℂ) :
    0.8534 * Real.exp ζ.re ≤ ‖gradientResetLin g₀ ζ‖ := by
  have h := gradient_reset_form_exp_norm_ge hg (exp ζ)
  rwa [Complex.norm_exp] at h

theorem gradient_reset_expDeriv_continuous : Continuous sublinearSepExpDeriv := by
  have h : fderiv ℝ (fun y : ℂ => exp y) = sublinearSepExpDeriv :=
    funext fun z => (sublinear_sep_exp_hasFDerivAt z).fderiv
  rw [← h]
  exact (Complex.contDiff_exp (𝕜 := ℝ) (n := 1)).continuous_fderiv one_ne_zero

theorem gradient_reset_linForm_continuous (g₀ : ℂ) :
    Continuous (gradientResetLogFormOf (fun _ => g₀)) :=
  continuous_const.clm_comp gradient_reset_expDeriv_continuous

/-- The derivative of `err = h - h₀ - h_lin` along a direction, bounded by the bootstrap. -/
theorem gradient_reset_err_deriv_le {g : ℂ → ℂ} {z : ℂ} (hz : ‖g z‖ ≤ 0.4143)
    (h0 : ‖g 0‖ ≤ 0.4143) (d : ℂ) :
    ‖(gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z) d‖ ≤
      1.21 * ‖g z - g 0‖ * (‖d‖ * Real.exp z.re) := by
  rw [sub_apply, gradientResetLogFormOf_apply, gradientResetLogFormOf_apply,
    ← gradient_reset_norm_mul_exp]
  exact gradient_reset_form_sub_le hz h0 _

/-- **Step 3**: `|h - h₀ - h_lin| ≤ 0.1763 e^{Re ζ}` on `Q_L` under the bootstrap. -/
theorem gradient_reset_err_bound {L : ℝ} {g h : ℂ → ℂ} (hL : 0 ≤ L)
    (gbound : ∀ ζ ∈ gradientResetRect L, ‖g ζ‖ ≤ 0.4143)
    (hprim : ∀ ζ ∈ gradientResetRect L,
      HasFDerivWithinAt h (gradientResetLogFormOf g ζ) (gradientResetRect L) ζ)
    (ηcont : ContinuousOn (gradientResetLogFormOf g) (gradientResetRect L))
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {ζ : ℂ}
    (hζ : ζ ∈ gradientResetRect L) :
    ‖h ζ - (h 0 - gradientResetLin (g 0) 0) - gradientResetLin (g 0) ζ‖ ≤
      0.1763 * Real.exp ζ.re := by
  have hQ0 := gradient_reset_rect_zero_mem hL
  have hg0 := gbound 0 hQ0
  set e : ℂ → ℂ := fun z => h z - (h 0 - gradientResetLin (g 0) 0) - gradientResetLin (g 0) z
    with he
  have he0 : e 0 = 0 := by simp only [he]; ring
  have hderiv : ∀ z ∈ gradientResetRect L, HasFDerivWithinAt e
      (gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) z := fun z hz =>
    ((hprim z hz).sub_const _).sub (gradient_reset_lin_hasFDerivAt (g 0) z).hasFDerivWithinAt
  have hlincont : ContinuousOn (fun z => gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) := (gradient_reset_linForm_continuous (g 0)).continuousOn
  have hDcont : ContinuousOn
      (fun z => gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) := ηcont.sub hlincont
  have hD : ∀ z ∈ gradientResetRect L, ∀ d : ℂ,
      ‖(gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z) d‖ ≤
        0.0242 * (‖d‖ * Real.exp z.re) := by
    intro z hz d
    refine (gradient_reset_err_deriv_le (gbound z hz) hg0 d).trans ?_
    have hb := boot z hz
    have hpos : 0 ≤ ‖d‖ * Real.exp z.re := by positivity
    nlinarith
  have hx0 : 0 ≤ ζ.re := hζ.1
  have hy0 : 0 ≤ ζ.im := hζ.2.2.1
  -- horizontal leg `0 → Re ζ`
  have hseg1 : ∀ t ∈ Icc (0:ℝ) ζ.re, (0:ℂ) + (t : ℂ) * 1 ∈ gradientResetRect L := by
    intro t ht
    rw [zero_add, mul_one]
    exact gradient_reset_rect_bottom ⟨ht.1, ht.2.trans hζ.2.1⟩
  have hftc1 := gradient_reset_segment_ftc hderiv hx0 hseg1
    (gradient_reset_segment_continuousOn_clm hDcont hseg1 1)
  simp only [zero_add, mul_one] at hftc1
  have hb1 : ‖e ζ.re - e 0‖ ≤ 0.0242 * (Real.exp ζ.re - 1) := by
    rw [← hftc1]
    have hint : ∫ t in (0:ℝ)..ζ.re, 0.0242 * Real.exp t = 0.0242 * (Real.exp ζ.re - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    rw [← hint]
    refine intervalIntegral.norm_integral_le_of_norm_le hx0 (Eventually.of_forall fun t ht => ?_)
      ((Real.continuous_exp.const_smul (0.0242:ℝ)).intervalIntegrable 0 ζ.re)
    have h := hD (t : ℂ) (gradient_reset_rect_bottom ⟨ht.1.le, ht.2.trans hζ.2.1⟩) 1
    simpa using h
  -- vertical leg `Re ζ → ζ`
  have hseg2 : ∀ t ∈ Icc (0:ℝ) ζ.im, (ζ.re : ℂ) + (t : ℂ) * I ∈ gradientResetRect L :=
    fun t ht => gradient_reset_rect_vertical ⟨hζ.1, hζ.2.1⟩ ⟨ht.1, ht.2.trans hζ.2.2.2⟩
  have hftc2 := gradient_reset_segment_ftc hderiv hy0 hseg2
    (gradient_reset_segment_continuousOn_clm hDcont hseg2 I)
  rw [re_add_im] at hftc2
  have hb2 : ‖e ζ - e ζ.re‖ ≤ 0.0242 * Real.exp ζ.re * (2 * Real.pi) := by
    rw [← hftc2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 0.0242 * Real.exp ζ.re) ?_).trans ?_
    · intro t ht
      have ht' : t ∈ Icc (0:ℝ) ζ.im := by
        rw [uIoc_of_le hy0] at ht
        exact ⟨ht.1.le, ht.2⟩
      have h := hD _ (hseg2 t ht') I
      have hre : ((ζ.re : ℂ) + (t : ℂ) * I).re = ζ.re := by simp
      rw [hre, norm_I, one_mul] at h
      exact h
    · rw [sub_zero, abs_of_nonneg hy0]
      exact mul_le_mul_of_nonneg_left hζ.2.2.2 (by positivity)
  have htri : ‖e ζ‖ ≤ ‖e ζ - e ζ.re‖ + ‖e ζ.re - e 0‖ := by
    have : e ζ = (e ζ - e ζ.re) + (e ζ.re - e 0) := by rw [he0]; ring
    calc ‖e ζ‖ = ‖(e ζ - e ζ.re) + (e ζ.re - e 0)‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  have hexp : 0 < Real.exp ζ.re := Real.exp_pos _
  have hpi := Real.pi_lt_d4
  change ‖e ζ‖ ≤ _
  nlinarith [mul_pos (sub_pos.mpr hpi) hexp]

/-- **(3.1)**: `|h - h₀| ≥ 0.677 e^{Re ζ}` on `Q_L` under the bootstrap. -/
theorem gradient_reset_center_lower {L : ℝ} {g h : ℂ → ℂ} (hL : 0 ≤ L)
    (gbound : ∀ ζ ∈ gradientResetRect L, ‖g ζ‖ ≤ 0.4143)
    (hprim : ∀ ζ ∈ gradientResetRect L,
      HasFDerivWithinAt h (gradientResetLogFormOf g ζ) (gradientResetRect L) ζ)
    (ηcont : ContinuousOn (gradientResetLogFormOf g) (gradientResetRect L))
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {ζ : ℂ}
    (hζ : ζ ∈ gradientResetRect L) :
    0.677 * Real.exp ζ.re ≤ ‖h ζ - (h 0 - gradientResetLin (g 0) 0)‖ := by
  have herr := gradient_reset_err_bound hL gbound hprim ηcont boot hζ
  have hlin := gradient_reset_lin_norm_ge (gbound 0 (gradient_reset_rect_zero_mem hL)) ζ
  have htri : ‖gradientResetLin (g 0) ζ‖ ≤ ‖h ζ - (h 0 - gradientResetLin (g 0) 0)‖ +
      ‖h ζ - (h 0 - gradientResetLin (g 0) 0) - gradientResetLin (g 0) ζ‖ := by
    have := norm_sub_le (h ζ - (h 0 - gradientResetLin (g 0) 0))
      (h ζ - (h 0 - gradientResetLin (g 0) 0) - gradientResetLin (g 0) ζ)
    rwa [sub_sub_cancel] at this
  have hexp : 0 < Real.exp ζ.re := Real.exp_pos _
  linarith

/-- **(6.3)**: the period defect at `s = 0`, `|h(2πi) - h(0)| ≤ 2π · 1.21 · πα`, given that
`g` oscillates by at most `πα` on the circle `Re ζ = 0`. -/
theorem gradient_reset_period_zero {L α : ℝ} {g h : ℂ → ℂ} (hL : 0 ≤ L)
    (gbound : ∀ ζ ∈ gradientResetRect L, ‖g ζ‖ ≤ 0.4143)
    (hprim : ∀ ζ ∈ gradientResetRect L,
      HasFDerivWithinAt h (gradientResetLogFormOf g ζ) (gradientResetRect L) ζ)
    (ηcont : ContinuousOn (gradientResetLogFormOf g) (gradientResetRect L))
    (circle : ∀ ζ ∈ gradientResetRect L, ∀ ζ' ∈ gradientResetRect L, ζ.re = ζ'.re →
      ‖g ζ - g ζ'‖ ≤ Real.pi * α) :
    ‖h (2 * Real.pi * I) - h 0‖ ≤ 2 * Real.pi * (1.21 * (Real.pi * α)) := by
  have hQ0 := gradient_reset_rect_zero_mem hL
  have hg0 := gbound 0 hQ0
  set e : ℂ → ℂ := fun z => h z - gradientResetLin (g 0) z with he
  have hderiv : ∀ z ∈ gradientResetRect L, HasFDerivWithinAt e
      (gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) z := fun z hz =>
    (hprim z hz).sub (gradient_reset_lin_hasFDerivAt (g 0) z).hasFDerivWithinAt
  have hlincont : ContinuousOn (fun z => gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) := (gradient_reset_linForm_continuous (g 0)).continuousOn
  have hDcont : ContinuousOn
      (fun z => gradientResetLogFormOf g z - gradientResetLogFormOf (fun _ => g 0) z)
      (gradientResetRect L) := ηcont.sub hlincont
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hseg : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), (0:ℂ) + (t : ℂ) * I ∈ gradientResetRect L := by
    intro t ht
    have := gradient_reset_rect_vertical (L := L) (c := 0) ⟨le_rfl, hL⟩ ht
    simpa using this
  have hftc := gradient_reset_segment_ftc hderiv h2pi hseg
    (gradient_reset_segment_continuousOn_clm hDcont hseg I)
  simp only [zero_add] at hftc
  have hP : h (2 * Real.pi * I) - h 0 = e (2 * Real.pi * I) - e 0 := by
    simp only [he, gradient_reset_lin_period]; ring
  rw [hP, show (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1.21 * (Real.pi * α)) ?_).trans ?_
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) (2 * Real.pi) := by
      rw [uIoc_of_le h2pi] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hmem : (0:ℂ) + (t : ℂ) * I ∈ gradientResetRect L := hseg t ht'
    rw [zero_add] at hmem
    refine (gradient_reset_err_deriv_le (gbound _ hmem) hg0 I).trans ?_
    have hc := circle _ hmem 0 hQ0 (by simp)
    have hre : ((t : ℂ) * I).re = 0 := by simp
    rw [hre, Real.exp_zero, norm_I, one_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · rw [sub_zero, abs_of_nonneg h2pi, mul_comm]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_err_bound
#print axioms TwoAxisHelicoid.gradient_reset_center_lower
#print axioms TwoAxisHelicoid.gradient_reset_period_zero
