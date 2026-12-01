import TwoAxisHelicoid.GradientResetDrift

/-!
# Gradient reset, part 7: Step 6 (edge estimates and the bound on the drift)

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.3 Step 6
(task key `grlean`).

`GradientResetCore L α g h j` collects the abstract hypotheses of Steps 1–7 on `Q_L`: the Gauss
field `g` with `|g| ≤ 0.4143`, Lemma B (`gderiv`), the primitive `h` of `η` (`hprim`), `dη = 0`
(`formderiv`), the circle oscillation `|g(c+iθ) - g(c+iθ')| ≤ πα` (Step 1, `circle`) and a
continuous majorant `j ≥ 0` of the slit jump of `g` with `∫₀^L j ≤ α/2` (`jump`, `jint`;
`j = J/2` by (K1)).

* `gradient_reset_edge_pointwise`: the study's decomposition of the edge integrand
  `(g^T - g^B)∂h^T/A + (g^B - g*)[∂P/A - ∂h^B P/(AB)]` and its bound.
* `gradient_reset_ibp`: (6.5), `∫₀^c e^{-s} ∫₀^s j e^σ dσ ds ≤ ∫₀^c j`.
* `gradient_reset_drift_bound`: `|I(c) - I(0)| ≤ 2.21 α` (study: `2.2 α`).
* `gradient_reset_circle_zero_bound`: (6.6), `|I(0)| ≤ 2π · πα · 1.2073/0.677`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The abstract hypotheses of the gradient reset on `Q_L` (study §3.3, Steps 1–7). -/
structure GradientResetCore (L α : ℝ) (g h : ℂ → ℂ) (j : ℝ → ℝ) : Prop where
  hL : 0 ≤ L
  hα : 0 < α
  gbound : ∀ ζ ∈ gradientResetRect L, ‖g ζ‖ ≤ 0.4143
  gderiv : ∀ ζ ∈ gradientResetRect L, ∃ D : ℂ →L[ℝ] ℂ,
    HasFDerivWithinAt g D (gradientResetRect L) ζ ∧
      ∀ e e', D e * gradientResetLogFormOf g ζ e' = D e' * gradientResetLogFormOf g ζ e
  hprim : ∀ ζ ∈ gradientResetRect L,
    HasFDerivWithinAt h (gradientResetLogFormOf g ζ) (gradientResetRect L) ζ
  formderiv : ∀ ζ ∈ gradientResetRect L, ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
    HasFDerivWithinAt (gradientResetLogFormOf g) D (gradientResetRect L) ζ ∧
      ∀ e e', D e e' = D e' e
  circle : ∀ ζ ∈ gradientResetRect L, ∀ ζ' ∈ gradientResetRect L, ζ.re = ζ'.re →
    ‖g ζ - g ζ'‖ ≤ Real.pi * α
  jcont : Continuous j
  jnonneg : ∀ s, 0 ≤ j s
  jump : ∀ s ∈ Icc (0:ℝ) L, ‖g ((s : ℂ) + 2 * Real.pi * I) - g s‖ ≤ j s
  jint : ∫ s in (0:ℝ)..L, j s ≤ α / 2

namespace GradientResetCore

variable {L α : ℝ} {g h : ℂ → ℂ} {j : ℝ → ℝ}

theorem gcont (core : GradientResetCore L α g h j) : ContinuousOn g (gradientResetRect L) :=
  fun ζ hζ => (core.gderiv ζ hζ).choose_spec.1.continuousWithinAt

theorem ηcont (core : GradientResetCore L α g h j) :
    ContinuousOn (gradientResetLogFormOf g) (gradientResetRect L) :=
  fun ζ hζ => (core.formderiv ζ hζ).choose_spec.1.continuousWithinAt

theorem hcont (core : GradientResetCore L α g h j) : ContinuousOn h (gradientResetRect L) :=
  fun ζ hζ => (core.hprim ζ hζ).continuousWithinAt

theorem zero_mem (core : GradientResetCore L α g h j) : (0:ℂ) ∈ gradientResetRect L :=
  gradient_reset_rect_zero_mem core.hL

end GradientResetCore

/-- The edge integrand: decomposition and bound (study Step 6, (6.1)–(6.2)). -/
theorem gradient_reset_edge_pointwise {gT gB g0 A B ηT ηB : ℂ} {jv E : ℝ} (hE : 0 < E)
    (hA : 0.677 * E ≤ ‖A‖) (hB : 0.677 * E ≤ ‖B‖) (hjump : ‖gT - gB‖ ≤ jv)
    (hboot : ‖gB - g0‖ ≤ 1 / 50) (hηT : ‖ηT‖ ≤ 1.2073 * E) (hηB : ‖ηB‖ ≤ 1.2073 * E)
    (hdη : ‖ηT - ηB‖ ≤ 1.21 * jv * E) :
    ‖(gT - g0) * A⁻¹ * ηT - (gB - g0) * B⁻¹ * ηB‖ ≤
      (1.2073 / 0.677 + 1.21 / (50 * 0.677)) * jv + 1.2073 / (50 * 0.677 ^ 2) * (‖A - B‖ / E) := by
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hA; nlinarith
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hB; nlinarith
  have hid : (gT - g0) * A⁻¹ * ηT - (gB - g0) * B⁻¹ * ηB =
      (gT - gB) * A⁻¹ * ηT + ((gB - g0) * A⁻¹ * (ηT - ηB) -
        (gB - g0) * A⁻¹ * B⁻¹ * ηB * (A - B)) := by
    field_simp
    ring
  have hAi : ‖A⁻¹‖ ≤ (0.677 * E)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) hA
  have hBi : ‖B⁻¹‖ ≤ (0.677 * E)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) hB
  have hj0 : 0 ≤ jv := (norm_nonneg _).trans hjump
  have t1 : ‖(gT - gB) * A⁻¹ * ηT‖ ≤ jv * (0.677 * E)⁻¹ * (1.2073 * E) := by
    rw [norm_mul, norm_mul]; gcongr
  have t2 : ‖(gB - g0) * A⁻¹ * (ηT - ηB)‖ ≤ 1 / 50 * (0.677 * E)⁻¹ * (1.21 * jv * E) := by
    rw [norm_mul, norm_mul]; gcongr
  have t3 : ‖(gB - g0) * A⁻¹ * B⁻¹ * ηB * (A - B)‖ ≤
      1 / 50 * (0.677 * E)⁻¹ * (0.677 * E)⁻¹ * (1.2073 * E) * ‖A - B‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]; gcongr
  have e1 : jv * (0.677 * E)⁻¹ * (1.2073 * E) = 1.2073 / 0.677 * jv := by field_simp
  have e2 : 1 / 50 * (0.677 * E)⁻¹ * (1.21 * jv * E) = 1.21 / (50 * 0.677) * jv := by field_simp
  have e3 : 1 / 50 * (0.677 * E)⁻¹ * (0.677 * E)⁻¹ * (1.2073 * E) * ‖A - B‖ =
      1.2073 / (50 * 0.677 ^ 2) * (‖A - B‖ / E) := by field_simp
  rw [hid]
  calc _ ≤ ‖(gT - gB) * A⁻¹ * ηT‖ + (‖(gB - g0) * A⁻¹ * (ηT - ηB)‖ +
        ‖(gB - g0) * A⁻¹ * B⁻¹ * ηB * (A - B)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ _ := by
        have e4 : (1.2073 / 0.677 + 1.21 / (50 * 0.677)) * jv +
            1.2073 / (50 * 0.677 ^ 2) * (‖A - B‖ / E) = 1.2073 / 0.677 * jv +
            1.21 / (50 * 0.677) * jv + 1.2073 / (50 * 0.677 ^ 2) * (‖A - B‖ / E) := by ring
        rw [e4]
        linarith [t1, t2, t3, e1, e2, e3]

/-- (6.5): `∫₀^c e^{-s} (∫₀^s j(σ) e^σ dσ) ds ≤ ∫₀^c j`, by integrating
`(∫₀^s j - e^{-s}∫₀^s j e^σ)' = e^{-s} ∫₀^s j e^σ`. -/
theorem gradient_reset_ibp {jf : ℝ → ℝ} (hj : Continuous jf) (hj0 : ∀ s, 0 ≤ jf s) {c : ℝ}
    (hc : 0 ≤ c) :
    ∫ t in (0:ℝ)..c, Real.exp (-t) * ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ ≤
      ∫ t in (0:ℝ)..c, jf t := by
  have hjexp : Continuous fun σ => jf σ * Real.exp σ := hj.mul Real.continuous_exp
  have hK : ∀ t, HasDerivAt (fun t => ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ)
      (jf t * Real.exp t) t := fun t => (hjexp.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hJ : ∀ t, HasDerivAt (fun t => ∫ σ in (0:ℝ)..t, jf σ) (jf t) t :=
    fun t => (hj.integral_hasStrictDerivAt 0 t).hasDerivAt
  have he : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := fun t => by
    simpa using (hasDerivAt_neg t).exp
  have hΦ : ∀ t, HasDerivAt (fun t => (∫ σ in (0:ℝ)..t, jf σ) -
      Real.exp (-t) * ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ)
      (Real.exp (-t) * ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ) t := by
    intro t
    have h := (hJ t).sub ((he t).mul (hK t))
    convert h using 1
    have hee : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination (jf t) * hee
  have hKc : Continuous fun t => ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ :=
    continuous_iff_continuousAt.2 fun t => (hK t).continuousAt
  have hcont : Continuous fun t => Real.exp (-t) * ∫ σ in (0:ℝ)..t, jf σ * Real.exp σ :=
    (Real.continuous_exp.comp continuous_neg).mul hKc
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hΦ t) (hcont.intervalIntegrable 0 c)]
  have hK0 : 0 ≤ ∫ σ in (0:ℝ)..c, jf σ * Real.exp σ :=
    intervalIntegral.integral_nonneg hc fun σ _ => mul_nonneg (hj0 σ) (Real.exp_pos σ).le
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero]
  nlinarith [Real.exp_pos (-c)]

theorem gradient_reset_integral_exp_neg_le (c : ℝ) :
    ∫ t in (0:ℝ)..c, Real.exp (-t) ≤ 1 := by
  rw [intervalIntegral.integral_comp_neg (fun t => Real.exp t), integral_exp, neg_zero,
    Real.exp_zero]
  linarith [Real.exp_pos (-c)]


namespace GradientResetCore

variable {L α : ℝ} {g h : ℂ → ℂ} {j : ℝ → ℝ}

/-- (6.4): `|P(t)| ≤ |P(0)| + 1.21 ∫₀^t j(σ) e^σ dσ` for the period defect
`P(t) = h(t + 2πi) - h(t)`. -/
theorem period_le (core : GradientResetCore L α g h j) {t : ℝ} (ht : t ∈ Icc (0:ℝ) L) :
    ‖h ((t : ℂ) + 2 * Real.pi * I) - h t‖ ≤
      ‖h (2 * Real.pi * I) - h 0‖ + 1.21 * ∫ σ in (0:ℝ)..t, j σ * Real.exp σ := by
  have hid := gradient_reset_drift_identity core.hprim core.ηcont ht
  have hb : ‖∫ σ in (0:ℝ)..t, (gradientResetLogFormOf g ((σ : ℂ) + 2 * Real.pi * I) 1 -
      gradientResetLogFormOf g (σ : ℂ) 1)‖ ≤ ∫ σ in (0:ℝ)..t, 1.21 * (j σ * Real.exp σ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun σ hσ => ?_)
      ((continuous_const.mul (core.jcont.mul Real.continuous_exp)).intervalIntegrable 0 t)
    have hσ' : σ ∈ Icc (0:ℝ) L := ⟨hσ.1.le, hσ.2.trans ht.2⟩
    rw [gradientResetLogFormOf_apply, gradientResetLogFormOf_apply, one_mul, one_mul,
      gradient_reset_exp_top]
    refine (gradient_reset_form_sub_le (core.gbound _ (gradient_reset_rect_top hσ'))
      (core.gbound _ (gradient_reset_rect_bottom hσ')) _).trans ?_
    rw [Complex.norm_exp, ofReal_re]
    have hj := core.jump σ hσ'
    have he := Real.exp_pos σ
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hb
  have heq : h ((t : ℂ) + 2 * Real.pi * I) - h t = (h (2 * Real.pi * I) - h 0) +
      ∫ σ in (0:ℝ)..t, (gradientResetLogFormOf g ((σ : ℂ) + 2 * Real.pi * I) 1 -
        gradientResetLogFormOf g (σ : ℂ) 1) := by
    rw [← hid]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

theorem primitive_continuous (core : GradientResetCore L α g h j) :
    Continuous fun t => ∫ σ in (0:ℝ)..t, j σ * Real.exp σ :=
  continuous_iff_continuousAt.2 fun t =>
    ((core.jcont.mul Real.continuous_exp).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

/-- **Step 6**: `|I(c) - I(0)| = |∫₀^c [β_{s+2πi}(1) - β_s(1)] ds| ≤ 2.21 α`. -/
theorem drift_bound (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {c : ℝ} (hc : c ∈ Icc (0:ℝ) L) :
    ‖∫ t in (0:ℝ)..c,
      (gradientResetBeta g h (h 0 - gradientResetLin (g 0) 0) ((t : ℂ) + 2 * Real.pi * I) 1 -
        gradientResetBeta g h (h 0 - gradientResetLin (g 0) 0) (t : ℂ) 1)‖ ≤ 2.21 * α := by
  set h₀ := h 0 - gradientResetLin (g 0) 0 with hh₀
  set p0 := ‖h (2 * Real.pi * I) - h 0‖ with hp0
  set K : ℝ → ℝ := fun t => ∫ σ in (0:ℝ)..t, j σ * Real.exp σ with hK
  set c1 : ℝ := 1.2073 / 0.677 + 1.21 / (50 * 0.677) with hc1
  set c2 : ℝ := 1.2073 / (50 * 0.677 ^ 2) with hc2
  have hKc : Continuous K := core.primitive_continuous
  have hb : ∀ t ∈ Icc (0:ℝ) L,
      ‖gradientResetBeta g h h₀ ((t : ℂ) + 2 * Real.pi * I) 1 - gradientResetBeta g h h₀ (t : ℂ) 1‖
        ≤ c1 * j t + c2 * (p0 * Real.exp (-t) + 1.21 * (Real.exp (-t) * K t)) := by
    intro t ht
    have hT := gradient_reset_rect_top ht
    have hB := gradient_reset_rect_bottom ht
    have hreT : ((t : ℂ) + 2 * Real.pi * I).re = t := by simp
    have hA := gradient_reset_center_lower core.hL core.gbound core.hprim core.ηcont boot hT
    have hB' := gradient_reset_center_lower core.hL core.gbound core.hprim core.ηcont boot hB
    rw [hreT] at hA
    rw [ofReal_re] at hB'
    have hηT := gradient_reset_logForm_norm_le (core.gbound _ hT) 1
    have hηB := gradient_reset_logForm_norm_le (core.gbound _ hB) 1
    rw [hreT, norm_one, one_mul] at hηT
    rw [ofReal_re, norm_one, one_mul] at hηB
    have hdη : ‖gradientResetLogFormOf g ((t : ℂ) + 2 * Real.pi * I) 1 -
        gradientResetLogFormOf g (t : ℂ) 1‖ ≤ 1.21 * j t * Real.exp t := by
      rw [gradientResetLogFormOf_apply, gradientResetLogFormOf_apply, one_mul, one_mul,
        gradient_reset_exp_top]
      refine (gradient_reset_form_sub_le (core.gbound _ hT) (core.gbound _ hB) _).trans ?_
      rw [Complex.norm_exp, ofReal_re]
      have := core.jump t ht
      have he := Real.exp_pos t
      nlinarith
    have hpt := gradient_reset_edge_pointwise (Real.exp_pos t) hA hB' (core.jump t ht) (boot _ hB)
      hηT hηB hdη
    rw [gradientResetBeta_apply, gradientResetBeta_apply]
    refine hpt.trans ?_
    have hAB : h ((t : ℂ) + 2 * Real.pi * I) - h₀ - (h (t : ℂ) - h₀) =
        h ((t : ℂ) + 2 * Real.pi * I) - h t := by ring
    rw [hAB]
    have hP := core.period_le ht
    have hdiv : ‖h ((t : ℂ) + 2 * Real.pi * I) - h t‖ / Real.exp t ≤
        p0 * Real.exp (-t) + 1.21 * (Real.exp (-t) * K t) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      have he := Real.exp_pos (-t)
      nlinarith
    have hc2pos : (0:ℝ) ≤ c2 := by positivity
    nlinarith
  have hj1 : IntervalIntegrable j volume 0 c := core.jcont.intervalIntegrable 0 c
  have hf2 : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 c :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 c
  have hf3 : IntervalIntegrable (fun t : ℝ => Real.exp (-t) * K t) volume 0 c :=
    ((Real.continuous_exp.comp continuous_neg).mul hKc).intervalIntegrable 0 c
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hc.1
    (Eventually.of_forall fun t ht => hb t ⟨ht.1.le, ht.2.trans hc.2⟩)
    ((hj1.const_mul c1).add (((hf2.const_mul p0).add (hf3.const_mul 1.21)).const_mul c2))
  rw [intervalIntegral.integral_add (hj1.const_mul c1)
      (((hf2.const_mul p0).add (hf3.const_mul 1.21)).const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf2.const_mul p0) (hf3.const_mul 1.21),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
  have hjc : ∫ t in (0:ℝ)..c, j t ≤ α / 2 :=
    (intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2
      (Eventually.of_forall fun t => core.jnonneg t) (core.jcont.intervalIntegrable 0 L)).trans
      core.jint
  have hibp := gradient_reset_ibp core.jcont core.jnonneg hc.1
  have hexp := gradient_reset_integral_exp_neg_le c
  have hp0b := gradient_reset_period_zero core.hL core.gbound core.hprim core.ηcont core.circle
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hα := core.hα
  have hp0' : p0 ≤ 23.89 * α := by
    refine hp0b.trans ?_
    nlinarith [mul_pos hpi0 hα]
  have hp00 : 0 ≤ p0 := norm_nonneg _
  have hI2 : 0 ≤ ∫ t in (0:ℝ)..c, Real.exp (-t) :=
    intervalIntegral.integral_nonneg hc.1 fun t _ => (Real.exp_pos _).le
  have hI3 : 0 ≤ ∫ t in (0:ℝ)..c, Real.exp (-t) * K t :=
    intervalIntegral.integral_nonneg hc.1 fun t ht => mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg ht.1 fun σ _ =>
        mul_nonneg (core.jnonneg σ) (Real.exp_pos σ).le)
  have hprod : p0 * ∫ t in (0:ℝ)..c, Real.exp (-t) ≤ p0 := by nlinarith
  refine hbound.trans ?_
  rw [hc1, hc2]
  nlinarith

/-- (6.6) and Step 7: `|∫₀^{2π} (g(c+iθ) - w) ∂_θh/(h - h₀) dθ| ≤ 2π · πα · 1.2073/0.677`
whenever `g` stays within `πα` of `w` on the circle `Re ζ = c`. -/
theorem circle_osc_bound (core : GradientResetCore L α g h j)
    (boot : ∀ ζ ∈ gradientResetRect L, ‖g ζ - g 0‖ ≤ 1 / 50) {c : ℝ} (hc : c ∈ Icc (0:ℝ) L)
    {w : ℂ} (hw : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), ‖g ((c : ℂ) + (t : ℂ) * I) - w‖ ≤ Real.pi * α) :
    ‖∫ t in (0:ℝ)..2 * Real.pi, (g ((c : ℂ) + (t : ℂ) * I) - w) *
      ((h ((c : ℂ) + (t : ℂ) * I) - (h 0 - gradientResetLin (g 0) 0))⁻¹ *
        gradientResetLogFormOf g ((c : ℂ) + (t : ℂ) * I) I)‖ ≤
      2 * Real.pi * (Real.pi * α * (1.2073 / 0.677)) := by
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.pi * α * (1.2073 / 0.677)) ?_).trans ?_
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) (2 * Real.pi) := by
      rw [uIoc_of_le h2pi] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hmem := gradient_reset_rect_vertical hc ht'
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    have hlow := gradient_reset_center_lower core.hL core.gbound core.hprim core.ηcont boot hmem
    have hη := gradient_reset_logForm_norm_le (core.gbound _ hmem) I
    rw [hre] at hlow hη
    rw [norm_I, one_mul] at hη
    have hE := Real.exp_pos c
    have hinv : ‖(h ((c : ℂ) + (t : ℂ) * I) - (h 0 - gradientResetLin (g 0) 0))⁻¹‖ ≤
        (0.677 * Real.exp c)⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ (by positivity) hlow
    have hwt := hw t ht'
    have hα := core.hα
    rw [norm_mul, norm_mul]
    calc _ ≤ Real.pi * α * ((0.677 * Real.exp c)⁻¹ * (1.2073 * Real.exp c)) := by
          gcongr
      _ = Real.pi * α * (1.2073 / 0.677) := by field_simp
  · rw [sub_zero, abs_of_nonneg h2pi, mul_comm]

end GradientResetCore

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_edge_pointwise
#print axioms TwoAxisHelicoid.gradient_reset_ibp
#print axioms TwoAxisHelicoid.GradientResetCore.period_le
#print axioms TwoAxisHelicoid.GradientResetCore.drift_bound
#print axioms TwoAxisHelicoid.GradientResetCore.circle_osc_bound
