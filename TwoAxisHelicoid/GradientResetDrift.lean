import TwoAxisHelicoid.GradientResetCenter

/-!
# Gradient reset, part 6: Steps 4–5 (the closed form `β`, circle integrals, drift identity)

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.3 Steps 4 and 5
(task key `grlean`).

For a Gauss field `g` with `dh = η` and a centre `h₀` with `h ≠ h₀` on `Q_L`, put
`β = (g - g*) dh/(h - h₀)` (`gradientResetBeta`, `g* = g 0`).
* `gradient_reset_beta_regular`: `β` is differentiable with symmetric derivative, i.e.
  `dβ = dg ∧ dh/(h - h₀) - (g - g*) dh ∧ dh/(h - h₀)² + (g - g*)/(h - h₀) d(dh) = 0`; the first
  term vanishes by Lemma B (the hypothesis `wedge`), the third by `dη = 0`.
* `gradient_reset_beta_primitive`: hence (Mathlib's Poincaré lemma on the convex `Q_L`)
  `β = dΨ` on `Q_L`.
* `gradient_reset_circle_integral`: `I(c) = Ψ(c + 2πi) - Ψ(c) = ∫₀^{2π} β_{c+iθ}(i) dθ`.
* `gradient_reset_drift_identity`: the study's (5.1),
  `I(c) - I(0) = ∫₀^c [β_{s+2πi}(1) - β_s(1)] ds`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The closed form `β = (g - g*) dh/(h - h₀)`, as a field of real-linear maps. -/
def gradientResetBeta (g h : ℂ → ℂ) (h₀ : ℂ) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  ((g ζ - g 0) * (h ζ - h₀)⁻¹) • gradientResetLogFormOf g ζ

theorem gradientResetBeta_apply (g h : ℂ → ℂ) (h₀ ζ e : ℂ) :
    gradientResetBeta g h h₀ ζ e =
      (g ζ - g 0) * (h ζ - h₀)⁻¹ * gradientResetLogFormOf g ζ e := by
  rw [gradientResetBeta, _root_.smul_apply, smul_eq_mul]

/-- **Step 4**: `β` is differentiable with symmetric derivative. -/
theorem gradient_reset_beta_regular {g h : ℂ → ℂ} {h₀ ζ : ℂ} {S : Set ℂ}
    {Dg : ℂ →L[ℝ] ℂ} {D2 : ℂ →L[ℝ] ℂ →L[ℝ] ℂ}
    (hg : HasFDerivWithinAt g Dg S ζ)
    (wedge : ∀ e e', Dg e * gradientResetLogFormOf g ζ e' = Dg e' * gradientResetLogFormOf g ζ e)
    (hh : HasFDerivWithinAt h (gradientResetLogFormOf g ζ) S ζ)
    (hη : HasFDerivWithinAt (gradientResetLogFormOf g) D2 S ζ)
    (hsymm : ∀ e e', D2 e e' = D2 e' e) (hne : h ζ - h₀ ≠ 0) :
    ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ, HasFDerivWithinAt (gradientResetBeta g h h₀) D S ζ ∧
      ∀ e e', D e e' = D e' e := by
  have hgc := hg.sub_const (g 0)
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hne).comp_hasFDerivWithinAt ζ (hh.sub_const h₀)
  have hf := hgc.fun_mul hinv
  have hβ := hf.fun_smul hη
  refine ⟨_, hβ, fun e e' => ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Function.comp_apply, smul_eq_mul]
  linear_combination ((g ζ - g 0) * (h ζ - h₀)⁻¹) * hsymm e e' + (h ζ - h₀)⁻¹ * wedge e e'

/-- **Step 4**, global form: `β` has a primitive `Ψ` on `Q_L`, and `β` is continuous there. -/
theorem gradient_reset_beta_primitive {L : ℝ} {g h : ℂ → ℂ} {h₀ : ℂ}
    (gderiv : ∀ ζ ∈ gradientResetRect L, ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivWithinAt g D (gradientResetRect L) ζ ∧
        ∀ e e', D e * gradientResetLogFormOf g ζ e' = D e' * gradientResetLogFormOf g ζ e)
    (hprim : ∀ ζ ∈ gradientResetRect L,
      HasFDerivWithinAt h (gradientResetLogFormOf g ζ) (gradientResetRect L) ζ)
    (formderiv : ∀ ζ ∈ gradientResetRect L, ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      HasFDerivWithinAt (gradientResetLogFormOf g) D (gradientResetRect L) ζ ∧
        ∀ e e', D e e' = D e' e)
    (hne : ∀ ζ ∈ gradientResetRect L, h ζ - h₀ ≠ 0) :
    (∃ Ψ : ℂ → ℂ, ∀ ζ ∈ gradientResetRect L,
      HasFDerivWithinAt Ψ (gradientResetBeta g h h₀ ζ) (gradientResetRect L) ζ) ∧
    ContinuousOn (gradientResetBeta g h h₀) (gradientResetRect L) := by
  have loc : ∀ ζ ∈ gradientResetRect L, ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      HasFDerivWithinAt (gradientResetBeta g h h₀) D (gradientResetRect L) ζ ∧
        ∀ e e', D e e' = D e' e := by
    intro ζ hζ
    obtain ⟨Dg, hDg, hw⟩ := gderiv ζ hζ
    obtain ⟨D2, hD2, hs⟩ := formderiv ζ hζ
    exact gradient_reset_beta_regular hDg hw (hprim ζ hζ) hD2 hs (hne ζ hζ)
  choose! D hD using loc
  exact ⟨(gradientResetRect_convex L).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (dω := D) (fun ζ hζ => (hD ζ hζ).1) (fun ζ hζ v _ w _ => (hD ζ hζ).2 v w),
    fun ζ hζ => (hD ζ hζ).1.continuousWithinAt⟩

/-- **The circle integral**: `Ψ(c + 2πi) - Ψ(c) = ∫₀^{2π} β_{c+iθ}(i) dθ`. -/
theorem gradient_reset_circle_integral {L c : ℝ} {Ψ : ℂ → ℂ} {β : ℂ → ℂ →L[ℝ] ℂ}
    (hΨ : ∀ ζ ∈ gradientResetRect L, HasFDerivWithinAt Ψ (β ζ) (gradientResetRect L) ζ)
    (hβc : ContinuousOn β (gradientResetRect L)) (hc : c ∈ Icc 0 L) :
    ∫ t in (0:ℝ)..2 * Real.pi, β ((c : ℂ) + (t : ℂ) * I) I =
      Ψ ((c : ℂ) + 2 * Real.pi * I) - Ψ c := by
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hseg : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi), (c : ℂ) + (t : ℂ) * I ∈ gradientResetRect L :=
    fun t ht => gradient_reset_rect_vertical hc ht
  have h := gradient_reset_segment_ftc hΨ h2pi hseg
    (gradient_reset_segment_continuousOn_clm hβc hseg I)
  rw [h]
  push_cast
  ring_nf

/-- **Step 5, the drift identity (5.1)**:
`I(c) - I(0) = ∫₀^c [β_{s+2πi}(1) - β_s(1)] ds`. -/
theorem gradient_reset_drift_identity {L c : ℝ} {Ψ : ℂ → ℂ} {β : ℂ → ℂ →L[ℝ] ℂ}
    (hΨ : ∀ ζ ∈ gradientResetRect L, HasFDerivWithinAt Ψ (β ζ) (gradientResetRect L) ζ)
    (hβc : ContinuousOn β (gradientResetRect L)) (hc : c ∈ Icc 0 L) :
    (Ψ ((c : ℂ) + 2 * Real.pi * I) - Ψ c) - (Ψ (2 * Real.pi * I) - Ψ 0) =
      ∫ t in (0:ℝ)..c, (β ((t : ℂ) + 2 * Real.pi * I) 1 - β (t : ℂ) 1) := by
  have hseg1 : ∀ t ∈ Icc (0:ℝ) c, (0:ℂ) + (t : ℂ) * 1 ∈ gradientResetRect L := by
    intro t ht
    rw [zero_add, mul_one]
    exact gradient_reset_rect_bottom ⟨ht.1, ht.2.trans hc.2⟩
  have hseg2 : ∀ t ∈ Icc (0:ℝ) c,
      (2 * Real.pi * I : ℂ) + (t : ℂ) * 1 ∈ gradientResetRect L := by
    intro t ht
    rw [mul_one, add_comm]
    exact gradient_reset_rect_top ⟨ht.1, ht.2.trans hc.2⟩
  have hb := gradient_reset_segment_ftc hΨ hc.1 hseg1
    (gradient_reset_segment_continuousOn_clm hβc hseg1 1)
  have ht := gradient_reset_segment_ftc hΨ hc.1 hseg2
    (gradient_reset_segment_continuousOn_clm hβc hseg2 1)
  simp only [zero_add, mul_one] at hb ht
  have hcb : IntervalIntegrable (fun t : ℝ => β (t : ℂ) 1) volume 0 c := by
    have h1 := gradient_reset_segment_continuousOn_clm hβc hseg1 1
    simp only [zero_add, mul_one] at h1
    exact h1.intervalIntegrable_of_Icc hc.1
  have hct : IntervalIntegrable (fun t : ℝ => β (2 * Real.pi * I + (t : ℂ)) 1) volume 0 c := by
    have h2 := gradient_reset_segment_continuousOn_clm hβc hseg2 1
    simp only [mul_one] at h2
    exact h2.intervalIntegrable_of_Icc hc.1
  rw [intervalIntegral.integral_sub (by simpa only [add_comm] using hct) hcb]
  simp only [add_comm _ (2 * Real.pi * I : ℂ)] at hb ht ⊢
  rw [ht, hb]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_beta_regular
#print axioms TwoAxisHelicoid.gradient_reset_beta_primitive
#print axioms TwoAxisHelicoid.gradient_reset_circle_integral
#print axioms TwoAxisHelicoid.gradient_reset_drift_identity
