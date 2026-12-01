import TwoAxisHelicoid.SublinearSeparationLogEnergy
import TwoAxisHelicoid.PolarAnnulusIntegral
import TwoAxisHelicoid.AngularDiskEnergy
import Mathlib.MeasureTheory.Integral.Average

/-!
# Courant–Lebesgue circles with small oscillation

For a `C¹` function `f` on the plane and an annulus `r₁ < |z - c| < r₂`, polar
integration (`complex_annulus_integral_polar`) and averaging over the radius
give a circle `|z - c| = t`, `r₁ < t < r₂`, on which the oscillation of `f` is
controlled by the Dirichlet energy of the annulus:

`(f p - f q)² ≤ 2π r₂ / (r₂ - r₁) · ∫_{r₁ < |z - c| < r₂} |∇f|²`
for all `p, q` with `|p - c| = |q - c| = t` (`sublinear_sep_sphere_slice`).

This is the two-dimensional replacement, in the proof of CM I Proposition
II.2.12, for the mean-value step after (II.2.18)–(II.2.19): combined with the
maximum principle for the separation it bounds the oscillation of `log w` on
whole disks by the logarithmic energy.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology Interval

/-- Cauchy–Schwarz for a real-linear form on `ℂ`. -/
theorem sublinear_sep_linear_sq_le (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v ^ 2 ≤ ‖v‖ ^ 2 * (L 1 ^ 2 + L Complex.I ^ 2) := by
  rw [real_linear_complex_expansion L v, smul_eq_mul, smul_eq_mul]
  have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hv]
  nlinarith [sq_nonneg (v.re * L Complex.I - v.im * L 1)]

/-- Translating an annulus integral to the origin. -/
theorem sublinear_sep_annulus_translate (F : ℂ → ℝ) (c : ℂ) (r₁ r₂ : ℝ) :
    ∫ y in {y : ℂ | r₁ < ‖y‖ ∧ ‖y‖ < r₂}, F (c + y) =
      ∫ z in {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}, F z := by
  have m0 : MeasurableSet {y : ℂ | r₁ < ‖y‖ ∧ ‖y‖ < r₂} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hc : Continuous (fun z : ℂ => ‖z - c‖) := continuous_norm.comp (continuous_id.sub continuous_const)
  have mc : MeasurableSet {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂} :=
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
  rw [← integral_indicator m0, ← integral_indicator mc]
  have e : (fun y => {y : ℂ | r₁ < ‖y‖ ∧ ‖y‖ < r₂}.indicator (fun y => F (c + y)) y) =
      fun y => {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}.indicator F (c + y) := by
    funext y
    simp only [Set.indicator, Set.mem_ofPred_eq, add_sub_cancel_left]
  rw [e]
  exact integral_add_left_eq_self (fun z => {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}.indicator F z) c

/-- Displacement along an interval bounded by the energy on a larger one. -/
theorem sublinear_sep_interval_displacement {g g' : ℝ → ℝ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (cont : Continuous g') {a b A B : ℝ} (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B) :
    (g b - g a) ^ 2 ≤ (B - A) * ∫ θ in A..B, g' θ ^ 2 := by
  have hI : IntervalIntegrable (fun θ => g' θ ^ 2) volume A B :=
    (cont.pow 2).intervalIntegrable A B
  have mono : ∫ θ in a..b, g' θ ^ 2 ≤ ∫ θ in A..B, g' θ ^ 2 :=
    intervalIntegral.integral_mono_interval hAa hab hbB
      (Eventually.of_forall fun θ => sq_nonneg (g' θ)) hI
  have nonneg : 0 ≤ ∫ θ in a..b, g' θ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun θ _ => sq_nonneg (g' θ)
  rcases hab.eq_or_lt with h | h
  · rw [h, sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (by linarith) (nonneg.trans mono)
  · have ftc : ∫ θ in a..b, g' θ = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg θ) (cont.intervalIntegrable a b)
    have cs := interval_integral_square_le h cont.continuousOn
    rw [ftc] at cs
    calc (g b - g a) ^ 2 ≤ (b - a) * ∫ θ in a..b, g' θ ^ 2 := cs
      _ ≤ (B - A) * ∫ θ in A..B, g' θ ^ 2 :=
        mul_le_mul (by linarith) mono nonneg (by linarith)

/-- **A Courant–Lebesgue circle.** For a `C¹` function there is a radius
`r₁ < t < r₂` such that the oscillation of `f` on the circle `|z - c| = t` is
bounded by the Dirichlet energy of the annulus. -/
theorem sublinear_sep_circle_slice {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (c : ℂ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ t ∈ Ioo r₁ r₂, ∀ θ₁ ∈ Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Icc (-Real.pi) Real.pi,
      (f (c + circleMap 0 t θ₁) - f (c + circleMap 0 t θ₂)) ^ 2 ≤
        2 * Real.pi * r₂ / (r₂ - r₁) *
          ∫ y in {y : ℂ | r₁ < ‖y‖ ∧ ‖y‖ < r₂}, sublinearSepGradSq f (c + y) := by
  set J : ℂ → ℝ := fun y => sublinearSepGradSq f (c + y) with hJ
  have dcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have Jcont : Continuous J := by
    have hshift : Continuous (fun y : ℂ => c + y) := continuous_const.add continuous_id
    have h1 : Continuous (fun y => fderiv ℝ f (c + y) 1) :=
      (dcont.comp hshift).clm_apply continuous_const
    have hI : Continuous (fun y => fderiv ℝ f (c + y) Complex.I) :=
      (dcont.comp hshift).clm_apply continuous_const
    exact (h1.pow 2).add (hI.pow 2)
  have polar := complex_annulus_integral_polar h₁ h₂ Jcont.continuousOn
  set E : ℝ := ∫ y in {y : ℂ | r₁ < ‖y‖ ∧ ‖y‖ < r₂}, J y with hE
  set H : ℝ → ℝ := fun s => ∫ θ in (-Real.pi)..Real.pi, s * J (circleMap 0 s θ) with hH
  have circ : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  have Hcont : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s θ => s * J (circleMap 0 s θ))
      (continuous_fst.mul (Jcont.comp circ)) (-Real.pi) Real.pi
  have hvol : volume (Ioo r₁ r₂) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hvol' : volume (Ioo r₁ r₂) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  obtain ⟨t, ht, hHt⟩ := exists_le_setAverage hvol hvol'
    ((Hcont.integrableOn_Icc (a := r₁) (b := r₂)).mono_set Ioo_subset_Icc_self)
  have avg : ⨍ s in Ioo r₁ r₂, H s = E / (r₂ - r₁) := by
    rw [setAverage_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₂.le,
      ← polar, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    field_simp
  rw [avg] at hHt
  have ht0 : 0 < t := h₁.trans ht.1
  refine ⟨t, ht, ?_⟩
  intro θ₁ hθ₁ θ₂ hθ₂
  set g : ℝ → ℝ := fun θ => f (c + circleMap 0 t θ) with hg
  set g' : ℝ → ℝ := fun θ => fderiv ℝ f (c + circleMap 0 t θ) (circleMap 0 t θ * Complex.I)
    with hg'
  have deriv : ∀ θ, HasDerivAt g (g' θ) θ := by
    intro θ
    have hcm : HasDerivAt (fun θ => c + circleMap 0 t θ) (circleMap 0 t θ * Complex.I) θ :=
      (hasDerivAt_circleMap 0 t θ).const_add c
    exact (hf.differentiable one_ne_zero (c + circleMap 0 t θ)).hasFDerivAt.comp_hasDerivAt θ hcm
  have g'cont : Continuous g' := by
    have hc1 : Continuous (fun θ : ℝ => c + circleMap 0 t θ) :=
      continuous_const.add (continuous_circleMap 0 t)
    exact (dcont.comp hc1).clm_apply ((continuous_circleMap 0 t).mul continuous_const)
  have pointwise : ∀ θ, g' θ ^ 2 ≤ t ^ 2 * J (circleMap 0 t θ) := by
    intro θ
    have h := sublinear_sep_linear_sq_le (fderiv ℝ f (c + circleMap 0 t θ))
      (circleMap 0 t θ * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos ht0] at h
    exact h
  have Jnn : ∀ y, 0 ≤ J y := fun y => sublinear_sep_gradSq_nonneg f (c + y)
  have pi0 := Real.pi_pos
  have energy : ∫ θ in (-Real.pi)..Real.pi, g' θ ^ 2 ≤ t * H t := by
    have e : t * H t = ∫ θ in (-Real.pi)..Real.pi, t ^ 2 * J (circleMap 0 t θ) := by
      rw [hH]
      simp only
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext θ
      ring
    rw [e]
    exact intervalIntegral.integral_mono_on (by linarith) ((g'cont.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (Jcont.comp (continuous_circleMap 0 t))).intervalIntegrable _ _)
      (fun θ _ => pointwise θ)
  have Hnn : 0 ≤ H t :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => mul_nonneg ht0.le (Jnn _)
  have disp : (g θ₁ - g θ₂) ^ 2 ≤ (Real.pi - -Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g' θ ^ 2 := by
    rcases le_total θ₂ θ₁ with h | h
    · exact sublinear_sep_interval_displacement deriv g'cont hθ₂.1 h hθ₁.2
    · rw [show (g θ₁ - g θ₂) ^ 2 = (g θ₂ - g θ₁) ^ 2 by ring]
      exact sublinear_sep_interval_displacement deriv g'cont hθ₁.1 h hθ₂.2
  have hr : 0 < r₂ - r₁ := by linarith
  calc (f (c + circleMap 0 t θ₁) - f (c + circleMap 0 t θ₂)) ^ 2 = (g θ₁ - g θ₂) ^ 2 := rfl
    _ ≤ (Real.pi - -Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g' θ ^ 2 := disp
    _ ≤ (2 * Real.pi) * (t * H t) := by
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
        exact mul_le_mul_of_nonneg_left energy (by positivity)
    _ ≤ (2 * Real.pi) * (r₂ * (E / (r₂ - r₁))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul ht.2.le hHt Hnn (by linarith)
    _ = 2 * Real.pi * r₂ / (r₂ - r₁) * E := by
        field_simp

/-- Every point of the circle `|z - c| = t` is `c + t e^{iθ}` with `θ ∈ [-π, π]`. -/
theorem sublinear_sep_sphere_angle {c z : ℂ} {t : ℝ} (hz : z ∈ sphere c t) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, c + circleMap 0 t θ = z := by
  have norm : ‖z - c‖ = t := by rw [← dist_eq_norm]; exact hz
  refine ⟨(z - c).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  rw [circleMap_zero, ← norm, Complex.norm_mul_exp_arg_mul_I]
  ring

/-- **A Courant–Lebesgue circle, sphere form.** -/
theorem sublinear_sep_sphere_slice {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (c : ℂ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ t ∈ Ioo r₁ r₂, ∀ p ∈ sphere c t, ∀ q ∈ sphere c t,
      (f p - f q) ^ 2 ≤ 2 * Real.pi * r₂ / (r₂ - r₁) *
        ∫ z in {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}, sublinearSepGradSq f z := by
  obtain ⟨t, ht, key⟩ := sublinear_sep_circle_slice hf c h₁ h₂
  refine ⟨t, ht, fun p hp q hq => ?_⟩
  obtain ⟨θ₁, hθ₁, rfl⟩ := sublinear_sep_sphere_angle hp
  obtain ⟨θ₂, hθ₂, rfl⟩ := sublinear_sep_sphere_angle hq
  rw [← sublinear_sep_annulus_translate]
  exact key θ₁ hθ₁ θ₂ hθ₂

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_annulus_translate
#print axioms TwoAxisHelicoid.sublinear_sep_circle_slice
#print axioms TwoAxisHelicoid.sublinear_sep_sphere_slice
