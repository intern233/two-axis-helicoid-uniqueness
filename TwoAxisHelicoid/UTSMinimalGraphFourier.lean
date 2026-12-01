import TwoAxisHelicoid.UTSMinimalGraphModes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Fourier modes over one turn (UTS, Lemma F and Lemma M)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.3–3.4.

For a `C¹` function `G` on a neighbourhood of the box `[t₁, t₂] × [θa, θa + 2π]` (in log-polar
coordinates `z = t + iθ`) put `c_n(t) = fourierCoeffOn_{[θa, θa+2π]} (θ ↦ G(t + iθ)) n`
(`utsMgCoeff`).

* **Lemma F** (`uts_mg_coeff_ode`): `c_n` is differentiable and
  `c_n' = n c_n + σ̂_n - i e^{-inθa} D/(2π)`, where `σ = ∂_t G + i ∂_θ G` is the source and
  `D(t) = G(t + i(θa+2π)) - G(t + iθa)` the jump across the turn. Holomorphy is not used.
  The ingredients are differentiation under the integral (`uts_mg_coeff_hasDerivAt`) and
  Mathlib's integration by parts for Fourier coefficients (`fourierCoeffOn_of_hasDerivAt`,
  in `uts_mg_coeff_theta`).
* **Lemma M** (`uts_mg_fourier_mean_bound`): with `|G| ≤ m`, a source bound
  `|σ| ≤ M_A e^{-a(t-t₁)} + M_B e^{-b(t₂-t)}`, a jump bound `|D| ≤ 2π d₀ e^{-a(t-t₁)}` and the
  zero mode vanishing at a minimum point of `Φ`, Parseval gives on `[t₁+1, t₂-1]`
  `(1/2π) ∫ |G(t + iθ)|² dθ ≤ (2m + 3(d₀ + M_A + M_B)/κ)² Φ(t)²`, `κ = min a b`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Complex intervalIntegral
open scoped Topology

theorem uts_mg_turn_lt (θa : ℝ) : θa < θa + 2 * Real.pi := by linarith [Real.pi_pos]

/-- The `n`-th Fourier coefficient of `θ ↦ G(t + iθ)` over the turn `[θa, θa + 2π]`. -/
def utsMgCoeff (G : ℂ → ℂ) (θa t : ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn (uts_mg_turn_lt θa) (fun θ : ℝ => G (t + θ * I)) n

theorem uts_mg_fourier_norm (n : ℤ) {T : ℝ} (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem uts_mg_fourier_continuous (n : ℤ) (T : ℝ) :
    Continuous (fun θ : ℝ => fourier n (θ : AddCircle T)) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' T)

theorem uts_mg_vertical_hasDerivAt {G : ℂ → ℂ} {t θ : ℝ}
    (hG : DifferentiableAt ℝ G (t + θ * I)) :
    HasDerivAt (fun θ : ℝ => G (t + θ * I)) (fderiv ℝ G (t + θ * I) I) θ := by
  have hγ : HasDerivAt (fun θ : ℝ => (t : ℂ) + (θ : ℂ) * I) I θ := by
    have h := (((hasDerivAt_id θ).ofReal_comp).mul_const I).const_add (t : ℂ)
    simpa using h
  exact hG.hasFDerivAt.comp_hasDerivAt θ hγ

theorem uts_mg_horizontal_hasDerivAt {G : ℂ → ℂ} {t θ : ℝ}
    (hG : DifferentiableAt ℝ G (t + θ * I)) :
    HasDerivAt (fun t : ℝ => G (t + θ * I)) (fderiv ℝ G (t + θ * I) 1) t := by
  have hγ : HasDerivAt (fun t : ℝ => (t : ℂ) + (θ : ℂ) * I) 1 t := by
    have h := ((hasDerivAt_id t).ofReal_comp).add_const ((θ : ℂ) * I)
    simpa using h
  exact hG.hasFDerivAt.comp_hasDerivAt t hγ

/-- The map `(t, θ) ↦ t + iθ`. -/
theorem uts_mg_rect_continuous : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) := by
  fun_prop

/-- Continuity of the vertical slice of a `C¹` function. -/
theorem uts_mg_slice_continuousOn {G : ℂ → ℂ} {t θa : ℝ}
    (smooth : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G (t + θ * I)) :
    ContinuousOn (fun θ : ℝ => G (t + θ * I)) (Icc θa (θa + 2 * Real.pi)) := fun θ hθ =>
  (uts_mg_vertical_hasDerivAt ((smooth θ hθ).differentiableAt one_ne_zero)).continuousAt.continuousWithinAt

/-- Continuity of a directional derivative along the vertical slice. -/
theorem uts_mg_slice_fderiv_continuousOn {G : ℂ → ℂ} {t θa : ℝ} (e : ℂ)
    (smooth : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G (t + θ * I)) :
    ContinuousOn (fun θ : ℝ => fderiv ℝ G (t + θ * I) e) (Icc θa (θa + 2 * Real.pi)) := by
  intro θ hθ
  have h1 : ContinuousAt (fun z => fderiv ℝ G z e) (t + θ * I) :=
    ((smooth θ hθ).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply continuousAt_const
  have h2 : ContinuousAt (fun θ : ℝ => (t : ℂ) + (θ : ℂ) * I) θ := by fun_prop
  exact (h1.comp (f := fun θ : ℝ => (t : ℂ) + (θ : ℂ) * I) h2).continuousWithinAt

/-- Fourier coefficients are bounded by the sup norm. -/
theorem uts_mg_coeff_norm_le {f : ℝ → ℂ} {θa M : ℝ}
    (h : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ‖f θ‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn (uts_mg_turn_lt θa) f n‖ ≤ M := by
  have hpi := Real.pi_pos
  have hT : 0 < θa + 2 * Real.pi - θa := by linarith
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have hb := norm_integral_le_of_norm_le_const (a := θa) (b := θa + 2 * Real.pi) (C := M)
    (f := fun x : ℝ => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • f x)
    (fun x hx => by
      rw [norm_smul, uts_mg_fourier_norm, one_mul]
      rw [uIoc_of_le (uts_mg_turn_lt θa).le] at hx
      exact h x (Ioc_subset_Icc_self hx))
  rw [abs_of_pos hT] at hb
  rw [norm_div, norm_one, Real.norm_eq_abs, abs_of_pos hT]
  calc 1 / (θa + 2 * Real.pi - θa) *
        ‖∫ x in θa..θa + 2 * Real.pi, fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • f x‖
      ≤ 1 / (θa + 2 * Real.pi - θa) * (M * (θa + 2 * Real.pi - θa)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M := by field_simp

/-- Linearity of the Fourier coefficient: `(f - c g)^ = f^ - c g^`. -/
theorem uts_mg_coeff_sub {f g : ℝ → ℂ} {θa : ℝ}
    (hf : ContinuousOn f (Icc θa (θa + 2 * Real.pi)))
    (hg : ContinuousOn g (Icc θa (θa + 2 * Real.pi))) (c : ℂ) (n : ℤ) :
    fourierCoeffOn (uts_mg_turn_lt θa) (fun θ => f θ - c * g θ) n =
      fourierCoeffOn (uts_mg_turn_lt θa) f n - c * fourierCoeffOn (uts_mg_turn_lt θa) g n := by
  have hab := (uts_mg_turn_lt θa).le
  have hw : ContinuousOn (fun x : ℝ => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)))
      (Icc θa (θa + 2 * Real.pi)) := (uts_mg_fourier_continuous _ _).continuousOn
  have i1 : IntervalIntegrable
      (fun x : ℝ => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • f x) volume
      θa (θa + 2 * Real.pi) := (hw.smul hf).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable
      (fun x : ℝ => c * (fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • g x)) volume
      θa (θa + 2 * Real.pi) := (continuousOn_const.mul (hw.smul hg)).intervalIntegrable_of_Icc hab
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  have e : (fun x : ℝ => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • (f x - c * g x)) =
      fun x : ℝ => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • f x -
        c * (fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) • g x) := by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [e, integral_sub i1 i2, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- **Differentiation of the coefficients in `t`.** -/
theorem uts_mg_coeff_hasDerivAt {G : ℂ → ℂ} {θa t₀ : ℝ} (n : ℤ)
    (smooth : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ContDiffAt ℝ 1 G (t + θ * I)) :
    HasDerivAt (fun t => utsMgCoeff G θa t n)
      (utsMgCoeff (fun z => fderiv ℝ G z 1) θa t₀ n) t₀ := by
  have hpi := Real.pi_pos
  have hab : θa ≤ θa + 2 * Real.pi := (uts_mg_turn_lt θa).le
  have ι : Set.uIoc θa (θa + 2 * Real.pi) = Ioc θa (θa + 2 * Real.pi) := uIoc_of_le hab
  -- a uniform bound for `∂_t G` near the segment
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
    (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) ×ˢ Icc θa (θa + 2 * Real.pi)) with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image uts_mg_rect_continuous
  have contK : ContinuousOn (fun z => fderiv ℝ G z 1) K := by
    rintro _ ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩
    have h := smooth t ⟨by linarith [ht.1], by linarith [ht.2]⟩ θ hθ
    exact ((h.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := Kc.exists_bound_of_continuousOn contK
  have inK (t θ : ℝ) (ht : t ∈ ball t₀ (1 / 2)) (hθ : θ ∈ Icc θa (θa + 2 * Real.pi)) :
      (t : ℂ) + θ * I ∈ K := by
    refine ⟨(t, θ), ⟨?_, hθ⟩, rfl⟩
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have smoothNear (t θ : ℝ) (ht : t ∈ ball t₀ (1 / 2)) (hθ : θ ∈ Icc θa (θa + 2 * Real.pi)) :
      ContDiffAt ℝ 1 G (t + θ * I) := by
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    exact smooth t ⟨by linarith, by linarith⟩ θ hθ
  set w : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (θa + 2 * Real.pi - θa)) with hw
  have wc : Continuous w := uts_mg_fourier_continuous _ _
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := θa) (b := θa + 2 * Real.pi)
    (F := fun (t : ℝ) (θ : ℝ) => w θ • G ((t : ℂ) + θ * I))
    (F' := fun (t : ℝ) (θ : ℝ) => w θ • fderiv ℝ G ((t : ℂ) + θ * I) 1)
    (x₀ := t₀) (s := ball t₀ (1 / 2)) (bound := fun _ => C)
    (ball_mem_nhds t₀ (by norm_num))
    (by
      filter_upwards [ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [ι]
      exact ((wc.continuousOn.smul (uts_mg_slice_continuousOn (fun θ hθ => smoothNear t θ ht hθ))).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((wc.continuousOn.smul (uts_mg_slice_continuousOn (fun θ hθ =>
      smoothNear t₀ θ (mem_ball_self (by norm_num)) hθ))).intervalIntegrable_of_Icc hab)
    (by
      rw [ι]
      exact ((wc.continuousOn.smul (uts_mg_slice_fderiv_continuousOn 1 (fun θ hθ =>
        smoothNear t₀ θ (mem_ball_self (by norm_num)) hθ))).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall (fun θ hθ t ht => by
      rw [ι] at hθ
      rw [norm_smul, hw, uts_mg_fourier_norm, one_mul]
      exact hC _ (inK t θ ht (Ioc_subset_Icc_self hθ))))
    intervalIntegrable_const
    (Eventually.of_forall (fun θ hθ t ht => by
      rw [ι] at hθ
      exact (uts_mg_horizontal_hasDerivAt ((smoothNear t θ ht
        (Ioc_subset_Icc_self hθ)).differentiableAt one_ne_zero)).const_smul (w θ)))
  have h := key.2.const_smul (1 / (θa + 2 * Real.pi - θa))
  simp only [utsMgCoeff, fourierCoeffOn_eq_integral]
  exact h

/-- **The coefficients of `∂_θ G`** by integration by parts: for every `n`,
`(∂_θG)^_n = e^{-inθa} D / (2π) + i n c_n`. -/
theorem uts_mg_coeff_theta {G : ℂ → ℂ} {θa t : ℝ} (n : ℤ)
    (smooth : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G (t + θ * I)) :
    utsMgCoeff (fun z => fderiv ℝ G z I) θa t n =
      fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) *
          (G (t + (θa + 2 * Real.pi) * I) - G (t + θa * I)) / (2 * Real.pi) +
        I * n * utsMgCoeff G θa t n := by
  have hpi := Real.pi_pos
  have hab : θa ≤ θa + 2 * Real.pi := (uts_mg_turn_lt θa).le
  have hpi' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have deriv : ∀ x ∈ uIcc θa (θa + 2 * Real.pi),
      HasDerivAt (fun θ : ℝ => G (t + θ * I)) (fderiv ℝ G (t + x * I) I) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact uts_mg_vertical_hasDerivAt ((smooth x hx).differentiableAt one_ne_zero)
  have int' : IntervalIntegrable (fun x : ℝ => fderiv ℝ G (t + x * I) I) volume
      θa (θa + 2 * Real.pi) := (uts_mg_slice_fderiv_continuousOn I smooth).intervalIntegrable_of_Icc hab
  by_cases hn : n = 0
  · subst hn
    simp only [utsMgCoeff, fourierCoeffOn_eq_integral, neg_zero, fourier_zero, one_smul,
      Int.cast_zero, mul_zero, zero_mul, add_zero, one_mul]
    rw [integral_eq_sub_of_hasDerivAt deriv int', show θa + 2 * Real.pi - θa = 2 * Real.pi by ring,
      Complex.real_smul]
    push_cast
    ring
  · have h := fourierCoeffOn_of_hasDerivAt (uts_mg_turn_lt θa) hn deriv int'
    have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp only [utsMgCoeff]
    push_cast at h
    set c' := fourierCoeffOn (uts_mg_turn_lt θa) (fun x : ℝ => fderiv ℝ G (t + x * I) I) n
      with hc'
    set c := fourierCoeffOn (uts_mg_turn_lt θa) (fun θ : ℝ => G (t + θ * I)) n with hc
    set wv := fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) with hwv
    set Δ := G (t + (θa + 2 * Real.pi) * I) - G (t + θa * I) with hΔ
    rw [h]
    field_simp
    ring

/-- **Lemma F (the mode ODE).** -/
theorem uts_mg_coeff_ode {G : ℂ → ℂ} {θa t₀ : ℝ} (n : ℤ)
    (smooth : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ContDiffAt ℝ 1 G (t + θ * I)) :
    HasDerivAt (fun t => utsMgCoeff G θa t n)
      ((n : ℝ) • utsMgCoeff G θa t₀ n +
        (utsMgCoeff (fun z => fderiv ℝ G z 1 + I * fderiv ℝ G z I) θa t₀ n -
          I * fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) *
            (G (t₀ + (θa + 2 * Real.pi) * I) - G (t₀ + θa * I)) / (2 * Real.pi))) t₀ := by
  have h := uts_mg_coeff_hasDerivAt n smooth
  have sm0 : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G (t₀ + θ * I) :=
    fun θ hθ => smooth t₀ ⟨by linarith, by linarith⟩ θ hθ
  have theta := uts_mg_coeff_theta n sm0
  have split : utsMgCoeff (fun z => fderiv ℝ G z 1) θa t₀ n =
      utsMgCoeff (fun z => fderiv ℝ G z 1 + I * fderiv ℝ G z I) θa t₀ n -
        I * utsMgCoeff (fun z => fderiv ℝ G z I) θa t₀ n := by
    simp only [utsMgCoeff]
    have e := uts_mg_coeff_sub (f := fun θ : ℝ => fderiv ℝ G (t₀ + θ * I) 1 +
        I * fderiv ℝ G (t₀ + θ * I) I) (g := fun θ : ℝ => fderiv ℝ G (t₀ + θ * I) I) (θa := θa)
      ((uts_mg_slice_fderiv_continuousOn 1 sm0).add
        (continuousOn_const.mul (uts_mg_slice_fderiv_continuousOn I sm0)))
      (uts_mg_slice_fderiv_continuousOn I sm0) I n
    simp only [add_sub_cancel_right] at e
    exact e
  rw [split, theta] at h
  convert h using 1
  rw [Complex.real_smul, Complex.ofReal_intCast]
  linear_combination ((n : ℂ) * utsMgCoeff G θa t₀ n) * I_sq

/-- **Parseval** for the vertical slice. -/
theorem uts_mg_parseval {f : ℝ → ℂ} {θa : ℝ}
    (hf : ContinuousOn f (Icc θa (θa + 2 * Real.pi))) :
    HasSum (fun n => ‖fourierCoeffOn (uts_mg_turn_lt θa) f n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ θ in θa..(θa + 2 * Real.pi), ‖f θ‖ ^ 2) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict (Ioc θa (θa + 2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have L2 : MemLp f 2 (volume.restrict (Ioc θa (θa + 2 * Real.pi))) :=
    MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hC x (Ioc_subset_Icc_self hx)))
  have h := hasSum_sq_fourierCoeffOn (uts_mg_turn_lt θa) L2
  rw [show θa + 2 * Real.pi - θa = 2 * Real.pi by ring, smul_eq_mul] at h
  exact h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_coeff_norm_le
#print axioms TwoAxisHelicoid.uts_mg_coeff_sub
#print axioms TwoAxisHelicoid.uts_mg_coeff_hasDerivAt
#print axioms TwoAxisHelicoid.uts_mg_coeff_theta
#print axioms TwoAxisHelicoid.uts_mg_coeff_ode
#print axioms TwoAxisHelicoid.uts_mg_parseval
