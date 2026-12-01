import TwoAxisHelicoid.GaussPolarImmersion

/-!
# CM II (1.14): oscillation of the normal on a polar annulus

For a `GaussPolarImmersion` with curvature scale `κ ≤ K` on the parameter annulus
`2s ≤ |z| ≤ 8s`, the unit normal `N` varies by at most `K (12 s + L(2s))`, where
`L(2s) = polarLength (signedPolarDensity b) (2s)` is the length of the metric circle of radius
`2s` (`GaussPolarImmersion.normal_oscillation`). Any two points of the annulus are joined by a
radial segment down to the circle `|z| = 2s`, an arc of that circle, and a radial segment up;
along each piece `‖dN v‖ = κ ‖dF v‖`, radial segments have unit speed and the arc has speed
`signedPolarDensity b` (`radial_normal_variation`, `arc_normal_variation`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R : ℝ}

theorem normal_contDiffAt (h : GaussPolarImmersion F b κ R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ContDiffAt ℝ 1 (euclideanUnitChartNormal F) z :=
  euclideanUnitChartNormal_contDiffAt ((h.smooth z hz).of_le (by norm_num)) (h.immersion z hz)

theorem normal_contDiffOn (h : GaussPolarImmersion F b κ R) :
    ContDiffOn ℝ 1 (euclideanUnitChartNormal F) (ball (0:ℂ) R) :=
  fun _ hz => (h.normal_contDiffAt hz).contDiffWithinAt

theorem position_contDiffOn (h : GaussPolarImmersion F b κ R) :
    ContDiffOn ℝ 1 F (ball (0:ℂ) R) :=
  fun z hz => ((h.smooth z hz).of_le (by norm_num)).contDiffWithinAt

theorem smul_mem_ball {u : ℂ} (unit : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) (htR : t < R) :
    t • u ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  exact htR

theorem circleMap_mem_ball {r θ : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    circleMap 0 r θ ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr]
  exact hrR

/-- Normal variation along a radial segment `t ↦ t u`, `t ∈ [a, c]`. -/
theorem radial_normal_variation (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1)
    {a c K : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < R)
    (bound : ∀ t ∈ Icc a c, κ (t • u) ≤ K) :
    ‖euclideanUnitChartNormal F (c • u) - euclideanUnitChartNormal F (a • u)‖ ≤ K * (c - a) := by
  have mem : ∀ t ∈ Icc a c, t • u ∈ ball (0:ℂ) R := fun t ht =>
    smul_mem_ball unit (ha.le.trans ht.1) (ht.2.trans_lt hc)
  have deriv : ∀ t ∈ Icc a c, HasDerivAt (fun t : ℝ => euclideanUnitChartNormal F (t • u))
      (fderiv ℝ (euclideanUnitChartNormal F) (t • u) u) t := by
    intro t ht
    have hN := ((h.normal_contDiffAt (mem t ht)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    exact hN.comp_hasDerivAt t hline
  have bnd : ∀ t ∈ Ico a c, ‖fderiv ℝ (euclideanUnitChartNormal F) (t • u) u‖ ≤ K := by
    intro t ht
    have ht' : t ∈ Icc a c := Ico_subset_Icc_self ht
    rw [h.curvature _ (mem t ht'), h.radial_speed unit (ha.trans_le ht'.1).ne' (mem t ht'),
      mul_one]
    exact bound t ht'
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (deriv t ht).hasDerivWithinAt) bnd c (right_mem_Icc.mpr hac)

/-- Speed of the metric circle as a continuous function of the angle. -/
theorem circle_speed_continuous (h : GaussPolarImmersion F b κ R) {r : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) :
    Continuous fun θ : ℝ =>
      ‖coordinateToEuclidean (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 r θ * I))‖ := by
  have hF : ContinuousOn (fderiv ℝ F) (ball (0:ℂ) R) :=
    h.position_contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hc : Continuous (circleMap 0 r) := continuous_circleMap 0 r
  have hfd : Continuous fun θ : ℝ => fderiv ℝ F (circleMap 0 r θ) :=
    hF.comp_continuous hc (fun θ => circleMap_mem_ball hr hrR)
  exact (coordinateToEuclidean.continuous.comp ((hfd.clm_apply (hc.mul continuous_const)))).norm

/-- Normal variation along an arc of a metric circle. -/
theorem arc_normal_variation (h : GaussPolarImmersion F b κ R) {r K θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hrR : r < R) (hθ : θ₁ ≤ θ₂) (bound : ∀ θ, κ (circleMap 0 r θ) ≤ K) :
    ‖euclideanUnitChartNormal F (circleMap 0 r θ₂) - euclideanUnitChartNormal F (circleMap 0 r θ₁)‖ ≤
      K * ∫ θ in θ₁..θ₂, signedPolarDensity b (polarParameterCLM (r, θ)) := by
  have mem (θ : ℝ) : circleMap 0 r θ ∈ ball (0:ℂ) R := circleMap_mem_ball hr.le hrR
  have hN : ContinuousOn (fderiv ℝ (euclideanUnitChartNormal F)) (ball (0:ℂ) R) :=
    h.normal_contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hc : Continuous (circleMap 0 r) := continuous_circleMap 0 r
  have deriv (θ : ℝ) : HasDerivAt (fun θ => euclideanUnitChartNormal F (circleMap 0 r θ))
      (fderiv ℝ (euclideanUnitChartNormal F) (circleMap 0 r θ) (circleMap 0 r θ * I)) θ :=
    ((h.normal_contDiffAt (mem θ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 r θ)
  have continuousDeriv : Continuous fun θ =>
      fderiv ℝ (euclideanUnitChartNormal F) (circleMap 0 r θ) (circleMap 0 r θ * I) :=
    (hN.comp_continuous hc mem).clm_apply (hc.mul continuous_const)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ₁) (b := θ₂)
    (fun θ _ => deriv θ) (continuousDeriv.intervalIntegrable _ _)
  have K0 : 0 ≤ K := (h.nonnegative _).trans (bound 0)
  have speedCont := h.circle_speed_continuous hr.le hrR
  have pointwise (θ : ℝ) :
      ‖fderiv ℝ (euclideanUnitChartNormal F) (circleMap 0 r θ) (circleMap 0 r θ * I)‖ ≤
        K * ‖coordinateToEuclidean (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 r θ * I))‖ := by
    rw [h.curvature _ (mem θ)]
    exact mul_le_mul_of_nonneg_right (bound θ) (norm_nonneg _)
  have estimate := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hθ
    (Eventually.of_forall fun θ _ => pointwise θ)
    ((continuous_const.mul speedCont).intervalIntegrable θ₁ θ₂)
  rw [ftc] at estimate
  refine estimate.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact h.circle_speed hr.le (mem θ)

/-- The metric circle of radius `r` has length `polarLength (signedPolarDensity b) r`, and any
arc over `[θ₁, θ₂] ⊆ [-π, π]` is at most that long. -/
theorem arc_length_le (h : GaussPolarImmersion F b κ R) {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hrR : r < R) (h1 : -Real.pi ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ Real.pi) :
    (∫ θ in θ₁..θ₂, signedPolarDensity b (polarParameterCLM (r, θ))) ≤
      polarLength (signedPolarDensity b) r := by
  have speedCont := h.circle_speed_continuous hr.le hrR
  have same : (fun θ => signedPolarDensity b (polarParameterCLM (r, θ))) =
      fun θ => ‖coordinateToEuclidean (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 r θ * I))‖ := by
    funext θ
    exact (h.circle_speed hr.le (circleMap_mem_ball hr.le hrR)).symm
  have continuousJ : Continuous fun θ => signedPolarDensity b (polarParameterCLM (r, θ)) := by
    rw [same]; exact speedCont
  have mono := intervalIntegral.integral_mono_interval (μ := volume) h1 h12 h2
    (Eventually.of_forall fun θ => by
      change 0 ≤ signedPolarDensity b (polarParameterCLM (r, θ))
      rw [← h.circle_speed hr.le (circleMap_mem_ball hr.le hrR)]
      exact norm_nonneg _)
    (continuousJ.intervalIntegrable (-Real.pi) Real.pi)
  refine mono.trans_eq ?_
  have shift := (signedPolarDensity_angular_periodic b r).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2*Real.pi = Real.pi by ring, zero_add] at shift
  exact shift

/-- **CM II (1.14).** Oscillation of the normal on the parameter annulus `2s ≤ |z| ≤ 8s`. -/
theorem normal_oscillation (h : GaussPolarImmersion F b κ R) {s K : ℝ} (hs : 0 < s)
    (hR : 8*s < R) (bound : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → κ z ≤ K) {z w : ℂ}
    (hz : 2*s ≤ ‖z‖ ∧ ‖z‖ ≤ 8*s) (hw : 2*s ≤ ‖w‖ ∧ ‖w‖ ≤ 8*s) :
    ‖euclideanUnitChartNormal F z - euclideanUnitChartNormal F w‖ ≤
      K * (12*s + polarLength (signedPolarDensity b) (2*s)) := by
  have K0 : 0 ≤ K := (h.nonnegative z).trans (bound z hz.1 hz.2)
  have polar (x : ℂ) : x = ‖x‖ • Complex.exp (Complex.arg x * I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have unit (x : ℂ) : ‖Complex.exp (Complex.arg x * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have onCircle (x : ℂ) : (2*s) • Complex.exp (Complex.arg x * I) =
      circleMap 0 (2*s) (Complex.arg x) := by
    rw [circleMap_zero, Complex.real_smul]
  -- radial pieces
  have radial (x : ℂ) (hx : 2*s ≤ ‖x‖ ∧ ‖x‖ ≤ 8*s) :
      ‖euclideanUnitChartNormal F x - euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg x))‖ ≤
        K * (6*s) := by
    have hrad := h.radial_normal_variation (unit x) (a := 2*s) (c := ‖x‖) (K := K) (by positivity)
      hx.1 (hx.2.trans_lt hR) (fun t ht => by
        apply bound
        · rw [norm_smul, unit, mul_one, Real.norm_eq_abs,
            abs_of_nonneg ((by positivity : (0:ℝ) ≤ 2*s).trans ht.1)]
          exact ht.1
        · rw [norm_smul, unit, mul_one, Real.norm_eq_abs,
            abs_of_nonneg ((by positivity : (0:ℝ) ≤ 2*s).trans ht.1)]
          exact ht.2.trans hx.2)
    rw [← polar x, onCircle x] at hrad
    calc _ ≤ K * (‖x‖ - 2*s) := hrad
      _ ≤ K * (6*s) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) K0
  -- the arc
  have circleBound (θ : ℝ) : κ (circleMap 0 (2*s) θ) ≤ K := by
    apply bound
    · rw [norm_circleMap_zero, abs_of_nonneg (by positivity)]
    · rw [norm_circleMap_zero, abs_of_nonneg (by positivity)]; linarith
  have arc : ‖euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg z)) -
      euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg w))‖ ≤
        K * polarLength (signedPolarDensity b) (2*s) := by
    have h2s : (2:ℝ)*s < R := by linarith
    rcases le_total (Complex.arg w) (Complex.arg z) with hle | hle
    · have hv := h.arc_normal_variation (by positivity) h2s hle circleBound
      have hl := h.arc_length_le (by positivity) h2s (Complex.neg_pi_lt_arg w).le hle
        (Complex.arg_le_pi z)
      exact hv.trans (mul_le_mul_of_nonneg_left hl K0)
    · have hv := h.arc_normal_variation (by positivity) h2s hle circleBound
      have hl := h.arc_length_le (by positivity) h2s (Complex.neg_pi_lt_arg z).le hle
        (Complex.arg_le_pi w)
      rw [norm_sub_rev]
      exact hv.trans (mul_le_mul_of_nonneg_left hl K0)
  have rz := radial z hz
  have rw' := radial w hw
  rw [norm_sub_rev] at rw'
  calc ‖euclideanUnitChartNormal F z - euclideanUnitChartNormal F w‖
      ≤ ‖euclideanUnitChartNormal F z - euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg z))‖ +
        ‖euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg z)) -
          euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg w))‖ +
        ‖euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg w)) -
          euclideanUnitChartNormal F w‖ := by
        have t1 := norm_sub_le_norm_sub_add_norm_sub (euclideanUnitChartNormal F z)
          (euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg z)))
          (euclideanUnitChartNormal F w)
        have t2 := norm_sub_le_norm_sub_add_norm_sub
          (euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg z)))
          (euclideanUnitChartNormal F (circleMap 0 (2*s) (Complex.arg w)))
          (euclideanUnitChartNormal F w)
        linarith
    _ ≤ K * (6*s) + K * polarLength (signedPolarDensity b) (2*s) + K * (6*s) := by
        gcongr
    _ = K * (12*s + polarLength (signedPolarDensity b) (2*s)) := by ring

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_normal_variation
#print axioms TwoAxisHelicoid.GaussPolarImmersion.arc_normal_variation
#print axioms TwoAxisHelicoid.GaussPolarImmersion.normal_oscillation
