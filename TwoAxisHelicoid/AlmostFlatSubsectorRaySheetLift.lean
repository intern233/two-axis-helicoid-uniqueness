import TwoAxisHelicoid.AlmostFlatSubsectorLength
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# CM I Cor II.1.23, step T9 (the ray-sheet lemma A8): planar preliminaries

Three surface-free facts used by the planar ray-sheet lemma
(`TwoAxisHelicoid/AlmostFlatSubsectorRaySheet.lean`).

* A continuous logarithm `L` of a map `F` (`exp ∘ L = F` near `z₀`) is locally
  `L z₀ + log (F / F z₀)`. Hence it is as smooth as `F`, and `DF = F · DL`
  (`almost_flat_ray_sheet_log_local`, `almost_flat_ray_sheet_log_contDiffAt`,
  `almost_flat_ray_sheet_log_fderiv`). No covering-space argument is needed.
* Displacement along an almost straight ray: `‖∂_t F - e‖ ≤ η` on `[t₀, t]`
  gives `‖F(t) - F(t₀) - (t - t₀) e‖ ≤ η (t - t₀)`
  (`almost_flat_ray_sheet_displacement`).
* Sector estimates for a point `F` near `d e` (`‖e‖ = 1`), with
  `‖F - d e‖ ≤ c + η d`, `2c < d` and `η ≤ 1/10`
  (`almost_flat_ray_sheet_twist_bounds`, `almost_flat_ray_sheet_sector`,
  `almost_flat_ray_sheet_angle`):
  * `F ē` lies in the right half-plane;
  * `Re (F̄ D) > 0` whenever `‖D - e‖ ≤ η`, so `|F|` grows along the ray;
  * `(1 - η) d - c ≤ ‖F‖ ≤ (1 + η) d + c`;
  * if moreover `4c ≤ ‖F‖`, then `|arg (F ē)| ≤ π/6`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ContDiff Topology

/-- A continuous logarithm is locally the principal logarithm of the ratio. -/
theorem almost_flat_ray_sheet_log_local {E : Type*} [TopologicalSpace E] {F L : E → ℂ} {z₀ : E}
    (continuousL : ContinuousAt L z₀) (lift : ∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = F z) :
    L =ᶠ[𝓝 z₀] fun z => L z₀ + Complex.log (F z / F z₀) := by
  have base : Complex.exp (L z₀) = F z₀ := lift.self_of_nhds
  have close : ∀ᶠ z in 𝓝 z₀, dist (L z) (L z₀) < Real.pi :=
    Metric.tendsto_nhds.mp continuousL.tendsto Real.pi Real.pi_pos
  filter_upwards [lift, close] with z hz hc
  have bound : |(L z - L z₀).im| < Real.pi := by
    rw [dist_eq_norm] at hc
    exact (Complex.abs_im_le_norm _).trans_lt hc
  have key : Complex.log (Complex.exp (L z - L z₀)) = L z - L z₀ :=
    Complex.log_exp (by linarith [(abs_lt.mp bound).1]) (by linarith [(abs_lt.mp bound).2])
  rw [Complex.exp_sub, hz, base] at key
  rw [key]
  ring

/-- A continuous logarithm of a `C^n` map is `C^n`. -/
theorem almost_flat_ray_sheet_log_contDiffAt {F L : ℂ → ℂ} {z₀ : ℂ} {n : WithTop ℕ∞}
    (smoothF : ContDiffAt ℝ n F z₀) (continuousL : ContinuousAt L z₀)
    (lift : ∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = F z) : ContDiffAt ℝ n L z₀ := by
  have nonzero : F z₀ ≠ 0 := by
    rw [← lift.self_of_nhds]
    exact Complex.exp_ne_zero _
  have slit : F z₀ / F z₀ ∈ slitPlane := by
    rw [div_self nonzero]
    exact one_mem_slitPlane
  have logSmooth : ContDiffAt ℝ n Complex.log (F z₀ / F z₀) :=
    (Complex.contDiffAt_log slit).restrict_scalars ℝ
  have ratio : ContDiffAt ℝ n (fun z => F z / F z₀) z₀ := smoothF.div_const (F z₀)
  exact (contDiffAt_const.add (logSmooth.comp z₀ ratio)).congr_of_eventuallyEq
    (almost_flat_ray_sheet_log_local continuousL lift)

/-- The derivative of a logarithm: `DF = F · DL`. -/
theorem almost_flat_ray_sheet_log_fderiv {F L : ℂ → ℂ} {z₀ : ℂ}
    (differentiableL : DifferentiableAt ℝ L z₀)
    (lift : ∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = F z) (v : ℂ) :
    fderiv ℝ F z₀ v = F z₀ * fderiv ℝ L z₀ v := by
  have composite : HasFDerivAt (fun z => Complex.exp (L z))
      (Complex.exp (L z₀) • fderiv ℝ L z₀) z₀ :=
    (Complex.hasDerivAt_exp (L z₀)).comp_hasFDerivAt z₀ differentiableL.hasFDerivAt
  have same : HasFDerivAt F (Complex.exp (L z₀) • fderiv ℝ L z₀) z₀ :=
    composite.congr_of_eventuallyEq (lift.mono fun z hz => hz.symm)
  rw [same.fderiv, lift.self_of_nhds]
  rfl

/-- Displacement along an almost straight parameter ray. -/
theorem almost_flat_ray_sheet_displacement {F : ℂ → ℂ} {t₀ t s η : ℝ} {e : ℂ} (ht : t₀ ≤ t)
    (differentiable : ∀ τ ∈ Icc t₀ t, DifferentiableAt ℝ F (polarParameterCLM (τ, s)))
    (ray : ∀ τ ∈ Icc t₀ t, ‖fderiv ℝ F (polarParameterCLM (τ, s)) 1 - e‖ ≤ η) :
    ‖F (polarParameterCLM (t, s)) - F (polarParameterCLM (t₀, s)) - ((t - t₀ : ℝ) : ℂ) * e‖ ≤
      η * (t - t₀) := by
  have derivative : ∀ τ ∈ Icc t₀ t,
      HasDerivWithinAt (fun τ : ℝ => F (polarParameterCLM (τ, s)) - (τ : ℂ) * e)
        (fderiv ℝ F (polarParameterCLM (τ, s)) 1 - e) (Icc t₀ t) τ := by
    intro τ hτ
    have along : HasDerivAt (fun τ : ℝ => F (polarParameterCLM (τ, s)))
        (fderiv ℝ F (polarParameterCLM (τ, s)) 1) τ :=
      (differentiable τ hτ).hasFDerivAt.comp_hasDerivAt τ (almost_flat_ray_param_hasDerivAt s τ)
    have linear : HasDerivAt (fun τ : ℝ => (τ : ℂ) * e) e τ := by
      simpa using ((hasDerivAt_id τ).ofReal_comp).mul_const e
    exact (along.sub linear).hasDerivWithinAt
  have bound := norm_image_sub_le_of_norm_deriv_le_segment' derivative
    (fun τ hτ => ray τ (Ico_subset_Icc_self hτ)) t ⟨ht, le_rfl⟩
  calc ‖F (polarParameterCLM (t, s)) - F (polarParameterCLM (t₀, s)) - ((t - t₀ : ℝ) : ℂ) * e‖
      = ‖(F (polarParameterCLM (t, s)) - (t : ℂ) * e) -
          (F (polarParameterCLM (t₀, s)) - (t₀ : ℂ) * e)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ η * (t - t₀) := bound

/-- Decomposition of a point near the ray `d e`, with error `E = F - d e`. -/
theorem almost_flat_ray_sheet_twist_bounds {F e : ℂ} {d : ℝ} (unit : ‖e‖ = 1) (hd : 0 ≤ d) :
    d - ‖F - (d : ℂ) * e‖ ≤ (F * starRingEnd ℂ e).re ∧
      |(F * starRingEnd ℂ e).im| ≤ ‖F - (d : ℂ) * e‖ ∧
      ‖F * starRingEnd ℂ e‖ = ‖F‖ ∧
      d - ‖F - (d : ℂ) * e‖ ≤ ‖F‖ ∧ ‖F‖ ≤ d + ‖F - (d : ℂ) * e‖ := by
  have conjUnit : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj', unit]
    norm_num
  have normConj : ‖starRingEnd ℂ e‖ = 1 := by rw [Complex.norm_conj, unit]
  have normRay : ‖(d : ℂ) * e‖ = d := by
    rw [norm_mul, unit, mul_one, Complex.norm_real, Real.norm_of_nonneg hd]
  have twist : F * starRingEnd ℂ e = (d : ℂ) + (F - (d : ℂ) * e) * starRingEnd ℂ e := by
    have expand : (F - (d : ℂ) * e) * starRingEnd ℂ e =
        F * starRingEnd ℂ e - (d : ℂ) * (e * starRingEnd ℂ e) := by ring
    rw [expand, conjUnit]
    ring
  have normError : ‖(F - (d : ℂ) * e) * starRingEnd ℂ e‖ = ‖F - (d : ℂ) * e‖ := by
    rw [norm_mul, normConj, mul_one]
  have reBound := Complex.abs_re_le_norm ((F - (d : ℂ) * e) * starRingEnd ℂ e)
  have imBound := Complex.abs_im_le_norm ((F - (d : ℂ) * e) * starRingEnd ℂ e)
  rw [normError] at reBound imBound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [twist, add_re, ofReal_re]
    linarith [(abs_le.mp reBound).1]
  · rw [twist, add_im, ofReal_im, zero_add]
    exact imBound
  · rw [norm_mul, normConj, mul_one]
  · have h := norm_sub_le F (F - (d : ℂ) * e)
    have identity : F - (F - (d : ℂ) * e) = (d : ℂ) * e := by ring
    rw [identity, normRay] at h
    linarith
  · have h := norm_add_le ((d : ℂ) * e) (F - (d : ℂ) * e)
    have identity : (d : ℂ) * e + (F - (d : ℂ) * e) = F := by ring
    rw [identity, normRay] at h
    exact h

/-- **Sector estimates.** A point `F` within `c + η d` of the ray point `d e`
(`2c < d`, `η ≤ 1/10`) lies in the half-plane of `e`, moves outward along any
direction `D` with `‖D - e‖ ≤ η`, and satisfies two-sided norm bounds. -/
theorem almost_flat_ray_sheet_sector {F D e : ℂ} {d c η : ℝ} (unit : ‖e‖ = 1)
    (hη : η ≤ 1 / 10) (hc : 0 ≤ c) (hd : 2 * c < d)
    (position : ‖F - (d : ℂ) * e‖ ≤ c + η * d) (speed : ‖D - e‖ ≤ η) :
    0 < (F * starRingEnd ℂ e).re ∧ 0 < (starRingEnd ℂ F * D).re ∧
      ‖F‖ ≤ (1 + η) * d + c ∧ (1 - η) * d - c ≤ ‖F‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans speed
  have dpos : 0 < d := by linarith
  obtain ⟨hre, -, -, lower, upper⟩ := almost_flat_ray_sheet_twist_bounds (F := F) unit dpos.le
  have hηd : η * d ≤ 1 / 10 * d := mul_le_mul_of_nonneg_right hη dpos.le
  have decomposition : starRingEnd ℂ F * D =
      starRingEnd ℂ (F * starRingEnd ℂ e) + starRingEnd ℂ F * (D - e) := by
    rw [map_mul, Complex.conj_conj]
    ring
  have errorRe := Complex.abs_re_le_norm (starRingEnd ℂ F * (D - e))
  rw [norm_mul, Complex.norm_conj] at errorRe
  have errorBound : ‖F‖ * ‖D - e‖ ≤ ‖F‖ * η := mul_le_mul_of_nonneg_left speed (norm_nonneg F)
  have growth : η * ‖F‖ ≤ η * d + η * ‖F - (d : ℂ) * e‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left upper hη0
  have errorη : η * ‖F - (d : ℂ) * e‖ ≤ η * c + η * (η * d) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left position hη0
  have hηc : η * c ≤ 1 / 10 * c := mul_le_mul_of_nonneg_right hη hc
  have hηηd : η * (η * d) ≤ 1 / 10 * (η * d) :=
    mul_le_mul_of_nonneg_right hη (mul_nonneg hη0 dpos.le)
  have expand₁ : (1 + η) * d = d + η * d := by ring
  have expand₂ : (1 - η) * d = d - η * d := by ring
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [decomposition, add_re, Complex.conj_re]
  have h := (abs_le.mp errorRe).1
  have h' : -(‖F‖ * η) ≤ (starRingEnd ℂ F * (D - e)).re := by linarith
  have commute : ‖F‖ * η = η * ‖F‖ := mul_comm _ _
  linarith

/-- **Angle bound.** Beyond the inner radius `4c` the point `F` lies within the
angle `π/6` of the ray direction `e`. -/
theorem almost_flat_ray_sheet_angle {F e : ℂ} {d c η : ℝ} (unit : ‖e‖ = 1)
    (hη : η ≤ 1 / 10) (hc : 0 ≤ c) (hd : 2 * c < d)
    (position : ‖F - (d : ℂ) * e‖ ≤ c + η * d) (far : 4 * c ≤ ‖F‖) :
    |arg (F * starRingEnd ℂ e)| ≤ Real.pi / 6 := by
  have dpos : 0 < d := by linarith
  obtain ⟨hre, him, normTwist, lower, -⟩ := almost_flat_ray_sheet_twist_bounds (F := F) unit dpos.le
  have hηd : η * d ≤ 1 / 10 * d := mul_le_mul_of_nonneg_right hη dpos.le
  have positiveNorm : 0 < ‖F‖ := by linarith
  have halfBound : |(F * starRingEnd ℂ e).im| ≤ ‖F‖ / 2 := by linarith
  have reNonneg : 0 ≤ (F * starRingEnd ℂ e).re := by linarith
  rw [Complex.arg_of_re_nonneg reNonneg, normTwist]
  have ratio : |(F * starRingEnd ℂ e).im / ‖F‖| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos positiveNorm, div_le_iff₀ positiveNorm]
    linarith
  have ratioBounds := abs_le.mp ratio
  have inside : (F * starRingEnd ℂ e).im / ‖F‖ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [ratioBounds.1], by linarith [ratioBounds.2]⟩
  have angle : Real.pi / 6 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have angle' : -(Real.pi / 6) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [abs_le]
  constructor
  · rw [Real.le_arcsin_iff_sin_le angle' inside, Real.sin_neg, Real.sin_pi_div_six]
    linarith [ratioBounds.1]
  · rw [Real.arcsin_le_iff_le_sin inside angle, Real.sin_pi_div_six]
    exact ratioBounds.2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_log_local
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_log_contDiffAt
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_log_fderiv
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_displacement
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_twist_bounds
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_sector
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_angle
