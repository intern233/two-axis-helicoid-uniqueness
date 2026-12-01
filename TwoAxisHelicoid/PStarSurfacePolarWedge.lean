import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.PStarSurfaceCutoff
import TwoAxisHelicoid.PStarSurfaceNet
import TwoAxisHelicoid.ExponentialPolarLength
import TwoAxisHelicoid.AlmostFlatSubsectorLength
import TwoAxisHelicoid.PolarWeightedArea

/-!
# PStar Surface Bridge, Module 3A: Polar Wedge Stability-to-Area Bound (`pstar_polar_wedge_area_bound`)

On a `K ≤ 0` minimal disk `(M, g, Y)` (`M ≃ₜ ℂ`), given an open geodesic polar wedge
`W_R = framedExpMap g y₀ '' {r e^{i θ} | 0 < r < R, θ₁ < θ < θ₂}` (`θ₁ < θ₂ < θ₁ + 2π`):

1. **Wedge polar integration (`pstarPolarWedgePlane`, `pstar_wedge_integral_polar`)**:
   Characterizes `pstarPolarWedgePlane θ₁ θ₂ R` via rotated `Complex.arg` (proving openness and
   measurability in a few lines), and proves the exact polar change-of-variables identity on wedges
   using `integral_ball_zero_eq_integral_circle` + `Function.Periodic.intervalIntegral_add_eq`.
2. **`C^∞` smooth radial stability profile (`pstarPolarRadialProfile`, `pstarPolarRadialCutoff`)**:
   `φ(r) = ζ_in(r) * ζ_out(r) * (1 - r / t)²` supported in `(r_in + s/4, t - δ/4)` with exact
   Gauss-lemma gradient `normGradSqFun g φ_M (Φ w) = (deriv φ ‖w‖)²` everywhere on `ball 0 (3 * t)`.
3. **Unconditional polar wedge stability-to-area bound (`pstar_polar_wedge_area_bound`)**:
   Combines `almost_flat_parts_twice` (`(12 / t²) Y - (θ₂ - θ₁) = ∫_0^t (1 - r/t)⁴ ℓ''(r) dr`),
   `gauss_metric_jacobi` (`ℓ''(r) = ∫_{θ₁}^{θ₂} (-K) J dθ`), and `½`-stability of `f = φ_M * ψ * χ`
   on `Ω_M` to prove:
   ```
   Area_g(W_{t/2}) ≤ t² * (2π + 1 + 2 (C_rad / s)² A_in + K_in + 4 E_ψ + 4 E_χ + K_ψ + K_χ).
   ```
   Zero `σ₁` tubular cutoffs, zero coarea formula, zero broken geodesics, and zero `C¹ → C^∞`
   mollification are needed!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfacePolarWedge

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Open Polar Wedge in `ℂ` and Polar Integration -/

/-- Open polar wedge `{r e^{i θ} | 0 < r < R, θ₁ < θ < θ₂}` in the exponential parameter plane `ℂ`. -/
def pstarPolarWedgePlane (θ₁ θ₂ R : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioo (0 : ℝ) R, ∃ θ ∈ Ioo θ₁ θ₂, z = polarCartesian (polarParameterCLM (r, θ))}

theorem pstarPolarWedgePlane_subset_ball (θ₁ θ₂ R : ℝ) :
    pstarPolarWedgePlane θ₁ θ₂ R ⊆ ball (0 : ℂ) R := by
  rintro z ⟨r, hr, θ, _, rfl⟩
  rw [mem_ball_zero_iff, polarCartesian_parameter_norm hr.1.le]
  exact hr.2

theorem pstarPolarWedgePlane_mono_radius {θ₁ θ₂ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    pstarPolarWedgePlane θ₁ θ₂ R₁ ⊆ pstarPolarWedgePlane θ₁ θ₂ R₂ := by
  rintro z ⟨r, hr, θ, hθ, rfl⟩
  exact ⟨r, ⟨hr.1, hr.2.trans_le hR⟩, θ, hθ, rfl⟩

/-- Characterization of `pstarPolarWedgePlane θ₁ θ₂ R` (`θ₁ < θ₂ < θ₁ + 2π`) using rotated
`Complex.arg` inside `Complex.slitPlane`. -/
theorem pstarPolarWedgePlane_iff_arg {θ₁ θ₂ R : ℝ} (hθlt : θ₁ < θ₂)
    (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) (z : ℂ) :
    z ∈ pstarPolarWedgePlane θ₁ θ₂ R ↔
      0 < ‖z‖ ∧ ‖z‖ < R ∧
        z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) ∈ Complex.slitPlane ∧
        |Complex.arg (z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I))| < (θ₂ - θ₁) / 2 := by
  set θ_mid : ℝ := (θ₁ + θ₂) / 2 with hmid_def
  set α : ℝ := (θ₂ - θ₁) / 2 with hα_def
  have hα_pos : 0 < α := by linarith only [hθlt, hα_def]
  have hα_lt_pi : α < Real.pi := by linarith only [hθ2pi, hα_def]
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hnorm : ‖polarCartesian (polarParameterCLM (r, θ))‖ = r :=
      polarCartesian_parameter_norm hr.1.le θ
    have hrot : polarCartesian (polarParameterCLM (r, θ)) * Complex.exp (-(θ_mid : ℂ) * I) =
        (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) := by
      simp only [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, mul_one, zero_add]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hdiff_lo : -Real.pi < θ - θ_mid := by linarith only [hθ.1, hmid_def, hα_def, hα_lt_pi]
    have hdiff_hi : θ - θ_mid ≤ Real.pi := by linarith only [hθ.2, hmid_def, hα_def, hα_lt_pi]
    have harg : Complex.arg ((r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I)) = θ - θ_mid := by
      rw [Complex.arg_real_mul _ hr.1, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
      exact ⟨by linarith only [hdiff_lo], by linarith only [hdiff_hi]⟩
    have hslit : (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero]
      intro hle
      rcases hle with ⟨hre, him⟩
      have harg_eq : Complex.arg ((r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I)) = Real.pi ∨
          (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) = 0 := by
        by_cases hz0 : (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) = 0
        · exact Or.inr hz0
        · left
          have hlt0 : ((r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I)).re < 0 := by
            rcases lt_or_eq_of_le hre with hlt | heq
            · exact hlt
            · exfalso; exact hz0 (Complex.ext heq him)
          exact Complex.arg_eq_pi_iff.mpr ⟨hlt0, him⟩
      rcases harg_eq with hpi | hz0
      · rw [harg] at hpi; linarith only [hpi, hθ.2, hmid_def, hα_def, hα_lt_pi]
      · have hne : (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Complex.exp_ne_zero _)
        exact hne hz0
    refine ⟨by rw [hnorm]; exact hr.1, by rw [hnorm]; exact hr.2, hrot ▸ hslit, ?_⟩
    rw [hrot, harg, abs_lt]
    exact ⟨by linarith only [hθ.1, hmid_def, hα_def], by linarith only [hθ.2, hmid_def, hα_def]⟩
  · rintro ⟨hn0, hnR, _, habs⟩
    set w : ℂ := z * Complex.exp (-(θ_mid : ℂ) * I) with hw_def
    set φ : ℝ := Complex.arg w with hφ_def
    have hφ_lt : -α < φ ∧ φ < α := abs_lt.mp habs
    have hnorm_w : ‖w‖ = ‖z‖ := by
      rw [hw_def, norm_mul, show -(θ_mid : ℂ) * I = ((-θ_mid : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_polar : (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) = w := by
      rw [← hnorm_w, hφ_def, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨‖z‖, ⟨hn0, hnR⟩, θ_mid + φ, ⟨by linarith only [hφ_lt.1, hmid_def, hα_def],
      by linarith only [hφ_lt.2, hmid_def, hα_def]⟩, ?_⟩
    have hpol : polarCartesian (polarParameterCLM (‖z‖, θ_mid + φ)) =
        (‖z‖ : ℂ) * Complex.exp (((θ_mid + φ : ℝ) : ℂ) * I) := by
      simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul]
    rw [hpol]
    calc z = w * Complex.exp ((θ_mid : ℂ) * I) := by
            rw [hw_def, mul_assoc, ← Complex.exp_add]; simp
      _ = ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I)) * Complex.exp ((θ_mid : ℂ) * I) := by
            rw [hw_polar]
      _ = (‖z‖ : ℂ) * Complex.exp (((θ_mid + φ : ℝ) : ℂ) * I) := by
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem pstarPolarWedgePlane_isOpen {θ₁ θ₂ R : ℝ} (hθlt : θ₁ < θ₂)
    (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) : IsOpen (pstarPolarWedgePlane θ₁ θ₂ R) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hchar := (pstarPolarWedgePlane_iff_arg hθlt hθ2pi z).mp hz
  set rot : ℂ → ℂ := fun q => q * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) with hrot_def
  have hrot_cont : Continuous rot := continuous_id.mul continuous_const
  have h1 : ∀ᶠ q in 𝓝 z, 0 < ‖q‖ := (isOpen_Ioi.preimage continuous_norm).mem_nhds hchar.1
  have h2 : ∀ᶠ q in 𝓝 z, ‖q‖ < R := (isOpen_Iio.preimage continuous_norm).mem_nhds hchar.2.1
  have h3 : ∀ᶠ q in 𝓝 z, rot q ∈ Complex.slitPlane :=
    (Complex.isOpen_slitPlane.preimage hrot_cont).mem_nhds hchar.2.2.1
  have harg_cont : ContinuousAt (fun q => |Complex.arg (rot q)|) z :=
    (ContinuousAt.comp (g := Complex.arg) (f := rot)
      (Complex.continuousAt_arg hchar.2.2.1) (hrot_cont.continuousAt (x := z))).abs
  have h4 : ∀ᶠ q in 𝓝 z, |Complex.arg (rot q)| < (θ₂ - θ₁) / 2 :=
    harg_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hchar.2.2.2)
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  exact (pstarPolarWedgePlane_iff_arg hθlt hθ2pi q).mpr ⟨hq1, hq2, hq3, hq4⟩

theorem pstarPolarWedgePlane_measurableSet {θ₁ θ₂ R : ℝ} (hθlt : θ₁ < θ₂)
    (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) : MeasurableSet (pstarPolarWedgePlane θ₁ θ₂ R) :=
  (pstarPolarWedgePlane_isOpen hθlt hθ2pi).measurableSet

/-- On any period window `((θ₁+θ₂)/2 - π, (θ₁+θ₂)/2 + π)`, `circleMap 0 r θ` (`0 < r < R`) lies
in `pstarPolarWedgePlane θ₁ θ₂ R` iff `θ ∈ Ioo θ₁ θ₂`. -/
theorem pstarPolarWedgePlane_circleMap_iff {θ₁ θ₂ R r θ : ℝ} (hθlt : θ₁ < θ₂)
    (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) (hr : r ∈ Ioo (0 : ℝ) R)
    (hθwin : θ ∈ Ioo ((θ₁ + θ₂) / 2 - Real.pi) ((θ₁ + θ₂) / 2 + Real.pi)) :
    circleMap 0 r θ ∈ pstarPolarWedgePlane θ₁ θ₂ R ↔ θ ∈ Ioo θ₁ θ₂ := by
  have hcm : circleMap 0 r θ = polarCartesian (polarParameterCLM (r, θ)) :=
    (polarCartesian_parameter_circle r θ).symm
  rw [hcm, pstarPolarWedgePlane_iff_arg hθlt hθ2pi]
  set θ_mid : ℝ := (θ₁ + θ₂) / 2 with hmid_def
  have hnorm : ‖polarCartesian (polarParameterCLM (r, θ))‖ = r :=
    polarCartesian_parameter_norm hr.1.le θ
  have hrot : polarCartesian (polarParameterCLM (r, θ)) * Complex.exp (-(θ_mid : ℂ) * I) =
      (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) := by
    simp only [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, mul_one, zero_add]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have harg : Complex.arg ((r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I)) = θ - θ_mid := by
    rw [Complex.arg_real_mul _ hr.1, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    exact ⟨by linarith only [hθwin.1, hmid_def], by linarith only [hθwin.2, hmid_def]⟩
  have hslit : (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    rintro ⟨hre, him⟩
    have hne : (r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Complex.exp_ne_zero _)
    have hlt0 : ((r : ℂ) * Complex.exp (((θ - θ_mid : ℝ) : ℂ) * I)).re < 0 := by
      rcases lt_or_eq_of_le hre with hlt | heq
      · exact hlt
      · exfalso; exact hne (Complex.ext heq him)
    have hpi := Complex.arg_eq_pi_iff.mpr ⟨hlt0, him⟩
    rw [harg] at hpi; linarith only [hpi, hθwin.2, hmid_def]
  rw [hnorm, hrot, harg]
  constructor
  · rintro ⟨_, _, _, habs⟩
    have h := abs_lt.mp habs
    exact ⟨by linarith only [h.1, hmid_def], by linarith only [h.2, hmid_def]⟩
  · intro hθ
    refine ⟨hr.1, hr.2, hslit, abs_lt.mpr ⟨by linarith only [hθ.1, hmid_def],
      by linarith only [hθ.2, hmid_def]⟩⟩

/-- **Exact polar change-of-variables on an open wedge `pstarPolarWedgePlane θ₁ θ₂ R`:**
for any continuous integrand `F : ℂ → ℝ` and Gauss-form coefficient metric `b`,
```
∫ z in pstarPolarWedgePlane θ₁ θ₂ R, F z * metricCartesianAreaDensity b z =
  ∫ r in 0..R, ∫ θ in θ₁..θ₂, F (polarCartesian (r, θ)) * signedPolarDensity b (r, θ).
``` -/
theorem pstar_wedge_integral_polar
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v, b z u v = b z v u)
    (gauss : ∀ z v, b z z v = inner ℝ z v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {F : ℂ → ℝ} (continuousF : Continuous F)
    {θ₁ θ₂ R : ℝ} (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) (hR : 0 ≤ R) :
    (∫ z in pstarPolarWedgePlane θ₁ θ₂ R, F z * metricCartesianAreaDensity b z) =
      ∫ r in (0 : ℝ)..R, ∫ θ in θ₁..θ₂,
        F (polarCartesian (polarParameterCLM (r, θ))) *
          signedPolarDensity b (polarParameterCLM (r, θ)) := by
  set W : Set ℂ := pstarPolarWedgePlane θ₁ θ₂ R with hW_def
  have hW_meas : MeasurableSet W := pstarPolarWedgePlane_measurableSet hθlt hθ2pi
  have hW_sub : W ⊆ ball (0 : ℂ) R := pstarPolarWedgePlane_subset_ball θ₁ θ₂ R
  set G : ℂ → ℝ := fun z => F z * metricCartesianAreaDensity b z with hG_def
  have hG_cont : Continuous G := continuousF.mul (metricCartesianAreaDensity_continuous continuousB)
  have hG_int_ball : IntegrableOn G (ball (0 : ℂ) R) :=
    (hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      ball_subset_closedBall
  have hInd_int : IntegrableOn (W.indicator G) (ball (0 : ℂ) R) :=
    hG_int_ball.indicator hW_meas
  have hstep1 : ∫ z in W, G z = ∫ z in ball (0 : ℂ) R, W.indicator G z := by
    rw [integral_indicator hW_meas, Measure.restrict_restrict_of_subset hW_sub]
  rw [hstep1, DifferentialGeometry.Analysis.integral_ball_zero_eq_integral_circle hInd_int,
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  set θ_mid : ℝ := (θ₁ + θ₂) / 2 with hmid_def
  let g_ang : ℝ → ℝ := fun θ => W.indicator G (circleMap 0 r θ)
  have hper : Function.Periodic g_ang (2 * Real.pi) := by
    intro θ
    change W.indicator G (circleMap 0 r (θ + 2 * Real.pi)) = W.indicator G (circleMap 0 r θ)
    rw [periodic_circleMap 0 r θ]
  have hshift := hper.intervalIntegral_add_eq (θ_mid - Real.pi) (-Real.pi)
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : θ_mid - Real.pi + 2 * Real.pi = θ_mid + Real.pi := by ring
  rw [h1, h2] at hshift
  have hIoo_eq : ∫ θ in Ioo (-Real.pi) Real.pi, g_ang θ =
      ∫ θ in (-Real.pi)..Real.pi, g_ang θ := by
    rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [hIoo_eq, ← hshift, intervalIntegral.integral_of_le (by linarith only [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  have hcongr_ind : ∫ θ in Ioo (θ_mid - Real.pi) (θ_mid + Real.pi), g_ang θ =
      ∫ θ in Ioo (θ_mid - Real.pi) (θ_mid + Real.pi),
        (Ioo θ₁ θ₂).indicator (fun θ => G (circleMap 0 r θ)) θ := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only [g_ang]
    by_cases hm : θ ∈ Ioo θ₁ θ₂
    · have hcm : circleMap 0 r θ ∈ W :=
        (pstarPolarWedgePlane_circleMap_iff hθlt hθ2pi hr hθ).mpr hm
      rw [Set.indicator_of_mem hcm, Set.indicator_of_mem hm]
    · have hcm : circleMap 0 r θ ∉ W := fun h =>
        hm ((pstarPolarWedgePlane_circleMap_iff hθlt hθ2pi hr hθ).mp h)
      rw [Set.indicator_of_notMem hcm, Set.indicator_of_notMem hm]
  have hsub_Ioo : Ioo θ₁ θ₂ ⊆ Ioo (θ_mid - Real.pi) (θ_mid + Real.pi) := by
    intro θ hθ
    exact ⟨by linarith only [hθ.1, hθ2pi, hmid_def], by linarith only [hθ.2, hθ2pi, hmid_def]⟩
  rw [hcongr_ind, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθlt.le,
    smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [hG_def]
  rw [signedPolarDensity_eq_radial_area symmetric gauss origin, polarCartesian_parameter_circle]
  simp only [polarParameterCLM_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  ring

/-! ## 2. `C^∞` Smooth Radial Stability Profile on `(r_in, t)` -/

/-- Universal gradient constant `C_rad := 2 * pstarSmoothTransBound + 2` for the smooth radial
stability profile. -/
def pstarPolarRadialGradConst : ℝ := 2 * pstarSmoothTransBound + 2

theorem pstarPolarRadialGradConst_pos : 0 < pstarPolarRadialGradConst := by
  unfold pstarPolarRadialGradConst; linarith only [pstarSmoothTransBound_pos]

/-- `C^∞` radial profile `φ(r) = ζ_in(r) * ζ_out(r) * (1 - r / t)²` supported in
`(r_in + s / 4, t - δ / 4)` and identically `(1 - r / t)²` on `[r_in + 3 s / 4, t - 3 δ / 4]`. -/
def pstarPolarRadialProfile (r_in s t δ r : ℝ) : ℝ :=
  Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) *
  Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) *
  (1 - r / t) ^ 2

theorem pstarPolarRadialProfile_smooth (r_in s t δ : ℝ) :
    ContDiff ℝ ∞ (pstarPolarRadialProfile r_in s t δ) := by
  unfold pstarPolarRadialProfile
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition ((t - δ / 4 - r) / (δ / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have h3 : ContDiff ℝ ∞ (fun r : ℝ => (1 - r / t) ^ 2) :=
    (contDiff_const.sub (contDiff_id.div_const t)).pow 2
  exact (h1.mul h2).mul h3

theorem pstarPolarRadialProfile_bounds {r_in s t δ r : ℝ} (ht : 0 < t)
    (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    0 ≤ pstarPolarRadialProfile r_in s t δ r ∧
      pstarPolarRadialProfile r_in s t δ r ≤ (1 - r / t) ^ 2 ∧
      pstarPolarRadialProfile r_in s t δ r ≤ 1 := by
  unfold pstarPolarRadialProfile
  have hz1 : 0 ≤ Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) ∧
      Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hz2 : 0 ≤ Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) ∧
      Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hq0 : 0 ≤ 1 - r / t := sub_nonneg.mpr ((div_le_one ht).mpr hrt)
  have hq1 : 1 - r / t ≤ 1 := by linarith only [div_nonneg hr0 ht.le]
  have hqsq1 : (1 - r / t) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
  have hprod_nn : 0 ≤ Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) *
      Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) := mul_nonneg hz1.1 hz2.1
  have hprod_le1 : Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) *
      Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) ≤ 1 := by nlinarith only [hz1.1, hz1.2, hz2.1, hz2.2]
  refine ⟨mul_nonneg hprod_nn (sq_nonneg _), ?_, ?_⟩
  · nlinarith only [hprod_le1, sq_nonneg (1 - r / t)]
  · nlinarith only [hprod_le1, hqsq1, sq_nonneg (1 - r / t)]

theorem pstarPolarRadialProfile_eq_zero_left {r_in s t δ r : ℝ} (hs : 0 < s)
    (hr : r ≤ r_in + s / 4) : pstarPolarRadialProfile r_in s t δ r = 0 := by
  unfold pstarPolarRadialProfile
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by positivity))]
  ring

theorem pstarPolarRadialProfile_eq_zero_right {r_in s t δ r : ℝ} (hδ : 0 < δ)
    (hr : t - δ / 4 ≤ r) : pstarPolarRadialProfile r_in s t δ r = 0 := by
  unfold pstarPolarRadialProfile
  have h2 : Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) (by positivity))
  rw [h2]; ring

theorem pstarPolarRadialProfile_eq_quad_mid {r_in s t δ r : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hlo : r_in + 3 * s / 4 ≤ r) (hhi : r ≤ t - 3 * δ / 4) :
    pstarPolarRadialProfile r_in s t δ r = (1 - r / t) ^ 2 := by
  unfold pstarPolarRadialProfile
  have h1 : 1 ≤ (r - (r_in + s / 4)) / (s / 2) := by
    rw [one_le_div (by positivity)]; linarith only [hlo]
  have h2 : 1 ≤ (t - δ / 4 - r) / (δ / 2) := by
    rw [one_le_div (by positivity)]; linarith only [hhi]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  ring

/-- Derivative bounds for `pstarPolarRadialProfile` on all 3 zones of `[0, t]`:
inner `[0, r_in + s]`, middle `(r_in + 3*s/4, t - 3*δ/4)`, and outer `[t - δ, t]`. -/
theorem pstarPolarRadialProfile_deriv_bounds {r_in s t δ : ℝ}
    (hrin : 0 < r_in) (hs : 0 < s) (ht : 4 * (r_in + s) ≤ t) (hδ0 : 0 < δ) (hδ : δ ≤ t / 4) :
    (∀ r ∈ Icc (0 : ℝ) (r_in + s),
      |deriv (pstarPolarRadialProfile r_in s t δ) r| ≤ pstarPolarRadialGradConst / s) ∧
    (∀ r ∈ Ioo (r_in + 3 * s / 4) (t - 3 * δ / 4),
      deriv (pstarPolarRadialProfile r_in s t δ) r = -(2 / t) * (1 - r / t)) ∧
    (∀ r ∈ Icc (t - δ) t,
      |deriv (pstarPolarRadialProfile r_in s t δ) r| ≤ pstarPolarRadialGradConst / t) := by
  have ht_pos : 0 < t := by linarith only [hrin, hs, ht]
  have hζ1_deriv : ∀ r, HasDerivAt (fun x => Real.smoothTransition ((x - (r_in + s / 4)) / (s / 2)))
      (deriv Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) * (s / 2)⁻¹) r := fun r => by
    have ha : HasDerivAt (fun x => (x - (r_in + s / 4)) / (s / 2)) ((s / 2)⁻¹) r := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id r).sub_const (r_in + s / 4)).div_const (s / 2)
    have htr := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      ((r - (r_in + s / 4)) / (s / 2))).hasDerivAt
    exact htr.comp r ha
  have hζ2_deriv : ∀ r, HasDerivAt (fun x => Real.smoothTransition ((t - δ / 4 - x) / (δ / 2)))
      (deriv Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) * (-(δ / 2)⁻¹)) r := fun r => by
    have ha : HasDerivAt (fun x => (t - δ / 4 - x) / (δ / 2)) (-(δ / 2)⁻¹) r := by
      have hsub : HasDerivAt (fun x => t - δ / 4 - x) (-1) r := (hasDerivAt_id r).const_sub (t - δ / 4)
      simpa [div_eq_mul_inv] using hsub.div_const (δ / 2)
    have htr := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      ((t - δ / 4 - r) / (δ / 2))).hasDerivAt
    exact htr.comp r ha
  have hq_deriv : ∀ r, HasDerivAt (fun x => (1 - x / t) ^ 2) (-(2 / t) * (1 - r / t)) r := fun r => by
    have h1 : HasDerivAt (fun x => 1 - x / t) (-(1 / t)) r := by
      simpa using ((hasDerivAt_id r).div_const t).const_sub 1
    have h2 := h1.pow 2
    convert h2 using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Zone 1: `r ∈ [0, r_in + s]` (`ζ_out = 1` on a neighborhood).
    intro r hr
    have hr_lt : r < t - 3 * δ / 4 := by linarith only [hr.2, ht, hδ, hrin, hs]
    have hev : pstarPolarRadialProfile r_in s t δ =ᶠ[𝓝 r]
        fun x => Real.smoothTransition ((x - (r_in + s / 4)) / (s / 2)) * (1 - x / t) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds hr_lt] with x hx
      have hx' : x < t - 3 * δ / 4 := hx
      unfold pstarPolarRadialProfile
      have h2 : 1 ≤ (t - δ / 4 - x) / (δ / 2) := by
        rw [one_le_div (by positivity)]; linarith only [hx']
      rw [Real.smoothTransition.one_of_one_le h2, mul_one]
    rw [hev.deriv_eq]
    have hd := (hζ1_deriv r).fun_mul (hq_deriv r)
    rw [hd.deriv]
    have hq0 : 0 ≤ 1 - r / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr (by linarith only [hr.2, ht, hrin, hs]))
    have hq1 : 1 - r / t ≤ 1 := by linarith only [div_nonneg hr.1 ht_pos.le]
    have hqsq1 : (1 - r / t) ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
    have htr_le : |deriv Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2))| ≤ pstarSmoothTransBound :=
      pstar_abs_deriv_smoothTransition_le _
    have hζ1_le : |Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2))| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have ht1 : |deriv Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) * (s / 2)⁻¹ * (1 - r / t) ^ 2| ≤
        (2 * pstarSmoothTransBound) / s := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < s / 2)),
        abs_of_nonneg (sq_nonneg (1 - r / t))]
      have hstep : |deriv Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2))| * (s / 2)⁻¹ * (1 - r / t) ^ 2 ≤
          pstarSmoothTransBound * (s / 2)⁻¹ * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right htr_le (by positivity)) hqsq1 (sq_nonneg _)
          (mul_nonneg pstarSmoothTransBound_pos.le (by positivity))
      refine hstep.trans_eq ?_; field_simp [hs.ne']
    have ht2 : |Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) * (-(2 / t) * (1 - r / t))| ≤
        2 / s := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / t), abs_of_nonneg hq0]
      have h2t : 2 / t ≤ 2 / s := div_le_div_of_nonneg_left (by norm_num) hs (by linarith only [hrin, hs, ht])
      have h2 : 2 / t * (1 - r / t) ≤ 2 / s :=
        (mul_le_of_le_one_right (by positivity) hq1).trans h2t
      have h3 : |Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2))| * (2 / t * (1 - r / t)) ≤
          1 * (2 / s) :=
        mul_le_mul hζ1_le h2 (mul_nonneg (by positivity) hq0) zero_le_one
      linarith only [h3]
    calc |deriv Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) * (s / 2)⁻¹ * (1 - r / t) ^ 2 +
            Real.smoothTransition ((r - (r_in + s / 4)) / (s / 2)) * (-(2 / t) * (1 - r / t))|
        ≤ _ := abs_add_le _ _
      _ ≤ (2 * pstarSmoothTransBound) / s + 2 / s := add_le_add ht1 ht2
      _ = pstarPolarRadialGradConst / s := by unfold pstarPolarRadialGradConst; ring
  · -- Zone 2: `r ∈ (r_in + 3*s/4, t - 3*δ/4)`.
    intro r hr
    have hev : pstarPolarRadialProfile r_in s t δ =ᶠ[𝓝 r] fun x => (1 - x / t) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      exact pstarPolarRadialProfile_eq_quad_mid hs hδ0 hx.1.le hx.2.le
    rw [hev.deriv_eq, (hq_deriv r).deriv]
  · -- Zone 3: `r ∈ [t - δ, t]` (`ζ_in = 1` on a neighborhood, and `1 - r/t ≤ δ/t` cancels `1/δ`!).
    intro r hr
    have hr_gt : r_in + 3 * s / 4 < r := by linarith only [hr.1, ht, hδ, hrin, hs]
    have hev : pstarPolarRadialProfile r_in s t δ =ᶠ[𝓝 r]
        fun x => Real.smoothTransition ((t - δ / 4 - x) / (δ / 2)) * (1 - x / t) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_gt] with x hx
      have hx' : r_in + 3 * s / 4 < x := hx
      unfold pstarPolarRadialProfile
      have h1 : 1 ≤ (x - (r_in + s / 4)) / (s / 2) := by
        rw [one_le_div (by positivity)]; linarith only [hx']
      rw [Real.smoothTransition.one_of_one_le h1, one_mul]
    rw [hev.deriv_eq]
    have hd := (hζ2_deriv r).fun_mul (hq_deriv r)
    rw [hd.deriv]
    have hq0 : 0 ≤ 1 - r / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hr.2)
    have hq_δ : 1 - r / t ≤ δ / t := by
      rw [show 1 - r / t = (t - r) / t by field_simp [ht_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith only [hr.1]) ht_pos.le
    have hδt : δ / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith only [hδ, ht_pos])
    have hq1 : 1 - r / t ≤ 1 := hq_δ.trans hδt
    have htr_le : |deriv Real.smoothTransition ((t - δ / 4 - r) / (δ / 2))| ≤ pstarSmoothTransBound :=
      pstar_abs_deriv_smoothTransition_le _
    have hζ2_le : |Real.smoothTransition ((t - δ / 4 - r) / (δ / 2))| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have ht1 : |deriv Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) * (-(δ / 2)⁻¹) * (1 - r / t) ^ 2| ≤
        (2 * pstarSmoothTransBound) / t := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < δ / 2)),
        abs_of_nonneg (sq_nonneg (1 - r / t))]
      have hsq : (1 - r / t) ^ 2 ≤ (δ / t) ^ 2 := pow_le_pow_left₀ hq0 hq_δ 2
      have hstep : |deriv Real.smoothTransition ((t - δ / 4 - r) / (δ / 2))| * (δ / 2)⁻¹ * (1 - r / t) ^ 2 ≤
          pstarSmoothTransBound * (δ / 2)⁻¹ * (δ / t) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right htr_le (by positivity)) hsq (sq_nonneg _)
          (mul_nonneg pstarSmoothTransBound_pos.le (by positivity))
      have hsimp : pstarSmoothTransBound * (δ / 2)⁻¹ * (δ / t) ^ 2 =
          (2 * pstarSmoothTransBound / t) * (δ / t) := by field_simp [hδ0.ne', ht_pos.ne']
      rw [hsimp] at hstep
      have hnn : 0 ≤ 2 * pstarSmoothTransBound / t := by positivity [pstarSmoothTransBound_pos]
      have hfin : (2 * pstarSmoothTransBound / t) * (δ / t) ≤ 2 * pstarSmoothTransBound / t := by
        nlinarith only [hδt, hnn]
      exact hstep.trans hfin
    have ht2 : |Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) * (-(2 / t) * (1 - r / t))| ≤ 2 / t := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / t), abs_of_nonneg hq0]
      have hstep : |Real.smoothTransition ((t - δ / 4 - r) / (δ / 2))| * (2 / t * (1 - r / t)) ≤
          1 * (2 / t * 1) :=
        mul_le_mul hζ2_le (mul_le_mul_of_nonneg_left hq1 (by positivity))
          (mul_nonneg (by positivity) hq0) zero_le_one
      linarith only [hstep]
    calc |deriv Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) * (-(δ / 2)⁻¹) * (1 - r / t) ^ 2 +
            Real.smoothTransition ((t - δ / 4 - r) / (δ / 2)) * (-(2 / t) * (1 - r / t))|
        ≤ _ := abs_add_le _ _
      _ ≤ (2 * pstarSmoothTransBound) / t + 2 / t := add_le_add ht1 ht2
      _ = pstarPolarRadialGradConst / t := by unfold pstarPolarRadialGradConst; ring

/-! ## 3. Surface Polar Wedge, `C^∞` Radial Cutoff on `(M, g)`, and Chart Integrals -/

section SurfacePolarWedge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

private local instance pstarPolarMeasurableSpace : MeasurableSpace M := borel M
private local instance pstarPolarBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The open geodesic polar wedge of radius `R` and angular span `(θ₁, θ₂)` centered at `y₀`
on `(M, g)`. -/
def pstarPolarWedge (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M) (θ₁ θ₂ R : ℝ) : Set M :=
  framedExpMap g y₀ '' pstarPolarWedgePlane θ₁ θ₂ R

/-- `C^∞` radial cutoff on `(M, g)` pulled back through a normal-ball chart `Φ`. -/
def pstarPolarRadialCutoff (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (r_in s t δ : ℝ) (q : M) : ℝ :=
  if q ∈ Φ.target then pstarPolarRadialProfile r_in s t δ ‖Φ.symm q‖ else 0

/-- Exact differential of `w ↦ pstarPolarRadialProfile r_in s t δ ‖w‖` at every `w ∈ ℂ`. -/
private theorem pstarPolarRadialProfile_norm_hasFDerivAt {r_in s t δ : ℝ}
    (hrin : 0 < r_in) (hs : 0 < s) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) w ∧
      HasFDerivAt (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖)
        ((if w = 0 then (0 : ℝ) else deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖ / ‖w‖) •
          innerSL ℝ w) w := by
  by_cases hw : w = 0
  · subst hw
    have hev : (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < r_in + s / 4 by linarith only [hrin, hs])]
        with z hz
      exact pstarPolarRadialProfile_eq_zero_left hs (mem_ball_zero_iff.mp hz).le
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
    simp only [↓reduceIte, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  · have hnorm_sm : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) w := contDiffAt_norm ℝ hw
    have hsm : ContDiffAt ℝ ∞ (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) w :=
      ((pstarPolarRadialProfile_smooth r_in s t δ).contDiffAt).comp w hnorm_sm
    have hnormSq : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hrem : (fun h : ℂ => ‖w + h‖ ^ 2 - ‖w‖ ^ 2 - ((2 : ℝ) • innerSL ℝ w) h) =
          fun h : ℂ => ‖h‖ ^ 2 := by
        funext h; rw [norm_add_sq_real]
        simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      rw [hrem, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖w‖)) (‖w‖ ^ 2) := by
      have h1 := Real.hasDerivAt_sqrt (pow_pos hnw_pos 2).ne'
      rwa [Real.sqrt_sq hnw_pos.le] at h1
    have hnorm_fd : HasFDerivAt (fun z : ℂ => ‖z‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
      have hcomp := hsqrt.comp_hasFDerivAt w hnormSq
      have heq : (Real.sqrt ∘ fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => ‖z‖ :=
        funext fun z => Real.sqrt_sq (norm_nonneg z)
      rw [heq] at hcomp
      convert hcomp using 1
      rw [smul_smul]; congr 1; field_simp [hnw_pos.ne']
    have hφ_d : HasDerivAt (pstarPolarRadialProfile r_in s t δ)
        (deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖) ‖w‖ :=
      ((pstarPolarRadialProfile_smooth r_in s t δ).differentiable (by simp) ‖w‖).hasDerivAt
    have hcomp := hφ_d.comp_hasFDerivAt w hnorm_fd
    refine ⟨hsm, ?_⟩
    simp only [hw, ↓reduceIte]
    have hfn : (pstarPolarRadialProfile r_in s t δ ∘ fun z : ℂ => ‖z‖) =
        fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖ := rfl
    rw [hfn] at hcomp
    convert hcomp using 1
    rw [smul_smul, div_eq_mul_inv]

omit [SigmaCompactSpace M] in
/-- Properties of `pstarPolarRadialCutoff` on a normal ball `ℬ_{3 t}(y₀)`:
smoothness `C^∞`, bounds `0 ≤ φ_M ≤ 1`, support strictly inside `{r_in < d(y₀, ·) < t}`,
compact support, and exact Gauss-lemma gradient `normGradSqFun g φ_M (Φ w) = (deriv φ ‖w‖)²`. -/
private theorem pstar_polar_radial_cutoff_properties
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M) {r_in s t δ : ℝ}
    (hrin : 0 < r_in) (hs : 0 < s) (ht : 4 * (r_in + s) ≤ t) (hδ0 : 0 < δ) (hδ : δ ≤ t / 4)
    (compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * t)})
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * t), normalFrame g y₀ z ∈ expDomain g y₀)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦcoe : (Φ : ℂ → M) = framedExpMap g y₀)
    (hΦsrc : Φ.source = ball (0 : ℂ) (3 * t))
    (hΦtgt : Φ.target = {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (3 * t)})
    (hΦdist : ∀ w ∈ ball (0 : ℂ) (3 * t), riemannianEDistOf g y₀ (Φ w) = ENNReal.ofReal ‖w‖) :
    let φ_M := pstarPolarRadialCutoff Φ r_in s t δ
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ_M ∧
    (∀ q, 0 ≤ φ_M q ∧ φ_M q ≤ 1) ∧
    tsupport φ_M ⊆ {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
      riemannianEDistOf g y₀ q < ENNReal.ofReal t} ∧
    HasCompactSupport φ_M ∧
    (∀ w ∈ ball (0 : ℂ) (3 * t),
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M (Φ w) =
        (deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖) ^ 2) := by
  intro φ_M
  have ht_pos : 0 < t := by linarith only [hrin, hs, ht]
  have hOpenFar : IsOpen {q : M | ENNReal.ofReal (t - δ / 4) < riemannianEDistOf g y₀ q} := by
    have hcompl : {q : M | ENNReal.ofReal (t - δ / 4) < riemannianEDistOf g y₀ q} =
        {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (t - δ / 4)}ᶜ := by
      ext q; simp [not_le]
    rw [hcompl]
    exact (intrinsic_surface_closed_ball_isClosed g y₀ (by linarith only [hδ, ht_pos])).isOpen_compl
  have hOpenNear : IsOpen {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s / 4)} := by
    have himg : Φ '' ball (0 : ℂ) (r_in + s / 4) =
        {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s / 4)} := by
      ext q; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw3 : w ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [hrin, hs, ht]) hw
        change riemannianEDistOf g y₀ (Φ w) < ENNReal.ofReal (r_in + s / 4)
        rw [hΦdist w hw3]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mpr (mem_ball_zero_iff.mp hw)
      · intro hq
        have hq' : riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s / 4) := hq
        have htgt : q ∈ Φ.target := by
          rw [hΦtgt]
          exact hq'.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrin, hs, ht]))
        have hwsrc : Φ.symm q ∈ ball (0 : ℂ) (3 * t) := hΦsrc ▸ Φ.map_target htgt
        have hΦw : Φ (Φ.symm q) = q := Φ.toPartialEquiv.right_inv htgt
        have hdw : riemannianEDistOf g y₀ q = ENNReal.ofReal ‖Φ.symm q‖ := by
          have h1 := hΦdist (Φ.symm q) hwsrc; rwa [hΦw] at h1
        rw [hdw] at hq'
        exact ⟨Φ.symm q, mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mp hq'), hΦw⟩
    rw [← himg]
    have hsub : (⟨ball (0 : ℂ) (r_in + s / 4), isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆ Φ.source := by
      rw [hΦsrc]; exact ball_subset_ball (by linarith only [hrin, hs, ht])
    exact image_opens_isOpen Φ hsub
  have heq0_far : ∀ q, ENNReal.ofReal (t - δ / 4) < riemannianEDistOf g y₀ q → φ_M q = 0 := by
    intro q hq
    dsimp only [φ_M, pstarPolarRadialCutoff]
    split_ifs with htgt
    · have hwsrc : Φ.symm q ∈ ball (0 : ℂ) (3 * t) := hΦsrc ▸ Φ.map_target htgt
      have hΦw : Φ (Φ.symm q) = q := Φ.toPartialEquiv.right_inv htgt
      have hdw : riemannianEDistOf g y₀ q = ENNReal.ofReal ‖Φ.symm q‖ := by
        have h1 := hΦdist (Φ.symm q) hwsrc
        rwa [hΦw] at h1
      rw [hdw] at hq
      have hge : t - δ / 4 ≤ ‖Φ.symm q‖ :=
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith only [hδ, ht_pos])).mp hq).le
      exact pstarPolarRadialProfile_eq_zero_right hδ0 hge
    · rfl
  have heq0_near : ∀ q, riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s / 4) → φ_M q = 0 := by
    intro q hq
    have htgt : q ∈ Φ.target := by
      rw [hΦtgt]
      exact hq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrin, hs, ht]))
    dsimp only [φ_M, pstarPolarRadialCutoff]
    simp only [htgt, ↓reduceIte]
    have hwsrc : Φ.symm q ∈ ball (0 : ℂ) (3 * t) := hΦsrc ▸ Φ.map_target htgt
    have hΦw : Φ (Φ.symm q) = q := Φ.toPartialEquiv.right_inv htgt
    have hdw : riemannianEDistOf g y₀ q = ENNReal.ofReal ‖Φ.symm q‖ := by
      have h1 := hΦdist (Φ.symm q) hwsrc
      rwa [hΦw] at h1
    rw [hdw] at hq
    have hle : ‖Φ.symm q‖ ≤ r_in + s / 4 :=
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mp hq).le
    exact pstarPolarRadialProfile_eq_zero_left hs hle
  have hsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ_M := by
    intro q
    by_cases htgt : q ∈ Φ.target
    · have hev : φ_M =ᶠ[𝓝 q] (fun w : ℂ => pstarPolarRadialProfile r_in s t δ ‖w‖) ∘ Φ.symm := by
        filter_upwards [Φ.open_target.mem_nhds htgt] with x hx
        dsimp only [φ_M, pstarPolarRadialCutoff, Function.comp_apply]; simp only [hx, ↓reduceIte]
      have hinv := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)
      have hrad := (pstarPolarRadialProfile_norm_hasFDerivAt (t := t) (δ := δ) hrin hs (Φ.symm q)).1.contMDiffAt
      exact ((hrad.comp q hinv).congr_of_eventuallyEq hev).contMDiffWithinAt
    · rw [hΦtgt] at htgt
      have hfar : ENNReal.ofReal (t - δ / 4) < riemannianEDistOf g y₀ q :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hδ0, ht_pos]))
          (not_lt.mp htgt)
      have hev : φ_M =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0_far x hx
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hbounds : ∀ q, 0 ≤ φ_M q ∧ φ_M q ≤ 1 := by
    intro q
    dsimp only [φ_M, pstarPolarRadialCutoff]
    split_ifs with htgt
    · by_cases hlt : ‖Φ.symm q‖ ≤ t
      · have hb := pstarPolarRadialProfile_bounds (r_in := r_in) (s := s) (δ := δ)
          ht_pos (norm_nonneg _) hlt
        exact ⟨hb.1, hb.2.2⟩
      · have hgt : t < ‖Φ.symm q‖ := not_le.mp hlt
        have h0 := pstarPolarRadialProfile_eq_zero_right (r_in := r_in) (s := s) (t := t) (δ := δ)
          (r := ‖Φ.symm q‖) hδ0 (by linarith only [hgt, hδ0])
        rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have htsupp : tsupport φ_M ⊆ {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
      riemannianEDistOf g y₀ q < ENNReal.ofReal t} := by
    intro q hqt
    constructor
    · by_contra hle
      have hnear : riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s / 4) :=
        lt_of_le_of_lt (not_lt.mp hle)
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mpr (by linarith only [hs]))
      have hev : φ_M =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenNear.mem_nhds hnear) fun x hx => heq0_near x hx
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hqt
    · by_contra hge
      have hfar : ENNReal.ofReal (t - δ / 4) < riemannianEDistOf g y₀ q :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by linarith only [hδ0]))
          (not_lt.mp hge)
      have hev : φ_M =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0_far x hx
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hqt
  have hcomp : HasCompactSupport φ_M := by
    refine compact.of_isClosed_subset (isClosed_tsupport φ_M) (fun q hq => ?_)
    have hlt := (htsupp hq).2
    exact hlt.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht_pos]))
  have hgrad : ∀ w ∈ ball (0 : ℂ) (3 * t),
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M (Φ w) =
        (deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖) ^ 2 := by
    intro w hw
    have hwsrc : w ∈ Φ.source := hΦsrc.symm ▸ hw
    have htgt : Φ w ∈ Φ.target := Φ.map_source hwsrc
    have hdomW : normalFrame g y₀ w ∈ expDomain g y₀ := domain w hw
    have hsymm_w : Φ.symm (Φ w) = w := Φ.toPartialEquiv.left_inv hwsrc
    have hmdΦ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hwsrc)).mdifferentiableAt (by simp)
    have hmdSymm : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).mdifferentiableAt (by simp)
    set c : ℝ := if w = 0 then (0 : ℝ) else deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖ / ‖w‖
      with hc_def
    have hfc : HasFDerivAt (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) (c • innerSL ℝ w) w :=
      (pstarPolarRadialProfile_norm_hasFDerivAt hrin hs w).2
    let v₀ : TangentSpace 𝓘(ℝ,ℂ) (Φ w) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w (c • w)
    have hcomp_id : (Φ : ℂ → M) ∘ Φ.symm =ᶠ[𝓝 (Φ w)] id := by
      filter_upwards [Φ.open_target.mem_nhds htgt] with x hx
      exact Φ.toPartialEquiv.right_inv hx
    have hmf_inv : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φ w),
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v) = v := by
      intro v
      have hmdΦ' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) (Φ.symm (Φ w)) := hsymm_w.symm ▸ hmdΦ
      have hc := mfderiv_comp (Φ w) hmdΦ' hmdSymm
      have hid := hcomp_id.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
      rw [mfderiv_id, ContinuousLinearMap.comp_id] at hid
      have hv : ((tangentSpaceCast 𝓘(ℝ,ℂ) (Φ w) (Φ (Φ.symm (Φ w))) :
          TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ (Φ.symm (Φ w)))) v) =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) (Φ.symm (Φ w))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v) :=
        congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ]
            TangentSpace 𝓘(ℝ,ℂ) (((Φ : ℂ → M) ∘ Φ.symm) (Φ w)) => L v) (hid.symm.trans hc)
      have hmain : ∀ (z' : ℂ) (_ : z' = w) (u : ℂ),
          (tangentSpaceCast 𝓘(ℝ,ℂ) (Φ w) (Φ z') :
            TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ z')) v =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) z' u →
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w u = v := by
        rintro z' rfl u h; exact h.symm
      exact hmain (Φ.symm (Φ w)) hsymm_w (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v) hv
    have hpair : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φ w),
        g.inner (Φ w) v₀ v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) φ_M (Φ w) v := by
      intro v
      set u : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v with hu_def
      have hv_eq : v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w u := (hmf_inv v).symm
      have hinner_eq : g.inner (Φ w) v₀ v = c * ⟪w, u⟫ := by
        rw [hv_eq]; dsimp only [v₀]; rw [hΦcoe]
        have hg : hadamardMetricCoefficients g y₀ w w u = ⟪w, u⟫ :=
          gauss_lemma_framedExpMap g y₀ u hdomW
        change hadamardMetricCoefficients g y₀ w (c • w) u = c * ⟪w, u⟫
        rw [map_smul, _root_.smul_apply, smul_eq_mul, hg]
      rw [hinner_eq]
      have hev : φ_M =ᶠ[𝓝 (Φ w)] (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) ∘ Φ.symm := by
        filter_upwards [Φ.open_target.mem_nhds htgt] with x hx
        dsimp only [φ_M, pstarPolarRadialCutoff, Function.comp_apply]; simp only [hx, ↓reduceIte]
      have hmdR : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)
          (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) (Φ.symm (Φ w)) :=
        hsymm_w.symm ▸ hfc.differentiableAt.mdifferentiableAt
      have hchain := mfderiv_comp (Φ w) hmdR hmdSymm
      have hstep : ∀ (z' : ℂ) (_ : z' = w),
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) z' u : ℝ) =
            fderiv ℝ (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) w u := by
        rintro z' rfl; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) mfderiv_eq_fderiv
      have hderiv_val : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)
          ((fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) ∘ Φ.symm) (Φ w) v : ℝ) = c * ⟪w, u⟫ := by
        have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ]
            TangentSpace 𝓘(ℝ,ℝ) (((fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) ∘ Φ.symm) (Φ w)) =>
              (L v : ℝ)) hchain
        have h2 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖)
            (Φ.symm (Φ w)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v) : ℝ) =
            fderiv ℝ (fun z : ℂ => pstarPolarRadialProfile r_in s t δ ‖z‖) w u := by
          rw [← hu_def]; exact hstep (Φ.symm (Φ w)) hsymm_w
        refine h1.trans (h2.trans ?_)
        rw [hfc.fderiv]; simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; rfl
      exact hderiv_val.symm.trans (by
        rw [hev.mfderiv_eq, hev.eq_of_nhds, ContinuousLinearMap.comp_apply]; rfl)
    have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g φ_M (Φ w) = v₀ := pstar_gradFun_eq_of_inner g hpair
    rw [normGradSqFun_def, hgf]
    have hself : g.inner (Φ w) v₀ v₀ = (c * ‖w‖) ^ 2 := by
      dsimp only [v₀]; rw [hΦcoe]
      change hadamardMetricCoefficients g y₀ w (c • w) (c • w) = (c * ‖w‖) ^ 2
      have hg : hadamardMetricCoefficients g y₀ w w w = ⟪w, w⟫ :=
        gauss_lemma_framedExpMap g y₀ w hdomW
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, hg, real_inner_self_eq_norm_sq]; ring
    rw [hself]
    by_cases hw0 : w = 0
    · subst hw0
      have hd0 : deriv (pstarPolarRadialProfile r_in s t δ) 0 = 0 := by
        have hev : pstarPolarRadialProfile r_in s t δ =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < r_in + s / 4 by linarith only [hrin, hs])]
            with x hx
          exact pstarPolarRadialProfile_eq_zero_left hs hx.le
        rw [hev.deriv_eq, deriv_const]
      simp [hc_def, hd0]
    · simp only [hc_def, hw0, ↓reduceIte, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  exact ⟨hsm, hbounds, htsupp, hcomp, hgrad⟩

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] in
/-- Exact set integral over any measurable subset `A ⊆ ball (0 : ℂ) R` in a normal-ball chart
`Φ` (`ball (0 : ℂ) (3 * R) ⊆ Φ.source`, `Φ = framedExpMap g y₀`). -/
theorem pstar_polar_chart_setIntegral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦcoe : (Φ : ℂ → M) = framedExpMap g y₀)
    {R : ℝ} (hR : 0 < R) (hsrc : ball (0 : ℂ) (3 * R) ⊆ Φ.source)
    (f : M → ℝ) {A : Set ℂ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ ball (0 : ℂ) R) :
    (∫ p in Φ '' A, f p ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ z in A, metricCartesianAreaDensity (hadamardMetricCoefficients g y₀) z * f (Φ z) := by
  obtain ⟨h, hcoeff⟩ := exists_ball_chart_metric_extension g Φ hR hsrc
  let Uball : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  have hwithin : (Uball : Set ℂ) ⊆ Φ.source := (ball_subset_ball (by linarith only [hR])).trans hsrc
  have hsame : ∀ (q : Uball) (v w : ℂ), h.inner (q : ℂ) v w =
      g.inner (Φ q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q : ℂ) v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q : ℂ) w) :=
    fun q v w => congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B v w)
      (hcoeff q (ball_subset_closedBall q.property))
  rw [partialChart_planar_setIntegral g Φ hwithin h hsame f hA_meas hA_sub]
  apply setIntegral_congr_fun hA_meas
  intro z hz
  have hdens : metricCartesianAreaDensity (planarMetricCoefficients h) z =
      metricCartesianAreaDensity (hadamardMetricCoefficients g y₀) z := by
    have hpb : pullbackMetricCoefficients g (Φ : ℂ → M) = hadamardMetricCoefficients g y₀ := by
      rw [hΦcoe]; rfl
    have hcz : planarMetricCoefficients h z = hadamardMetricCoefficients g y₀ z :=
      (hcoeff z (ball_subset_closedBall (hA_sub hz))).trans (congrFun hpb z)
    unfold metricCartesianAreaDensity; rw [hcz]
  dsimp only
  rw [hdens]

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] in
/-- Exact Gaussian curvature evaluation in a normal-ball chart `Φ = framedExpMap g y₀`. -/
private theorem pstar_polar_chart_gaussianCurvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦcoe : (Φ : ℂ → M) = framedExpMap g y₀)
    {R : ℝ} (hR : 0 < R) (hsrc : ball (0 : ℂ) (3 * R) ⊆ Φ.source)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    surfaceGaussianCurvature g (Φ z) =
      coefficientSectional (hadamardMetricCoefficients g y₀) z 1 I := by
  have hz3 : z ∈ Φ.source := hsrc (ball_subset_ball (by linarith only [hR]) hz)
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
    ⟨Φ, hz3, fun _ _ => rfl⟩
  rw [← local_diffeomorph_gaussian_curvature g hloc]
  have hpb : pullbackMetricCoefficients g (Φ : ℂ → M) = hadamardMetricCoefficients g y₀ := by
    rw [hΦcoe]; rfl
  rw [hpb]

/-! ## 4. Polar Wedge Helpers & Main Stability-to-Area Theorem -/

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] in
/-- Exact Riemannian volume of a polar wedge `W_R` (`0 ≤ R ≤ t`) as `ENNReal.ofReal (∫_0^R ℓ)`. -/
private theorem pstar_polar_wedge_measure_eq_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M)
    {θ₁ θ₂ t : ℝ} (R : ℝ)
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦ3coe : (Φ3 : ℂ → M) = framedExpMap g y₀)
    (hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t))
    (hΦ3dist : ∀ w ∈ ball (0 : ℂ) (3 * t), riemannianEDistOf g y₀ (Φ3 w) = ENNReal.ofReal ‖w‖)
    {c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothC : ContDiff ℝ ∞ c) (symmC : ∀ z u v, c z u v = c z v u)
    (gaussC : ∀ z v, c z z v = inner ℝ z v) (originC : ∀ u v, c 0 u v = inner ℝ u v)
    (hc_eq_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c z = hadamardMetricCoefficients g y₀ z)
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (ht_pos : 0 < t) (hR0 : 0 ≤ R) (hRt : R ≤ t)
    (hB3_compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal t}) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g (pstarPolarWedge g y₀ θ₁ θ₂ R) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..R, almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂ r) := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have hWR_eq : pstarPolarWedge g y₀ θ₁ θ₂ R = Φ3 '' pstarPolarWedgePlane θ₁ θ₂ R := by
    unfold pstarPolarWedge; rw [hΦ3coe]
  have hWR_sub : pstarPolarWedge g y₀ θ₁ θ₂ R ⊆ {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal t} := by
    rw [hWR_eq]
    rintro q ⟨w, hw, rfl⟩
    have hwt : w ∈ ball (0 : ℂ) t := ball_subset_ball hRt (pstarPolarWedgePlane_subset_ball θ₁ θ₂ R hw)
    change riemannianEDistOf g y₀ (Φ3 w) ≤ ENNReal.ofReal t
    rw [hΦ3dist w (ball_subset_ball (by linarith only [ht_pos]) hwt)]
    exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hwt).le
  have hfin_W : μ (pstarPolarWedge g y₀ θ₁ θ₂ R) ≠ ⊤ :=
    ne_top_of_le_ne_top ((measure_mono hWR_sub).trans_lt hB3_compact.measure_lt_top).ne le_rfl
  have h1 : ∫ _q in pstarPolarWedge g y₀ θ₁ θ₂ R, (1 : ℝ) ∂μ =
      (μ (pstarPolarWedge g y₀ θ₁ θ₂ R)).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  have h2 : ∫ _q in pstarPolarWedge g y₀ θ₁ θ₂ R, (1 : ℝ) ∂μ =
      ∫ r in (0 : ℝ)..R, almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂ r := by
    rw [hWR_eq, pstar_polar_chart_setIntegral g y₀ Φ3 hΦ3coe ht_pos (by rw [hΦ3src]) _
      (pstarPolarWedgePlane_measurableSet hθlt hθ2pi)
      ((pstarPolarWedgePlane_subset_ball θ₁ θ₂ R).trans (ball_subset_ball hRt))]
    have hc1 : ∫ z in pstarPolarWedgePlane θ₁ θ₂ R,
          metricCartesianAreaDensity (hadamardMetricCoefficients g y₀) z * 1 =
        ∫ z in pstarPolarWedgePlane θ₁ θ₂ R, (1 : ℝ) * metricCartesianAreaDensity c z := by
      apply setIntegral_congr_fun (pstarPolarWedgePlane_measurableSet hθlt hθ2pi)
      intro z hz
      have hz2t : z ∈ ball (0 : ℂ) (2 * t) :=
        ball_subset_ball (by linarith only [hRt, ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hz)
      dsimp only; unfold metricCartesianAreaDensity; rw [hc_eq_b z hz2t]; ring
    rw [hc1, pstar_wedge_integral_polar smoothC.continuous symmC gaussC originC continuous_const
      hθlt hθ2pi hR0]
    apply intervalIntegral.integral_congr; intro r _; simp [almostFlatLevelLength]
  rw [← ENNReal.ofReal_toReal hfin_W, ← h1, h2]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Step 6 helper: lower bound on `∫_M (-K) f²` via `∫_0^t (1 - r/t)^4 p(r) dr` minus the 4
cutoff-error pieces (`K_in`, `1/2`, `K_χ`, `K_ψ`). -/
private theorem pstar_polar_wedge_curv_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M)
    {θ₁ θ₂ r_in s t δ M_p K_in K_ψ K_χ : ℝ}
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (hrin : 0 < r_in) (hs : 0 < s) (ht : 4 * (r_in + s) ≤ t)
    (hδ_pos : 0 < δ) (hδ_le_t4 : δ ≤ t / 4)
    (hMp_pos : 0 < M_p) (hδ_Mp : δ * M_p ≤ 1 / 2)
    (hKin_nn : 0 ≤ K_in) (hKψ_nn : 0 ≤ K_ψ) (hKχ_nn : 0 ≤ K_χ)
    (hK_nn : ∀ q : M, 0 ≤ -surfaceGaussianCurvature g q)
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦ3coe : (Φ3 : ℂ → M) = framedExpMap g y₀)
    (hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t))
    (hΦ3tgt : Φ3.target = {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (3 * t)})
    (hΦ3dist : ∀ w ∈ ball (0 : ℂ) (3 * t), riemannianEDistOf g y₀ (Φ3 w) = ENNReal.ofReal ‖w‖)
    {c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothC : ContDiff ℝ ∞ c) (symmC : ∀ z u v, c z u v = c z v u)
    (posC : ∀ z v, v ≠ 0 → 0 < c z v v)
    (gaussC : ∀ z v, c z z v = inner ℝ z v) (originC : ∀ u v, c 0 u v = inner ℝ u v)
    (hc_eq_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c z = hadamardMetricCoefficients g y₀ z)
    (hc_germ_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c =ᶠ[𝓝 z] hadamardMetricCoefficients g y₀)
    {p : ℝ → ℝ} (hcp : Continuous p) (hp_le_M : ∀ r ∈ Icc (0 : ℝ) t, |p r| ≤ M_p)
    (hp_eq : ∀ r, 0 < r → p r = ∫ θ in θ₁..θ₂,
      (-coefficientSectional c (polarCartesian (polarParameterCLM (r, θ))) 1 I) *
        signedPolarDensity c (polarParameterCLM (r, θ)))
    (hB3_compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal t})
    (hSin_open : IsOpen {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)})
    {T_open : Set M} (openT : IsOpen T_open)
    {ψ χ : M → ℝ}
    (hψ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ) (hψ_bd : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1)
    (hψ_curv : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_ψ)
    (hχ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ) (hχ_bd : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (hχ_supp : {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
        riemannianEDistOf g y₀ q < ENNReal.ofReal t} ∩ tsupport χ ⊆
      pstarPolarWedge g y₀ θ₁ θ₂ t ∩ T_open)
    (hχ_curv : ∫⁻ q in {q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t |
        ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧ χ q < 1},
      ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_χ)
    (hK_in : ∫⁻ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)},
      ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_in)
    (hKf2_int : Integrable (fun q => -surfaceGaussianCurvature g q *
      (pstarPolarRadialCutoff Φ3 r_in s t δ q * (ψ q * χ q)) ^ 2)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)) :
    ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 4 * p r ≤
      (∫ q, (-surfaceGaussianCurvature g q) *
        (pstarPolarRadialCutoff Φ3 r_in s t δ q * (ψ q * χ q)) ^ 2
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) +
        K_in + 1 / 2 + K_χ + K_ψ := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have ht_pos : 0 < t := by linarith only [hrin, hs, ht]
  let b := hadamardMetricCoefficients g y₀
  let φ_M := pstarPolarRadialCutoff Φ3 r_in s t δ
  let f : M → ℝ := fun q => φ_M q * (ψ q * χ q)
  have hWt_eq : pstarPolarWedge g y₀ θ₁ θ₂ t = Φ3 '' pstarPolarWedgePlane θ₁ θ₂ t := by
    unfold pstarPolarWedge; rw [hΦ3coe]
  have hWt_open : IsOpen (pstarPolarWedge g y₀ θ₁ θ₂ t) := by
    rw [hWt_eq]
    have hsub : pstarPolarWedgePlane θ₁ θ₂ t ⊆ Φ3.source :=
      (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t).trans
        (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos]))
    exact image_opens_isOpen Φ3 (U := ⟨pstarPolarWedgePlane θ₁ θ₂ t,
      pstarPolarWedgePlane_isOpen hθlt hθ2pi⟩) hsub
  have hWt_sub_Bt : pstarPolarWedge g y₀ θ₁ θ₂ t ⊆ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t} := by
    rw [hWt_eq]
    rintro q ⟨w, hw, rfl⟩
    have hwt : w ∈ ball (0 : ℂ) t := pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hw
    change riemannianEDistOf g y₀ (Φ3 w) < ENNReal.ofReal t
    rw [hΦ3dist w (ball_subset_ball (by linarith only [ht_pos]) hwt)]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (mem_ball_zero_iff.mp hwt)
  have hK_int_Bt : IntegrableOn (fun q => -surfaceGaussianCurvature g q)
      {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t} μ :=
    ((surfaceGaussianCurvature_continuous g).neg.continuousOn.integrableOn_compact
      hB3_compact).mono_set fun q hq => le_of_lt (show riemannianEDistOf g y₀ q < ENNReal.ofReal t from hq)
  set H : ℂ → ℝ := fun z =>
    (1 - ‖z‖ / t) ^ 4 * (-coefficientSectional c z 1 I) * metricCartesianAreaDensity c z with hH_def
  have hF_c : Continuous (fun z : ℂ => (1 - ‖z‖ / t) ^ 4 * (-coefficientSectional c z 1 I)) :=
    ((continuous_const.sub (continuous_norm.div_const t)).pow 4).mul
      (planar_coefficientSectional_continuous smoothC symmC posC).neg
  have hH_cont : Continuous H := hF_c.mul (metricCartesianAreaDensity_continuous smoothC.continuous)
  have hpol_R : ∀ R, 0 ≤ R → ∫ z in pstarPolarWedgePlane θ₁ θ₂ R, H z =
      ∫ r in (0 : ℝ)..R, (1 - r / t) ^ 4 * p r := by
    intro R hR0
    rw [pstar_wedge_integral_polar smoothC.continuous symmC gaussC originC hF_c hθlt hθ2pi hR0,
      intervalIntegral.integral_of_le hR0, intervalIntegral.integral_of_le hR0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [hp_eq r hr.1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ _
    dsimp only; rw [polarCartesian_parameter_norm hr.1.le]; ring
  have hchart_H : ∀ A : Set ℂ, MeasurableSet A → A ⊆ ball (0 : ℂ) t →
      ∫ q in Φ3 '' A, (-surfaceGaussianCurvature g q) * (1 - ‖Φ3.symm q‖ / t) ^ 4 ∂μ =
        ∫ z in A, H z := by
    intro A hAm hAs
    rw [pstar_polar_chart_setIntegral g y₀ Φ3 hΦ3coe ht_pos (by rw [hΦ3src]) _ hAm hAs]
    apply setIntegral_congr_fun hAm
    intro z hz
    have hzt : z ∈ ball (0 : ℂ) t := hAs hz
    have hz2t : z ∈ ball (0 : ℂ) (2 * t) := ball_subset_ball (by linarith only [ht_pos]) hzt
    have hz3t : z ∈ Φ3.source := by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos]) hzt
    have hleft : Φ3.symm (Φ3 z) = z := Φ3.toPartialEquiv.left_inv hz3t
    have hK_z : surfaceGaussianCurvature g (Φ3 z) = coefficientSectional c z 1 I := by
      rw [pstar_polar_chart_gaussianCurvature g y₀ Φ3 hΦ3coe ht_pos (by rw [hΦ3src]) hzt,
        coefficientSectional_germ (hc_germ_b z hz2t) 1 I]
    have hdens_z : metricCartesianAreaDensity c z = metricCartesianAreaDensity b z := by
      unfold metricCartesianAreaDensity; rw [hc_eq_b z hz2t]
    dsimp only; rw [hleft, hK_z, hH_def]; dsimp only; rw [hdens_z]; ring
  have hW_curv_eq : ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 4 * p r =
      ∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t,
        (-surfaceGaussianCurvature g q) * (1 - ‖Φ3.symm q‖ / t) ^ 4 ∂μ := by
    rw [← hpol_R t ht_pos.le, hWt_eq,
      hchart_H (pstarPolarWedgePlane θ₁ θ₂ t) (pstarPolarWedgePlane_measurableSet hθlt hθ2pi)
        (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t)]
  have hlint_to_int : ∀ (S : Set M) (B : ℝ), 0 ≤ B → S ⊆ {q | riemannianEDistOf g y₀ q < ENNReal.ofReal t} →
      ∫⁻ q in S, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤ ENNReal.ofReal B →
      ∫ q in S, -surfaceGaussianCurvature g q ∂μ ≤ B := by
    intro S B hB hS hle
    have hint : IntegrableOn (fun q => -surfaceGaussianCurvature g q) S μ := hK_int_Bt.mono_set hS
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hK_nn)
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp (heq.trans_le hle)
  let S_in : Set M := {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)}
  let S_out_plane : Set ℂ := pstarPolarWedgePlane θ₁ θ₂ t \ closedBall (0 : ℂ) (t - δ)
  let S_out : Set M := Φ3 '' S_out_plane
  let S_χ : Set M := {q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t |
    ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧ χ q < 1}
  let S_ψ : Set M := {q ∈ T_open | ψ q < 1} ∩ pstarPolarWedge g y₀ θ₁ θ₂ t
  have hSin_sub : S_in ⊆ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t} := fun q hq =>
    hq.trans ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by linarith only [hrin, hs, ht]))
  have hKin_int : ∫ q in S_in, -surfaceGaussianCurvature g q ∂μ ≤ K_in :=
    hlint_to_int S_in K_in hKin_nn hSin_sub hK_in
  have hKχ_int : ∫ q in S_χ, -surfaceGaussianCurvature g q ∂μ ≤ K_χ :=
    hlint_to_int S_χ K_χ hKχ_nn (fun q hq => hWt_sub_Bt hq.1) hχ_curv
  have hKψ_int : ∫ q in S_ψ, -surfaceGaussianCurvature g q ∂μ ≤ K_ψ :=
    hlint_to_int S_ψ K_ψ hKψ_nn (fun q hq => hWt_sub_Bt hq.2) ((lintegral_mono_set inter_subset_left).trans hψ_curv)
  have hSout_plane_meas : MeasurableSet S_out_plane :=
    (pstarPolarWedgePlane_measurableSet hθlt hθ2pi).diff measurableSet_closedBall
  have hSout_open : IsOpen S_out := by
    have hop : IsOpen S_out_plane := (pstarPolarWedgePlane_isOpen hθlt hθ2pi).sdiff isClosed_closedBall
    have hsub : S_out_plane ⊆ Φ3.source :=
      sdiff_subset.trans ((pstarPolarWedgePlane_subset_ball θ₁ θ₂ t).trans
        (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos])))
    exact image_opens_isOpen Φ3 (U := ⟨S_out_plane, hop⟩) hsub
  have hSout_sub_Wt : S_out ⊆ pstarPolarWedge g y₀ θ₁ θ₂ t := by rw [hWt_eq]; exact image_mono sdiff_subset
  have hKout_int : ∫ q in S_out, (-surfaceGaussianCurvature g q) * (1 - ‖Φ3.symm q‖ / t) ^ 4 ∂μ ≤ 1 / 2 := by
    rw [hchart_H S_out_plane hSout_plane_meas (sdiff_subset.trans (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t))]
    have hsub_Wtd : pstarPolarWedgePlane θ₁ θ₂ (t - δ) ⊆ pstarPolarWedgePlane θ₁ θ₂ t :=
      pstarPolarWedgePlane_mono_radius (by linarith only [hδ_pos])
    have hsub_diff : S_out_plane ⊆ pstarPolarWedgePlane θ₁ θ₂ t \ pstarPolarWedgePlane θ₁ θ₂ (t - δ) := by
      intro z hz
      exact ⟨hz.1, fun hle => hz.2 (ball_subset_closedBall (pstarPolarWedgePlane_subset_ball _ _ _ hle))⟩
    have hH_nn : ∀ z ∈ ball (0 : ℂ) t, 0 ≤ H z := by
      intro z hz
      have hzt : z ∈ ball (0 : ℂ) (2 * t) := ball_subset_ball (by linarith only [ht_pos]) hz
      have hK_z : surfaceGaussianCurvature g (Φ3 z) = coefficientSectional c z 1 I := by
        rw [pstar_polar_chart_gaussianCurvature g y₀ Φ3 hΦ3coe ht_pos (by rw [hΦ3src]) hz,
          coefficientSectional_germ (hc_germ_b z hzt) 1 I]
      have hKn : 0 ≤ -coefficientSectional c z 1 I := hK_z ▸ hK_nn (Φ3 z)
      exact mul_nonneg (mul_nonneg (by positivity) hKn) (Real.sqrt_nonneg _)
    have hH_int_Wt : IntegrableOn H (pstarPolarWedgePlane θ₁ θ₂ t) :=
      ((hH_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) t)).mono_set
        ball_subset_closedBall).mono_set (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t)
    have hmono_out : ∫ z in S_out_plane, H z ≤
        ∫ z in pstarPolarWedgePlane θ₁ θ₂ t \ pstarPolarWedgePlane θ₁ θ₂ (t - δ), H z := by
      refine setIntegral_mono_set (hH_int_Wt.mono_set sdiff_subset) ?_ hsub_diff.eventuallyLE
      filter_upwards [ae_restrict_mem ((pstarPolarWedgePlane_measurableSet hθlt hθ2pi).diff
        (pstarPolarWedgePlane_measurableSet hθlt hθ2pi))] with z hz
      exact hH_nn z (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hz.1)
    have hunion : ∫ z in pstarPolarWedgePlane θ₁ θ₂ t, H z =
        (∫ z in pstarPolarWedgePlane θ₁ θ₂ t \ pstarPolarWedgePlane θ₁ θ₂ (t - δ), H z) +
          (∫ z in pstarPolarWedgePlane θ₁ θ₂ (t - δ), H z) := by
      conv_lhs => rw [← sdiff_union_of_subset hsub_Wtd]
      exact setIntegral_union disjoint_sdiff_left (pstarPolarWedgePlane_measurableSet hθlt hθ2pi)
        (hH_int_Wt.mono_set sdiff_subset) (hH_int_Wt.mono_set hsub_Wtd)
    have hint_p : Continuous (fun r : ℝ => (1 - r / t) ^ 4 * p r) :=
      ((continuous_const.sub (continuous_id.div_const t)).pow 4).mul hcp
    have hadd : (∫ r in (0 : ℝ)..(t - δ), (1 - r / t) ^ 4 * p r) +
        (∫ r in (t - δ)..t, (1 - r / t) ^ 4 * p r) =
        ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 4 * p r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_p.intervalIntegrable (μ := volume) 0 (t - δ))
        (hint_p.intervalIntegrable (μ := volume) (t - δ) t)
    have htail_le : ∫ r in (t - δ)..t, (1 - r / t) ^ 4 * p r ≤ 1 / 2 := by
      have hle : ∫ r in (t - δ)..t, (1 - r / t) ^ 4 * p r ≤ ∫ _r in (t - δ)..t, M_p := by
        apply intervalIntegral.integral_mono_on (by linarith only [hδ_pos])
          (hint_p.intervalIntegrable _ _) intervalIntegrable_const
        intro r hr
        have hr0t : r ∈ Icc (0 : ℝ) t := ⟨by linarith only [hr.1, hδ_le_t4, ht_pos], hr.2⟩
        have hq0 : 0 ≤ 1 - r / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hr.2)
        have hq1 : 1 - r / t ≤ 1 := by linarith only [div_nonneg hr0t.1 ht_pos.le]
        have hq4 : (1 - r / t) ^ 4 ≤ 1 := pow_le_one₀ hq0 hq1
        have hpM : p r ≤ M_p := (le_abs_self _).trans (hp_le_M r hr0t)
        have hp_bound : (1 - r / t) ^ 4 * p r ≤ 1 * M_p :=
          (mul_le_mul_of_nonneg_left hpM (pow_nonneg hq0 4)).trans
            (mul_le_mul_of_nonneg_right hq4 hMp_pos.le)
        linarith only [hp_bound]
      rw [intervalIntegral.integral_const, smul_eq_mul, show t - (t - δ) = δ by ring] at hle
      exact hle.trans hδ_Mp
    rw [hpol_R t ht_pos.le, hpol_R (t - δ) (by linarith only [hδ_le_t4, ht_pos])] at hunion
    linarith only [hmono_out, hunion, hadd, htail_le]
  -- Pointwise domination on `W_t`.
  rw [hW_curv_eq]
  have hgt_rin_open : IsOpen {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q} := by
    have hcompl : {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q} =
        {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal r_in}ᶜ := by ext q; simp [not_le]
    rw [hcompl]; exact (intrinsic_surface_closed_ball_isClosed g y₀ hrin.le).isOpen_compl
  have hSχ_meas : MeasurableSet S_χ :=
    (hWt_open.inter (hgt_rin_open.inter (isOpen_Iio.preimage hχ_sm.continuous))).measurableSet
  have hSψ_meas : MeasurableSet S_ψ :=
    ((openT.inter (isOpen_Iio.preimage hψ_sm.continuous)).inter hWt_open).measurableSet
  let G_lhs : M → ℝ := fun q => (-surfaceGaussianCurvature g q) * (1 - ‖Φ3.symm q‖ / t) ^ 4
  let G_rhs : M → ℝ := fun q =>
    (-surfaceGaussianCurvature g q) * f q ^ 2 +
    S_in.indicator (fun x => -surfaceGaussianCurvature g x) q +
    S_out.indicator G_lhs q +
    S_χ.indicator (fun x => -surfaceGaussianCurvature g x) q +
    S_ψ.indicator (fun x => -surfaceGaussianCurvature g x) q
  have hpw : ∀ q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t, G_lhs q ≤ G_rhs q := by
    intro q hq
    have hq_Bt : q ∈ {x : M | riemannianEDistOf g y₀ x < ENNReal.ofReal t} := hWt_sub_Bt hq
    have hq_tgt : q ∈ Φ3.target := by
      rw [hΦ3tgt]; exact hq_Bt.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
    have hw_t : ‖Φ3.symm q‖ < t := by
      rcases (hWt_eq ▸ hq) with ⟨w, hw, rfl⟩
      have hwt := pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hw
      have hleft : Φ3.symm (Φ3 w) = w :=
        Φ3.toPartialEquiv.left_inv (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos]) hwt)
      rw [hleft]; exact mem_ball_zero_iff.mp hwt
    have hq4_le1 : (1 - ‖Φ3.symm q‖ / t) ^ 4 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr ((div_le_one ht_pos).mpr hw_t.le))
        (by linarith only [div_nonneg (norm_nonneg (Φ3.symm q)) ht_pos.le])
    have hG_le_K : G_lhs q ≤ -surfaceGaussianCurvature g q := by
      dsimp only [G_lhs]; nlinarith only [hq4_le1, hK_nn q]
    have hnn_f : 0 ≤ (-surfaceGaussianCurvature g q) * f q ^ 2 := mul_nonneg (hK_nn q) (sq_nonneg _)
    have hnn_in : 0 ≤ S_in.indicator (fun x => -surfaceGaussianCurvature g x) q :=
      indicator_nonneg (fun x _ => hK_nn x) q
    have hnn_out : 0 ≤ S_out.indicator G_lhs q :=
      indicator_nonneg (fun x _ => mul_nonneg (hK_nn x) (by positivity)) q
    have hnn_χ : 0 ≤ S_χ.indicator (fun x => -surfaceGaussianCurvature g x) q :=
      indicator_nonneg (fun x _ => hK_nn x) q
    have hnn_ψ : 0 ≤ S_ψ.indicator (fun x => -surfaceGaussianCurvature g x) q :=
      indicator_nonneg (fun x _ => hK_nn x) q
    by_cases h1 : q ∈ S_in
    · dsimp only [G_rhs]; rw [indicator_of_mem h1]; linarith only [hG_le_K, hnn_f, hnn_out, hnn_χ, hnn_ψ]
    · by_cases h2 : q ∈ S_out
      · dsimp only [G_rhs]; rw [indicator_of_mem h2]; linarith only [hnn_f, hnn_in, hnn_χ, hnn_ψ]
      · have hdq : riemannianEDistOf g y₀ q = ENNReal.ofReal ‖Φ3.symm q‖ := by
          have hwsrc : Φ3.symm q ∈ ball (0 : ℂ) (3 * t) := hΦ3src ▸ Φ3.map_target hq_tgt
          have hΦw : Φ3 (Φ3.symm q) = q := Φ3.toPartialEquiv.right_inv hq_tgt
          have h1' := hΦ3dist (Φ3.symm q) hwsrc; rwa [hΦw] at h1'
        have hr_ge : r_in + s ≤ ‖Φ3.symm q‖ := by
          by_contra hlt; push Not at hlt
          apply h1; change riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s); rw [hdq]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mpr hlt
        have hr_le : ‖Φ3.symm q‖ ≤ t - δ := by
          by_contra hgt; push Not at hgt
          apply h2
          rcases (hWt_eq ▸ hq) with ⟨w, hw, rfl⟩
          have hwt := pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hw
          have hleft : Φ3.symm (Φ3 w) = w :=
            Φ3.toPartialEquiv.left_inv (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos]) hwt)
          rw [hleft] at hgt
          exact ⟨w, ⟨hw, by rw [mem_closedBall_zero_iff]; linarith only [hgt]⟩, rfl⟩
        have hr_gt_rin : ENNReal.ofReal r_in < riemannianEDistOf g y₀ q := by
          rw [hdq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr_ge, hrin, hs])).mpr
            (by linarith only [hr_ge, hs])
        by_cases h3 : q ∈ S_χ
        · dsimp only [G_rhs]; rw [indicator_of_mem h3]; linarith only [hG_le_K, hnn_f, hnn_in, hnn_out, hnn_ψ]
        · have hχ1 : χ q = 1 := by
            by_contra hne
            exact h3 ⟨hq, hr_gt_rin, lt_of_le_of_ne (hχ_bd q).2 hne⟩
          have hq_T : q ∈ T_open :=
            (hχ_supp ⟨⟨hr_gt_rin, hq_Bt⟩, subset_tsupport χ (show χ q ≠ 0 by rw [hχ1]; exact one_ne_zero)⟩).2
          by_cases h4 : q ∈ S_ψ
          · dsimp only [G_rhs]; rw [indicator_of_mem h4]; linarith only [hG_le_K, hnn_f, hnn_in, hnn_out, hnn_χ]
          · have hψ1 : ψ q = 1 := by
              by_contra hne
              exact h4 ⟨⟨hq_T, lt_of_le_of_ne (hψ_bd q).2 hne⟩, hq⟩
            have hφ_eq : φ_M q = (1 - ‖Φ3.symm q‖ / t) ^ 2 := by
              dsimp only [φ_M, pstarPolarRadialCutoff]; simp only [hq_tgt, ↓reduceIte]
              exact pstarPolarRadialProfile_eq_quad_mid hs hδ_pos (by linarith only [hr_ge, hs])
                (by linarith only [hr_le, hδ_pos])
            have hfq : f q ^ 2 = (1 - ‖Φ3.symm q‖ / t) ^ 4 := by
              dsimp only [f]; rw [hφ_eq, hψ1, hχ1]; ring
            dsimp only [G_lhs, G_rhs]; rw [hfq]
            linarith only [hnn_in, hnn_out, hnn_χ, hnn_ψ]
  have hGlhs_int : IntegrableOn G_lhs (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := by
    have hdom : ∀ q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t, ‖G_lhs q‖ ≤ -surfaceGaussianCurvature g q := by
      intro q hq
      have hw_t : ‖Φ3.symm q‖ < t := by
        rcases (hWt_eq ▸ hq) with ⟨w, hw, rfl⟩
        have hwt := pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hw
        have hleft : Φ3.symm (Φ3 w) = w :=
          Φ3.toPartialEquiv.left_inv (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos]) hwt)
        rw [hleft]; exact mem_ball_zero_iff.mp hwt
      have hq4_le1 : (1 - ‖Φ3.symm q‖ / t) ^ 4 ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr ((div_le_one ht_pos).mpr hw_t.le))
          (by linarith only [div_nonneg (norm_nonneg (Φ3.symm q)) ht_pos.le])
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn q) (by positivity))]
      nlinarith only [hq4_le1, hK_nn q]
    have hcont_on : ContinuousOn G_lhs (pstarPolarWedge g y₀ θ₁ θ₂ t) := by
      refine (surfaceGaussianCurvature_continuous g).neg.continuousOn.mul ?_
      refine (continuousOn_const.sub ?_).pow 4
      have hsub_tgt : pstarPolarWedge g y₀ θ₁ θ₂ t ⊆ Φ3.target := fun q hq => by
        rw [hΦ3tgt]; exact (hWt_sub_Bt hq).trans
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
      exact ((Φ3.contMDiffOn_invFun.continuousOn.mono hsub_tgt).norm).div_const t
    exact (hK_int_Bt.mono_set hWt_sub_Bt).mono' (hcont_on.aestronglyMeasurable hWt_open.measurableSet)
      ((ae_restrict_iff' hWt_open.measurableSet).mpr (Eventually.of_forall hdom))
  have h1_int : IntegrableOn (fun q => (-surfaceGaussianCurvature g q) * f q ^ 2)
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := hKf2_int.integrableOn
  have h2_int : IntegrableOn (S_in.indicator (fun x => -surfaceGaussianCurvature g x))
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := (hK_int_Bt.mono_set hWt_sub_Bt).indicator hSin_open.measurableSet
  have h3_int : IntegrableOn (S_out.indicator G_lhs) (pstarPolarWedge g y₀ θ₁ θ₂ t) μ :=
    hGlhs_int.indicator hSout_open.measurableSet
  have h4_int : IntegrableOn (S_χ.indicator (fun x => -surfaceGaussianCurvature g x))
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := (hK_int_Bt.mono_set hWt_sub_Bt).indicator hSχ_meas
  have h5_int : IntegrableOn (S_ψ.indicator (fun x => -surfaceGaussianCurvature g x))
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := (hK_int_Bt.mono_set hWt_sub_Bt).indicator hSψ_meas
  have h12_int : IntegrableOn (fun q => (-surfaceGaussianCurvature g q) * f q ^ 2 +
      S_in.indicator (fun x => -surfaceGaussianCurvature g x) q) (pstarPolarWedge g y₀ θ₁ θ₂ t) μ :=
    h1_int.add h2_int
  have h123_int : IntegrableOn (fun q => (-surfaceGaussianCurvature g q) * f q ^ 2 +
      S_in.indicator (fun x => -surfaceGaussianCurvature g x) q + S_out.indicator G_lhs q)
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := h12_int.add h3_int
  have h1234_int : IntegrableOn (fun q => (-surfaceGaussianCurvature g q) * f q ^ 2 +
      S_in.indicator (fun x => -surfaceGaussianCurvature g x) q + S_out.indicator G_lhs q +
      S_χ.indicator (fun x => -surfaceGaussianCurvature g x) q)
      (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := h123_int.add h4_int
  have hGrhs_int : IntegrableOn G_rhs (pstarPolarWedge g y₀ θ₁ θ₂ t) μ := h1234_int.add h5_int
  have hmono := setIntegral_mono_on hGlhs_int hGrhs_int hWt_open.measurableSet hpw
  have hsum_eq : ∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t, G_rhs q ∂μ =
      (∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t, (-surfaceGaussianCurvature g q) * f q ^ 2 ∂μ) +
      (∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t ∩ S_in, -surfaceGaussianCurvature g q ∂μ) +
      (∫ q in S_out, G_lhs q ∂μ) +
      (∫ q in S_χ, -surfaceGaussianCurvature g q ∂μ) +
      (∫ q in S_ψ, -surfaceGaussianCurvature g q ∂μ) := by
    dsimp only [G_rhs]
    rw [integral_add h1234_int h5_int, integral_add h123_int h4_int,
      integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_indicator hSin_open.measurableSet, integral_indicator hSout_open.measurableSet,
      integral_indicator hSχ_meas, integral_indicator hSψ_meas,
      Measure.restrict_restrict hSin_open.measurableSet, inter_comm S_in _,
      Measure.restrict_restrict_of_subset hSout_sub_Wt,
      Measure.restrict_restrict_of_subset (fun q hq => hq.1),
      Measure.restrict_restrict_of_subset (fun q hq => hq.2)]
  rw [hsum_eq] at hmono
  have hpiece1 : ∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t, (-surfaceGaussianCurvature g q) * f q ^ 2 ∂μ ≤
      ∫ q, (-surfaceGaussianCurvature g q) * f q ^ 2 ∂μ :=
    setIntegral_le_integral hKf2_int (Eventually.of_forall fun q => mul_nonneg (hK_nn q) (sq_nonneg _))
  have hpiece2 : ∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t ∩ S_in, -surfaceGaussianCurvature g q ∂μ ≤
      ∫ q in S_in, -surfaceGaussianCurvature g q ∂μ :=
    setIntegral_mono_set (hK_int_Bt.mono_set hSin_sub) (Eventually.of_forall hK_nn)
      inter_subset_right.eventuallyLE
  linarith only [hmono, hpiece1, hpiece2, hKin_int, hKout_int, hKχ_int, hKψ_int]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M] in
/-- Step 7 helper: upper bound on `∫_M normGradSqFun g (φ_M * ψ * χ)` via Leibniz rule and polar
integration of `|∇φ_M|²`. -/
private theorem pstar_polar_wedge_grad_upper
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y₀ : M)
    {θ₁ θ₂ r_in s t δ M_ℓ A_in E_ψ E_χ : ℝ}
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (hrin : 0 < r_in) (hs : 0 < s) (ht : 4 * (r_in + s) ≤ t)
    (hδ_pos : 0 < δ) (hδ_le_t4 : δ ≤ t / 4)
    (hAin_nn : 0 ≤ A_in)
    (hδ_Cout : δ * (2 * (pstarPolarRadialGradConst / t) ^ 2 * M_ℓ + 1) ≤ 1 / 2)
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦ3coe : (Φ3 : ℂ → M) = framedExpMap g y₀)
    (hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t))
    (hΦ3dist : ∀ w ∈ ball (0 : ℂ) (3 * t), riemannianEDistOf g y₀ (Φ3 w) = ENNReal.ofReal ‖w‖)
    {c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothC : ContDiff ℝ ∞ c) (symmC : ∀ z u v, c z u v = c z v u)
    (gaussC : ∀ z v, c z z v = inner ℝ z v) (originC : ∀ u v, c 0 u v = inner ℝ u v)
    (hc_eq_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c z = hadamardMetricCoefficients g y₀ z)
    (hcℓ : Continuous (almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂))
    (hℓ_nn : ∀ r, 0 ≤ r → 0 ≤ almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂ r)
    (hℓ_le_M : ∀ r ∈ Icc (0 : ℝ) t, almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂ r ≤ M_ℓ)
    (hB3_compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal t})
    (hBt_open : IsOpen {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t})
    (hA_in : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
      {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)} ≤ ENNReal.ofReal A_in)
    {T_open : Set M} {ψ χ : M → ℝ}
    (hφ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (pstarPolarRadialCutoff Φ3 r_in s t δ))
    (hφ_bd : ∀ q, 0 ≤ pstarPolarRadialCutoff Φ3 r_in s t δ q ∧
      pstarPolarRadialCutoff Φ3 r_in s t δ q ≤ 1)
    (hφ_supp : tsupport (pstarPolarRadialCutoff Φ3 r_in s t δ) ⊆
      {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
        riemannianEDistOf g y₀ q < ENNReal.ofReal t})
    (hφ_comp : HasCompactSupport (pstarPolarRadialCutoff Φ3 r_in s t δ))
    (hφ_grad : ∀ w ∈ ball (0 : ℂ) (3 * t),
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g (pstarPolarRadialCutoff Φ3 r_in s t δ) (Φ3 w) =
        (deriv (pstarPolarRadialProfile r_in s t δ) ‖w‖) ^ 2)
    (hψ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ) (hψ_bd : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1)
    (hψ_int : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g))
    (hψ_en : ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ E_ψ)
    (hχ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ) (hχ_bd : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (hχ_supp : {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
        riemannianEDistOf g y₀ q < ENNReal.ofReal t} ∩ tsupport χ ⊆
      pstarPolarWedge g y₀ θ₁ θ₂ t ∩ T_open)
    (hχ_int : IntegrableOn (normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ)
      {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g))
    (hχ_en : ∫ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t},
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ E_χ)
    (hgradf_int : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g
      (fun q => pstarPolarRadialCutoff Φ3 r_in s t δ q * (ψ q * χ q)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)) :
    ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g
        (fun q => pstarPolarRadialCutoff Φ3 r_in s t δ q * (ψ q * χ q)) q
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤
      8 / t ^ 2 * (∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 *
          almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂ r) +
        2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + 1 / 2 + 4 * E_ψ + 4 * E_χ := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  let ℓ := almostFlatLevelLength (signedPolarDensity c) θ₁ θ₂
  have ht_pos : 0 < t := by linarith only [hrin, hs, ht]
  let φ_M := pstarPolarRadialCutoff Φ3 r_in s t δ
  let f : M → ℝ := fun q => φ_M q * (ψ q * χ q)
  let B_t : Set M := {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t}
  have hWt_eq : pstarPolarWedge g y₀ θ₁ θ₂ t = Φ3 '' pstarPolarWedgePlane θ₁ θ₂ t := by
    unfold pstarPolarWedge; rw [hΦ3coe]
  have hWt_open : IsOpen (pstarPolarWedge g y₀ θ₁ θ₂ t) := by
    rw [hWt_eq]
    exact image_opens_isOpen Φ3 (U := ⟨pstarPolarWedgePlane θ₁ θ₂ t,
      pstarPolarWedgePlane_isOpen hθlt hθ2pi⟩)
      ((pstarPolarWedgePlane_subset_ball θ₁ θ₂ t).trans
        (by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht_pos])))
  let G_top : M → ℝ := fun q =>
    2 * (pstarPolarWedge g y₀ θ₁ θ₂ t).indicator (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) q +
    4 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q +
    4 * B_t.indicator (normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ) q
  have hpw_grad : ∀ q : M, normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ≤ G_top q := by
    intro q
    have hmdφ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) φ_M q := hφ_sm.mdifferentiable (by simp) q
    have hmdψ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ψ q := hψ_sm.mdifferentiable (by simp) q
    have hmdχ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) χ q := hχ_sm.mdifferentiable (by simp) q
    have hmdψχ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun x => ψ x * χ x) q := hmdψ.mul hmdχ
    have h1 := pstar_normGradSqFun_mul_le g hmdφ hmdψχ
    have h2 := pstar_normGradSqFun_mul_le g hmdψ hmdχ
    have hφsq : φ_M q ^ 2 ≤ 1 := by nlinarith only [(hφ_bd q).1, (hφ_bd q).2]
    have hψsq : ψ q ^ 2 ≤ 1 := by nlinarith only [(hψ_bd q).1, (hψ_bd q).2]
    have hχsq : χ q ^ 2 ≤ 1 := by nlinarith only [(hχ_bd q).1, (hχ_bd q).2]
    have hψχsq : (ψ q * χ q) ^ 2 ≤ 1 := by rw [mul_pow]; nlinarith only [hψsq, hχsq, sq_nonneg (ψ q)]
    have hnnφ := normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g φ_M q
    have hnnψ := normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g ψ q
    have hnnχ := normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g χ q
    have hterm1 : 2 * (ψ q * χ q) ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q ≤
        2 * (pstarPolarWedge g y₀ θ₁ θ₂ t).indicator (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) q := by
      by_cases hqW : q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t
      · rw [indicator_of_mem hqW]; nlinarith only [hψχsq, hnnφ]
      · rw [indicator_of_notMem hqW, mul_zero]
        by_cases hqφ : q ∈ tsupport φ_M
        · have hnotχ : q ∉ tsupport χ := fun hχm => hqW (hχ_supp ⟨hφ_supp hqφ, hχm⟩).1
          rw [image_eq_zero_of_notMem_tsupport hnotχ, mul_zero]; norm_num
        · have h0 : normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q = 0 := by
            rw [normGradSqFun_def,
              gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
                (notMem_tsupport_iff_eventuallyEq.mp hqφ), map_zero]
          rw [h0, mul_zero]
    have hterm3 : 4 * φ_M q ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q ≤
        4 * B_t.indicator (normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ) q := by
      by_cases hqB : q ∈ B_t
      · rw [indicator_of_mem hqB]; nlinarith only [hφsq, hnnχ]
      · rw [indicator_of_notMem hqB, mul_zero]
        have hnotφ : q ∉ tsupport φ_M := fun h => hqB (hφ_supp h).2
        rw [image_eq_zero_of_notMem_tsupport hnotφ]; norm_num
    have hmid : normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ≤
        2 * (ψ q * χ q) ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q +
        4 * φ_M q ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q +
        4 * φ_M q ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q := by
      have h2' : normGradSqFun (I := 𝓘(ℝ,ℂ)) g (fun x => ψ x * χ x) q ≤
          2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q + 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q := by
        nlinarith only [h2, hψsq, hχsq, hnnψ, hnnχ]
      have hstep := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ 2 * φ_M q ^ 2)
      linarith only [h1, hstep]
    dsimp only [G_top]; nlinarith only [hmid, hterm1, hterm3, hφsq, hnnψ]
  have hφgrad_int : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) μ := by
    have hcont : Continuous (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) :=
      (normGradSqFun_contMDiff (I := 𝓘(ℝ,ℂ)) g (hφ_sm.of_le (by simp))).continuous
    have hcs : HasCompactSupport (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) := by
      refine IsCompact.of_isClosed_subset hφ_comp (isClosed_tsupport _)
        (closure_minimal (fun q hq => ?_) (isClosed_tsupport φ_M))
      by_contra hnot
      have h0 : normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q = 0 := by
        rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
          (notMem_tsupport_iff_eventuallyEq.mp hnot), map_zero]
      exact hq h0
    exact hcont.integrable_of_hasCompactSupport hcs
  have hi1 : Integrable (fun q => 2 * (pstarPolarWedge g y₀ θ₁ θ₂ t).indicator
      (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) q) μ :=
    (hφgrad_int.indicator hWt_open.measurableSet).const_mul 2
  have hi2 : Integrable (fun q => 4 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) μ := hψ_int.const_mul 4
  have hi3 : Integrable (fun q => 4 * B_t.indicator (normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ) q) μ :=
    ((integrable_indicator_iff hBt_open.measurableSet).mpr hχ_int).const_mul 4
  have hi12 : Integrable (fun q => 2 * (pstarPolarWedge g y₀ θ₁ θ₂ t).indicator
      (normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M) q + 4 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q) μ :=
    hi1.add hi2
  have hi123 : Integrable G_top μ := hi12.add hi3
  have hint_le := integral_mono hgradf_int hi123 hpw_grad
  have hGtop_eq : ∫ q, G_top q ∂μ =
      2 * (∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t, normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q ∂μ) +
      4 * (∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ) +
      4 * (∫ q in B_t, normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q ∂μ) := by
    dsimp only [G_top]
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator hWt_open.measurableSet, integral_indicator hBt_open.measurableSet]
  have hφ_polar : ∫ q in pstarPolarWedge g y₀ θ₁ θ₂ t, normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M q ∂μ =
      ∫ r in (0 : ℝ)..t, (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r := by
    rw [hWt_eq, pstar_polar_chart_setIntegral g y₀ Φ3 hΦ3coe ht_pos (by rw [hΦ3src]) _
      (pstarPolarWedgePlane_measurableSet hθlt hθ2pi) (pstarPolarWedgePlane_subset_ball θ₁ θ₂ t)]
    have hcongr : ∫ z in pstarPolarWedgePlane θ₁ θ₂ t,
          metricCartesianAreaDensity (hadamardMetricCoefficients g y₀) z *
            normGradSqFun (I := 𝓘(ℝ,ℂ)) g φ_M (Φ3 z) =
        ∫ z in pstarPolarWedgePlane θ₁ θ₂ t,
          (deriv (pstarPolarRadialProfile r_in s t δ) ‖z‖) ^ 2 * metricCartesianAreaDensity c z := by
      apply setIntegral_congr_fun (pstarPolarWedgePlane_measurableSet hθlt hθ2pi)
      intro z hz
      have hzt := pstarPolarWedgePlane_subset_ball θ₁ θ₂ t hz
      have hdens : metricCartesianAreaDensity c z =
          metricCartesianAreaDensity (hadamardMetricCoefficients g y₀) z := by
        unfold metricCartesianAreaDensity
        rw [hc_eq_b z (ball_subset_ball (by linarith only [ht_pos]) hzt)]
      dsimp only
      rw [hφ_grad z (ball_subset_ball (by linarith only [ht_pos]) hzt), hdens, mul_comm]
    rw [hcongr]
    have hF_c : Continuous (fun z : ℂ => (deriv (pstarPolarRadialProfile r_in s t δ) ‖z‖) ^ 2) :=
      ((((pstarPolarRadialProfile_smooth r_in s t δ).of_le (by norm_num)).continuous_deriv le_rfl).comp
        continuous_norm).pow 2
    rw [pstar_wedge_integral_polar smoothC.continuous symmC gaussC originC hF_c hθlt hθ2pi ht_pos.le]
    apply intervalIntegral.integral_congr
    intro r hr; rw [uIcc_of_le ht_pos.le] at hr
    simp_rw [polarCartesian_parameter_norm hr.1]; rw [intervalIntegral.integral_const_mul]; rfl
  have hgrad_cont : Continuous (fun r : ℝ =>
      (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r) :=
    ((((pstarPolarRadialProfile_smooth r_in s t δ).of_le (by norm_num)).continuous_deriv le_rfl).pow 2).mul hcℓ
  have hsplit1 : (∫ r in (0 : ℝ)..(r_in + s), (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r) +
      (∫ r in (r_in + s)..(t - δ), (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r) =
      ∫ r in (0 : ℝ)..(t - δ), (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r :=
    intervalIntegral.integral_add_adjacent_intervals
      (hgrad_cont.intervalIntegrable (μ := volume) 0 (r_in + s))
      (hgrad_cont.intervalIntegrable (μ := volume) (r_in + s) (t - δ))
  have hsplit2 : (∫ r in (0 : ℝ)..(t - δ), (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r) +
      (∫ r in (t - δ)..t, (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r) =
      ∫ r in (0 : ℝ)..t, (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r :=
    intervalIntegral.integral_add_adjacent_intervals
      (hgrad_cont.intervalIntegrable (μ := volume) 0 (t - δ))
      (hgrad_cont.intervalIntegrable (μ := volume) (t - δ) t)
  have hderiv_bds := pstarPolarRadialProfile_deriv_bounds hrin hs ht hδ_pos hδ_le_t4
  have hArea_in_le : ∫ r in (0 : ℝ)..(r_in + s), ℓ r ≤ A_in := by
    have hW_in_sub : pstarPolarWedge g y₀ θ₁ θ₂ (r_in + s) ⊆
        {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)} := by
      rintro q ⟨w, hw, rfl⟩
      have hwr := pstarPolarWedgePlane_subset_ball θ₁ θ₂ (r_in + s) hw
      change riemannianEDistOf g y₀ (framedExpMap g y₀ w) < ENNReal.ofReal (r_in + s)
      rw [← hΦ3coe, hΦ3dist w (ball_subset_ball (by linarith only [hrin, hs, ht]) hwr)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hrin, hs])).mpr (mem_ball_zero_iff.mp hwr)
    have hW_in_meas := pstar_polar_wedge_measure_eq_integral g y₀ (r_in + s) Φ3 hΦ3coe hΦ3src hΦ3dist
      smoothC symmC gaussC originC hc_eq_b hθlt hθ2pi ht_pos (by linarith only [hrin, hs])
      (by linarith only [hrin, hs, ht]) hB3_compact
    exact (ENNReal.ofReal_le_ofReal_iff hAin_nn).mp (hW_in_meas ▸ (measure_mono hW_in_sub).trans hA_in)
  have hpieceA : ∫ r in (0 : ℝ)..(r_in + s),
      (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r ≤
      (pstarPolarRadialGradConst / s) ^ 2 * A_in := by
    have h1 : ∫ r in (0 : ℝ)..(r_in + s),
          (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r ≤
        ∫ r in (0 : ℝ)..(r_in + s), (pstarPolarRadialGradConst / s) ^ 2 * ℓ r := by
      apply intervalIntegral.integral_mono_on (by linarith only [hrin, hs])
        (hgrad_cont.intervalIntegrable _ _) ((continuous_const.mul hcℓ).intervalIntegrable _ _)
      intro r hr
      have hsq : (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 ≤ (pstarPolarRadialGradConst / s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bds.1 r hr) 2
      exact mul_le_mul_of_nonneg_right hsq (hℓ_nn r hr.1)
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hArea_in_le (sq_nonneg _))
  have hpieceB : ∫ r in (r_in + s)..(t - δ),
      (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r ≤
      (4 / t ^ 2) * ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r := by
    have hmid_eq : ∫ r in (r_in + s)..(t - δ),
          (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r =
        (4 / t ^ 2) * ∫ r in (r_in + s)..(t - δ), (1 - r / t) ^ 2 * ℓ r := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr; rw [uIcc_of_le (by linarith only [hrin, hs, ht, hδ_le_t4])] at hr
      dsimp only
      rw [hderiv_bds.2.1 r ⟨by linarith only [hr.1, hs], by linarith only [hr.2, hδ_pos]⟩]; ring
    rw [hmid_eq]
    have hY_cont : Continuous (fun r : ℝ => (1 - r / t) ^ 2 * ℓ r) :=
      ((continuous_const.sub (continuous_id.div_const t)).pow 2).mul hcℓ
    have ha1 : (∫ r in (0 : ℝ)..(r_in + s), (1 - r / t) ^ 2 * ℓ r) +
        (∫ r in (r_in + s)..(t - δ), (1 - r / t) ^ 2 * ℓ r) =
        ∫ r in (0 : ℝ)..(t - δ), (1 - r / t) ^ 2 * ℓ r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hY_cont.intervalIntegrable (μ := volume) 0 (r_in + s))
        (hY_cont.intervalIntegrable (μ := volume) (r_in + s) (t - δ))
    have ha2 : (∫ r in (0 : ℝ)..(t - δ), (1 - r / t) ^ 2 * ℓ r) +
        (∫ r in (t - δ)..t, (1 - r / t) ^ 2 * ℓ r) =
        ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hY_cont.intervalIntegrable (μ := volume) 0 (t - δ))
        (hY_cont.intervalIntegrable (μ := volume) (t - δ) t)
    have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..(r_in + s), (1 - r / t) ^ 2 * ℓ r :=
      intervalIntegral.integral_nonneg (by linarith only [hrin, hs]) fun r hr =>
        mul_nonneg (sq_nonneg _) (hℓ_nn r hr.1)
    have hnn2 : 0 ≤ ∫ r in (t - δ)..t, (1 - r / t) ^ 2 * ℓ r :=
      intervalIntegral.integral_nonneg (by linarith only [hδ_pos]) fun r hr =>
        mul_nonneg (sq_nonneg _) (hℓ_nn r (by linarith only [hr.1, hδ_le_t4, ht_pos]))
    exact mul_le_mul_of_nonneg_left (by linarith only [ha1, ha2, hnn1, hnn2]) (by positivity)
  have hpieceC : 2 * ∫ r in (t - δ)..t,
      (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r ≤ 1 / 2 := by
    have h1 : ∫ r in (t - δ)..t,
          (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 * ℓ r ≤
        ∫ _r in (t - δ)..t, (pstarPolarRadialGradConst / t) ^ 2 * M_ℓ := by
      apply intervalIntegral.integral_mono_on (by linarith only [hδ_pos])
        (hgrad_cont.intervalIntegrable _ _) intervalIntegrable_const
      intro r hr
      have hsq : (deriv (pstarPolarRadialProfile r_in s t δ) r) ^ 2 ≤ (pstarPolarRadialGradConst / t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bds.2.2 r hr) 2
      have hr0t : r ∈ Icc (0 : ℝ) t := ⟨by linarith only [hr.1, hδ_le_t4, ht_pos], hr.2⟩
      exact mul_le_mul hsq (hℓ_le_M r hr0t) (hℓ_nn r hr0t.1) (sq_nonneg _)
    rw [intervalIntegral.integral_const, smul_eq_mul, show t - (t - δ) = δ by ring] at h1
    nlinarith only [h1, hδ_pos, hδ_Cout]
  change ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ∂μ ≤
    8 / t ^ 2 * (∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r) +
      2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + 1 / 2 + 4 * E_ψ + 4 * E_χ
  change ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ∂μ ≤ ∫ q, G_top q ∂μ at hint_le
  change ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤ E_ψ at hψ_en
  change ∫ q in B_t, normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q ∂μ ≤ E_χ at hχ_en
  rw [hGtop_eq, hφ_polar] at hint_le
  have h8 : 2 * (4 / t ^ 2 * ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r) =
      8 / t ^ 2 * ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r := by ring
  have h2A : 2 * ((pstarPolarRadialGradConst / s) ^ 2 * A_in) =
      2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in := by ring
  linarith only [hint_le, hsplit1, hsplit2, hpieceA, hpieceB, hpieceC, hψ_en, hχ_en, h8, h2A]

/-- **Unconditional Polar Wedge Stability-to-Area Bound (`pstar-hnb-resolution.md` / Module 3A):**
On a `K ≤ 0` minimal disk `(M, g, Y)` (`M ≃ₜ ℂ`), if `ψ, χ : M → [0, 1]` are `C^∞` cutoffs
with `T_open ∩ tsupport ψ ⊆ Ω_M`, `{r_in < d(y₀, ·) < t} ∩ tsupport χ ⊆ W_t ∩ T_open`, and
`(M, g)` is `½`-stable on `Ω_M`, then:
```
Area_g(W_{t/2}) ≤ t² * (2π + 1 + 2 (C_rad / s)² A_in + K_in + 4 E_ψ + 4 E_χ + K_ψ + K_χ).
``` -/
theorem pstar_polar_wedge_area_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (y₀ : M)
    {θ₁ θ₂ r_in s t A_in K_in E_ψ K_ψ E_χ K_χ : ℝ}
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (hrin : 0 < r_in) (hs : 0 < s) (ht : 4 * (r_in + s) ≤ t)
    (hAin_nn : 0 ≤ A_in) (hKin_nn : 0 ≤ K_in) (hKψ_nn : 0 ≤ K_ψ) (hKχ_nn : 0 ≤ K_χ)
    (compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (6 * t)})
    {T_open Ω_M : Set M} (openT : IsOpen T_open)
    {ψ χ : M → ℝ}
    (hψ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ) (hψ_bd : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1)
    (hψ_supp : T_open ∩ tsupport ψ ⊆ Ω_M)
    (hψ_int : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g))
    (hψ_en : ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ E_ψ)
    (hψ_curv : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_ψ)
    (hχ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ) (hχ_bd : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (hχ_supp : {q : M | ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧
        riemannianEDistOf g y₀ q < ENNReal.ofReal t} ∩ tsupport χ ⊆
      pstarPolarWedge g y₀ θ₁ θ₂ t ∩ T_open)
    (hχ_int : IntegrableOn (normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ)
      {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g))
    (hχ_en : ∫ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t},
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g χ q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ E_χ)
    (hχ_curv : ∫⁻ q in {q ∈ pstarPolarWedge g y₀ θ₁ θ₂ t |
        ENNReal.ofReal r_in < riemannianEDistOf g y₀ q ∧ χ q < 1},
      ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_χ)
    (hA_in : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
      {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)} ≤ ENNReal.ofReal A_in)
    (hK_in : ∫⁻ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)},
      ENNReal.ofReal (-surfaceGaussianCurvature g q)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g ≤ ENNReal.ofReal K_in)
    (hStab : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω_M →
      0 ≤ intrinsicJacobiEnergy g (fun q => -surfaceGaussianCurvature g q) f) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g (pstarPolarWedge g y₀ θ₁ θ₂ (t / 2)) ≤
      ENNReal.ofReal (t ^ 2 *
        (2 * Real.pi + 1 + 2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + K_in +
          4 * E_ψ + 4 * E_χ + K_ψ + K_χ)) := by
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have ht_pos : 0 < t := by linarith only [hrin, hs, ht]
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have hK_nn : ∀ q : M, 0 ≤ -surfaceGaussianCurvature g q := fun q => by
    linarith [surface_gaussian_nonpositive g nonpos q]
  -- Step 1: Normal chart `Φ3` on `ball 0 (3 * t)` and global radial extension `c` on `ball 0 (2 * t)`.
  have domain6 : ∀ z ∈ ball (0 : ℂ) (6 * t), normalFrame g y₀ z ∈ expDomain g y₀ :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g y₀ compact hz
  have compact3 : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * t)} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y₀ (by positivity))
      (fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht_pos])))
  have hB3_compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal t} :=
    compact3.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y₀ ht_pos.le)
      (fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht_pos])))
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * t), normalFrame g y₀ z ∈ expDomain g y₀ :=
    fun z hz => domain6 z (ball_subset_ball (by linarith only [ht_pos]) hz)
  have normal3 : IsNormalIntrinsicBall g y₀ (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal y₀ le_rfl
      compact3 isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  let Uexp3 : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * t), isOpen_ball⟩
  have localF3 : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g y₀) Uexp3 :=
    (finite_exponential_metric_data g y₀ isOpen_ball domain3 nonpos).2.2.2.2
  let Φ3 := injectiveLocalPartialChart Uexp3 localF3 normal3.injective
  have hΦ3coe : (Φ3 : ℂ → M) = framedExpMap g y₀ :=
    injectiveLocalPartialChart_coe Uexp3 localF3 normal3.injective
  have hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t) :=
    injectiveLocalPartialChart_source Uexp3 localF3 normal3.injective
  have hΦ3tgt : Φ3.target = {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (3 * t)} := by
    rw [← Φ3.toPartialEquiv.image_source_eq_target, hΦ3src, hΦ3coe]
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩
      change riemannianEDistOf g y₀ (framedExpMap g y₀ w) < ENNReal.ofReal (3 * t)
      rw [normal3.distance w hw]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hw)
    · intro hq; exact normal3.surjective q hq
  have hΦ3dist : ∀ w ∈ ball (0 : ℂ) (3 * t), riemannianEDistOf g y₀ (Φ3 w) = ENNReal.ofReal ‖w‖ := by
    intro w hw; rw [hΦ3coe]; exact normal3.distance w hw
  have domain6' : ∀ z ∈ ball (0 : ℂ) (3 * (2 * t)), normalFrame g y₀ z ∈ expDomain g y₀ :=
    fun z hz => domain6 z (by rwa [show 3 * (2 * t) = 6 * t by ring] at hz)
  have hdata := finite_exponential_metric_data g y₀ isOpen_ball domain6' nonpos
  let c := radialMetricExtension (hadamardMetricCoefficients g y₀) (2 * t)
  have h2t_pos : 0 < 2 * t := by positivity
  have smoothC : ContDiff ℝ ∞ c := radialMetricExtension_smooth h2t_pos hdata.1
  have symmC : ∀ z u v, c z u v = c z v u := radialMetricExtension_symmetric h2t_pos hdata.2.1
  have posC : ∀ z v, v ≠ 0 → 0 < c z v v := radialMetricExtension_positive h2t_pos hdata.2.2.1
  have gaussC : ∀ z v, c z z v = inner ℝ z v := radialMetricExtension_gauss h2t_pos hdata.2.2.2.1
  have originC : ∀ u v, c 0 u v = inner ℝ u v := fun u v => by
    change radialMetricExtension (hadamardMetricCoefficients g y₀) (2 * t) 0 u v = inner ℝ u v
    rw [radialMetricExtension_eq_on_inner _ h2t_pos (by simpa using h2t_pos.le)]
    exact hadamard_metric_at_origin g y₀ u v
  have hc_eq_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c z = hadamardMetricCoefficients g y₀ z := fun z hz =>
    radialMetricExtension_eq_on_inner _ h2t_pos (mem_ball_zero_iff.mp hz).le
  have hc_germ_b : ∀ z ∈ ball (0 : ℂ) (2 * t), c =ᶠ[𝓝 z] hadamardMetricCoefficients g y₀ := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with q hq; exact hc_eq_b q hq
  -- Step 2: `ℓ, k, p` and twofold integration by parts (`almost_flat_parts_twice`).
  let J : ℂ → ℝ := signedPolarDensity c
  have hJ_sm : ContDiff ℝ ∞ J := signedPolarDensity_smooth smoothC posC
  let ℓ : ℝ → ℝ := almostFlatLevelLength J θ₁ θ₂
  let k : ℝ → ℝ := almostFlatLevelLength (radialPartial J) θ₁ θ₂
  let p : ℝ → ℝ := almostFlatLevelLength (radialPartial (radialPartial J)) θ₁ θ₂
  have hcℓ : Continuous ℓ := (almost_flat_level_length_smooth hJ_sm θ₁ θ₂).continuous
  have hcp : Continuous p :=
    (almost_flat_level_length_smooth (radialPartial_smooth (radialPartial_smooth hJ_sm)) θ₁ θ₂).continuous
  have hℓ0 : ℓ 0 = 0 := by
    unfold ℓ almostFlatLevelLength
    have h0 : ∀ θ : ℝ, J (polarParameterCLM (0, θ)) = 0 := fun θ => by simp [J, polarParameterCLM_apply]
    simp_rw [h0]; simp
  have hk0 : k 0 = θ₂ - θ₁ := by
    unfold k almostFlatLevelLength
    have h1 : ∀ θ : ℝ, radialPartial J (polarParameterCLM (0, θ)) = 1 := fun θ => by
      have heq : polarParameterCLM (0, θ) = (θ : ℂ) * I := by simp [polarParameterCLM_apply]
      rw [heq]; exact signedPolarDensity_radial_derivative_at_origin smoothC posC originC θ
    simp_rw [h1]; simp
  have hℓ_nn : ∀ r, 0 ≤ r → 0 ≤ ℓ r := fun r hr =>
    intervalIntegral.integral_nonneg hθlt.le fun θ _ => signedPolarDensity_parameter_nonneg c hr θ
  have hp_eq : ∀ r, 0 < r → p r = ∫ θ in θ₁..θ₂,
      (-coefficientSectional c (polarCartesian (polarParameterCLM (r, θ))) 1 I) *
        J (polarParameterCLM (r, θ)) := fun r hr => by
    apply intervalIntegral.integral_congr; intro θ _
    have hre : 0 < (polarParameterCLM (r, θ)).re := by simpa [polarParameterCLM_apply] using hr
    have hj := gauss_metric_jacobi smoothC symmC posC gaussC originC (polarParameterCLM (r, θ)) hre
    dsimp only at hj; linarith only [hj]
  set Y_int : ℝ := ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r with hY_def
  have hibp : ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 4 * p r = -(θ₂ - θ₁) + 12 / t ^ 2 * Y_int := by
    have hdℓ : ∀ r, HasDerivAt ℓ (k r) r := almost_flat_level_length_hasDerivAt hJ_sm θ₁ θ₂
    have hdk : ∀ r, HasDerivAt k (p r) r :=
      almost_flat_level_length_hasDerivAt (radialPartial_smooth hJ_sm) θ₁ θ₂
    have h1 := almost_flat_parts_twice (ℓ := ℓ) (k := k) (p := p) ht_pos hdℓ hdk hcp
    rw [hℓ0, hk0] at h1
    simp only [mul_zero, zero_div, sub_zero] at h1
    exact h1
  -- Step 3: Explicit `δ > 0` for the outer boundary collar `[t - δ, t]`.
  have hbdd_ℓ : BddAbove (ℓ '' Icc (0 : ℝ) t) := isCompact_Icc.bddAbove_image hcℓ.continuousOn
  have hbdd_p : BddAbove ((fun r => |p r|) '' Icc (0 : ℝ) t) :=
    isCompact_Icc.bddAbove_image hcp.abs.continuousOn
  set M_ℓ : ℝ := max 1 (sSup (ℓ '' Icc (0 : ℝ) t))
  set M_p : ℝ := max 1 (sSup ((fun r => |p r|) '' Icc (0 : ℝ) t))
  have hMℓ_pos : 0 < M_ℓ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_out : ℝ := 2 * (pstarPolarRadialGradConst / t) ^ 2 * M_ℓ + 1
  have hCout_pos : 0 < C_out := by positivity
  set δ : ℝ := min (t / 4) (min (1 / (2 * M_p)) (1 / (2 * C_out)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_le_t4 : δ ≤ t / 4 := min_le_left _ _
  have hδ_Mp : δ * M_p ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * M_p) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ * M_p ≤ (1 / (2 * M_p)) * M_p := mul_le_mul_of_nonneg_right h1 hMp_pos.le
      _ = 1 / 2 := by field_simp [hMp_pos.ne']
  have hδ_Cout : δ * C_out ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * C_out) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * C_out ≤ (1 / (2 * C_out)) * C_out := mul_le_mul_of_nonneg_right h1 hCout_pos.le
      _ = 1 / 2 := by field_simp [hCout_pos.ne']
  -- Step 4: Stability of `f = φ_M * (ψ * χ)` on `Ω_M`.
  let φ_M : M → ℝ := pstarPolarRadialCutoff Φ3 r_in s t δ
  obtain ⟨hφ_sm, hφ_bd, hφ_supp, hφ_comp, hφ_grad⟩ :=
    pstar_polar_radial_cutoff_properties g y₀ hrin hs ht hδ_pos hδ_le_t4
      compact3 domain3 Φ3 hΦ3coe hΦ3src hΦ3tgt hΦ3dist
  let f : M → ℝ := fun q => φ_M q * (ψ q * χ q)
  have hf_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f := hφ_sm.mul (hψ_sm.mul hχ_sm)
  have hf_comp : HasCompactSupport f :=
    IsCompact.of_isClosed_subset hφ_comp (isClosed_tsupport f)
      (tsupport_mul_subset_left (f := φ_M) (g := fun q => ψ q * χ q))
  have hf_supp : tsupport f ⊆ Ω_M := fun q hq => by
    have hq_φ := tsupport_mul_subset_left (f := φ_M) (g := fun x => ψ x * χ x) hq
    have hq_ψχ := tsupport_mul_subset_right (f := φ_M) (g := fun x => ψ x * χ x) hq
    exact hψ_supp ⟨(hχ_supp ⟨hφ_supp hq_φ, tsupport_mul_subset_right (f := ψ) (g := χ) hq_ψχ⟩).2,
      tsupport_mul_subset_left (f := ψ) (g := χ) hq_ψχ⟩
  have hKf2_int : Integrable (fun q => -surfaceGaussianCurvature g q * f q ^ 2) μ := by
    have hcs : HasCompactSupport (fun q => -surfaceGaussianCurvature g q * f q ^ 2) :=
      IsCompact.of_isClosed_subset hf_comp (isClosed_tsupport _)
        (closure_minimal (fun q hq => subset_tsupport f fun h0 => hq (by simp [h0])) (isClosed_tsupport f))
    exact ((surfaceGaussianCurvature_continuous g).neg.mul (hf_sm.continuous.pow 2)).integrable_of_hasCompactSupport hcs
  have hgradf_int : Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g f) μ := by
    have hcs : HasCompactSupport (normGradSqFun (I := 𝓘(ℝ,ℂ)) g f) := by
      refine IsCompact.of_isClosed_subset hf_comp (isClosed_tsupport _)
        (closure_minimal (fun q hq => ?_) (isClosed_tsupport f))
      by_contra hnot
      have h0 : normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q = 0 := by
        rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
          (notMem_tsupport_iff_eventuallyEq.mp hnot), map_zero]
      exact hq h0
    exact (normGradSqFun_contMDiff (I := 𝓘(ℝ,ℂ)) g (hf_sm.of_le (by simp))).continuous.integrable_of_hasCompactSupport hcs
  have hstab_ineq : ∫ q, (-surfaceGaussianCurvature g q) * f q ^ 2 ∂μ ≤
      ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ∂μ := by
    have hst := hStab f hf_sm hf_comp hf_supp
    unfold intrinsicJacobiEnergy at hst
    rw [integral_sub hgradf_int hKf2_int] at hst; linarith only [hst]
  -- Step 5: Assemble curvature lower bound + gradient upper bound + `Area(W_{t/2}) ≤ 4 * Y_int`.
  have hcomp6' : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * (2 * t))} := by
    convert compact using 2; ext q; rw [show 3 * (2 * t) = 6 * t by ring]
  have hBt_open : IsOpen {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal t} :=
    pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM y₀ ht_pos
      (by linarith only [ht_pos]) hcomp6'
  have hSin_open : IsOpen {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (r_in + s)} :=
    pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM y₀
      (by linarith only [hrin, hs]) (by linarith only [hrin, hs, ht]) hcomp6'
  have hcurv_split := pstar_polar_wedge_curv_lower g y₀ hθlt hθ2pi hrin hs ht hδ_pos hδ_le_t4
    hMp_pos hδ_Mp hKin_nn hKψ_nn hKχ_nn hK_nn Φ3 hΦ3coe hΦ3src hΦ3tgt hΦ3dist
    smoothC symmC posC gaussC originC hc_eq_b hc_germ_b hcp
    (fun r hr => (le_csSup hbdd_p ⟨r, hr, rfl⟩).trans (le_max_right _ _)) hp_eq
    hB3_compact hSin_open openT hψ_sm hψ_bd hψ_curv hχ_sm hχ_bd hχ_supp hχ_curv hK_in hKf2_int
  have hgrad_le := pstar_polar_wedge_grad_upper g y₀ hθlt hθ2pi hrin hs ht hδ_pos hδ_le_t4
    hAin_nn hδ_Cout Φ3 hΦ3coe hΦ3src hΦ3dist smoothC symmC gaussC originC hc_eq_b
    hcℓ hℓ_nn (fun r hr => (le_csSup hbdd_ℓ ⟨r, hr, rfl⟩).trans (le_max_right _ _))
    hB3_compact hBt_open hA_in hφ_sm hφ_bd hφ_supp hφ_comp hφ_grad
    hψ_sm hψ_bd hψ_int hψ_en hχ_sm hχ_bd hχ_supp hχ_int hχ_en hgradf_int
  have h4Y : (4 / t ^ 2) * Y_int ≤
      2 * Real.pi + 1 + 2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + K_in +
        4 * E_ψ + 4 * E_χ + K_ψ + K_χ := by
    have hθ_le : θ₂ - θ₁ ≤ 2 * Real.pi := by linarith only [hθ2pi]
    change ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 4 * p r ≤
      (∫ q, (-surfaceGaussianCurvature g q) * f q ^ 2 ∂μ) + K_in + 1 / 2 + K_χ + K_ψ at hcurv_split
    change ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g f q ∂μ ≤
      8 / t ^ 2 * Y_int + 2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + 1 / 2 + 4 * E_ψ + 4 * E_χ
      at hgrad_le
    have h4Y_ring : 12 / t ^ 2 * Y_int - 8 / t ^ 2 * Y_int = 4 / t ^ 2 * Y_int := by ring
    linarith only [hibp, hcurv_split, hstab_ineq, hgrad_le, hθ_le, h4Y_ring]
  have h4Y_mul : 4 * Y_int ≤ t ^ 2 *
      (2 * Real.pi + 1 + 2 * (pstarPolarRadialGradConst / s) ^ 2 * A_in + K_in +
        4 * E_ψ + 4 * E_χ + K_ψ + K_χ) := by
    have hmul := mul_le_mul_of_nonneg_left h4Y (sq_nonneg t)
    have hlhs : t ^ 2 * ((4 / t ^ 2) * Y_int) = 4 * Y_int := by field_simp [ht_pos.ne']
    linarith only [hmul, hlhs]
  have hArea_half_le : ∫ r in (0 : ℝ)..(t / 2), ℓ r ≤ 4 * Y_int := by
    have hY_cont : Continuous (fun r : ℝ => (1 - r / t) ^ 2 * ℓ r) :=
      ((continuous_const.sub (continuous_id.div_const t)).pow 2).mul hcℓ
    have h1 : ∫ r in (0 : ℝ)..(t / 2), ℓ r ≤ 4 * ∫ r in (0 : ℝ)..(t / 2), (1 - r / t) ^ 2 * ℓ r := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by positivity)
        (hcℓ.intervalIntegrable _ _) ((continuous_const.mul hY_cont).intervalIntegrable _ _)
      intro r hr
      have hhalf : (1 / 2 : ℝ) ≤ 1 - r / t := by
        have hrt : r / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith only [hr.2])
        linarith only [hrt]
      have hsq : (1 : ℝ) ≤ 4 * (1 - r / t) ^ 2 := by nlinarith only [hhalf]
      dsimp only [Pi.mul_apply]; nlinarith only [hsq, hℓ_nn r hr.1]
    have h2 : ∫ r in (0 : ℝ)..(t / 2), (1 - r / t) ^ 2 * ℓ r ≤ Y_int := by
      have ha : (∫ r in (0 : ℝ)..(t / 2), (1 - r / t) ^ 2 * ℓ r) +
          (∫ r in (t / 2)..t, (1 - r / t) ^ 2 * ℓ r) =
          ∫ r in (0 : ℝ)..t, (1 - r / t) ^ 2 * ℓ r :=
        intervalIntegral.integral_add_adjacent_intervals
          (hY_cont.intervalIntegrable (μ := volume) 0 (t / 2))
          (hY_cont.intervalIntegrable (μ := volume) (t / 2) t)
      have hnn : 0 ≤ ∫ r in (t / 2)..t, (1 - r / t) ^ 2 * ℓ r :=
        intervalIntegral.integral_nonneg (by linarith only [ht_pos]) fun r hr =>
          mul_nonneg (sq_nonneg _) (hℓ_nn r (by linarith only [hr.1, ht_pos]))
      dsimp only [Y_int]; linarith only [ha, hnn]
    linarith only [h1, h2]
  have hW_half_meas := pstar_polar_wedge_measure_eq_integral g y₀ (t / 2) Φ3 hΦ3coe hΦ3src hΦ3dist
    smoothC symmC gaussC originC hc_eq_b hθlt hθ2pi ht_pos (by positivity)
    (by linarith only [ht_pos]) hB3_compact
  rw [hW_half_meas]
  exact ENNReal.ofReal_le_ofReal (hArea_half_le.trans h4Y_mul)

/-- Dimensionless Sturm–Liouville ball-area constant `(2π / M²) (cosh M - 1)`. -/
def pstarPolarSturmConst (M_cap : ℝ) : ℝ :=
  (2 * Real.pi / M_cap ^ 2) * (Real.cosh M_cap - 1)

theorem pstarPolarSturmConst_pos {M_cap : ℝ} (hM : 0 < M_cap) :
    0 < pstarPolarSturmConst M_cap := by
  unfold pstarPolarSturmConst
  exact mul_pos (div_pos (by positivity) (sq_pos_of_pos hM))
    (sub_pos.mpr (Real.one_lt_cosh.mpr hM.ne'))

/-- Scale-invariant inner-ball area and curvature bounds from `surfaceCurvatureScale Y q ≤ 2 * C₁ / s`
on `ℬ̄_{R_in * s}(y₀)`: yields `A_in = C_sturm * (R_in * s)²` and `K_in = 2 C₁² R_in² C_sturm`,
making `2 (C_rad / s)² A_in + K_in` completely independent of `s` and `t`! -/
theorem pstar_polar_core_in_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (y₀ : M) {C₁ R_in s : ℝ}
    (hC₁ : 0 < C₁) (hRin : 0 < R_in) (hs : 0 < s)
    (compact : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (6 * (R_in * s))})
    (hcurv : ∀ q : M, riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (R_in * s) →
      surfaceCurvatureScale Y q ≤ 2 * C₁ / s) :
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    let C_st := pstarPolarSturmConst (2 * C₁ * R_in)
    μ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)} ≤
      ENNReal.ofReal (C_st * (R_in * s) ^ 2) ∧
    ∫⁻ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)},
      ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
      ENNReal.ofReal (4 * C₁ ^ 2 * R_in ^ 2 * C_st) := by
  intro μ C_st
  have hRs : 0 < R_in * s := mul_pos hRin hs
  have hMcap : 0 < 2 * C₁ * R_in := by positivity
  have hKr : (2 * C₁ / s) * (R_in * s) ≤ 2 * C₁ * R_in := by
    have heq : (2 * C₁ / s) * (R_in * s) = 2 * C₁ * R_in := by field_simp [hs.ne']
    exact heq.le
  have hcomp6 : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * (2 * (R_in * s)))} := by
    convert compact using 2; ext q; rw [show 3 * (2 * (R_in * s)) = 6 * (R_in * s) by ring]
  have hArea : μ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)} ≤
      ENNReal.ofReal (C_st * (R_in * s) ^ 2) :=
    pstar_surface_ball_area_upper_scaled g smoothY isometric regular minimal hM y₀
      hRs (show R_in * s < 2 * (R_in * s) by linarith only [hRs]) hMcap hKr hcomp6 hcurv
  refine ⟨hArea, ?_⟩
  have hopen : MeasurableSet {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)} :=
    (pstar_open_intrinsic_ball_isOpen g smoothY isometric regular minimal hM y₀
      hRs (show R_in * s < 2 * (R_in * s) by linarith only [hRs]) hcomp6).measurableSet
  calc ∫⁻ q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)},
          ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ
      ≤ ∫⁻ _q in {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)},
          ENNReal.ofReal (4 * C₁ ^ 2 / s ^ 2) ∂μ :=
        setLIntegral_mono' hopen fun q hq => by
          refine ENNReal.ofReal_le_ofReal ?_
          have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
          have hκ := hcurv q hq.le
          have hsq : surfaceCurvatureScale Y q ^ 2 ≤ (2 * C₁ / s) ^ 2 :=
            pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ 2
          have heq : (2 * C₁ / s) ^ 2 = 4 * C₁ ^ 2 / s ^ 2 := by ring
          linarith only [hK, hsq, heq]
    _ = ENNReal.ofReal (4 * C₁ ^ 2 / s ^ 2) *
          μ {q : M | riemannianEDistOf g y₀ q < ENNReal.ofReal (R_in * s)} := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (4 * C₁ ^ 2 / s ^ 2) * ENNReal.ofReal (C_st * (R_in * s) ^ 2) :=
        mul_le_mul' le_rfl hArea
    _ = ENNReal.ofReal ((4 * C₁ ^ 2 / s ^ 2) * (C_st * (R_in * s) ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (4 * C₁ ^ 2 * R_in ^ 2 * C_st) := by
        congr 1; field_simp [hs.ne']

end SurfacePolarWedge

end PStarSurfacePolarWedge
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_integral_polar
#print axioms TwoAxisHelicoid.pstar_polar_wedge_area_bound
#print axioms TwoAxisHelicoid.pstar_polar_core_in_bounds
