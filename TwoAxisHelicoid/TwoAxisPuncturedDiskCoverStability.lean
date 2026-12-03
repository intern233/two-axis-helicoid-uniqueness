import TwoAxisHelicoid.TwoAxisZeroCapacityStability
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet
import TwoAxisHelicoid.PaperPlaneStabilityInProductCoordinates
import TwoAxisHelicoid.PaperWeightedEntireStablePlane
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Track A2-9f: `ℤ`-Amenability Cover-to-Punctured-Disk Stability & Puncture-Filled Stability

Bridges AUX's sealed `PaperNegativeHarmonicDiskForcesSingleSheet.physical_double_leaf_stable_on_harmonic_disk`
(stability on every simply connected harmonic conformal disk in a double-sheeted regular blowdown leaf)
with MAIN's sealed `TwoAxisZeroCapacityStability.zero_capacity_punctured_stability_plane` (Module 9a):

1. **`punctured_disk_stability_of_exp_cover_stability`** (`ℤ`-amenability Følner averaging + Module 9a):
   if a planar Jacobi quadratic form `∫ (|∇ ψ|² - Q(exp w) |exp w|² ψ²)` is nonnegative on all
   compactly supported smooth tests `ψ` on the universal cover `{w : ℂ | w.re < log r₀}` of the
   punctured disk `ball 0 r₀ \ {0}`, then `∫ (|∇ φ|² - Q(z) φ²)` is nonnegative on ALL smooth
   compactly supported tests `φ` on `ball 0 r₀ \ {0}` — and hence, by 2D zero-capacity extension
   (Module 9a), on ALL smooth compactly supported tests `φ` on the **FILLED** disk `ball 0 r₀`
   (including tests nonzero at the singular puncture `0`)!
2. **`punctured_plane_stability_of_exp_cover_stability`**:
   the same `ℤ`-amenability + zero-capacity extension on the entire complex plane `ℂ` via `exp : ℂ → ℂ \ {0}`.
3. **`double_leaf_punctured_disk_filled_stable`**:
   for ANY double-sheeted regular blowdown leaf `Λ = A.leaf x` (`HasDoubleNormalSheets`), any
   smooth harmonic conformal immersion `Y : ℂ → Fin 3 → ℝ` on `ball 0 r₀` whose punctured image
   `ball 0 r₀ \ {0}` lifts smoothly into `IntrinsicBlowdownLeaf A x` satisfies FULL `c = 1`
   Jacobi stability across the filled disk `ball 0 r₀` (including the singular puncture `0`)!
4. **`double_leaf_punctured_plane_immersion_planar`**:
   if an entire smooth harmonic conformal immersion `Y : ℂ → Fin 3 → ℝ` maps `ℂ \ {0}` smoothly
   into a double-sheeted regular blowdown leaf `Λ = A.leaf x`, then `Y` has constant unit normal
   and lies in ONE affine plane!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology MeasureTheory InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

/-! ### Part 1: 1D Uniform-Derivative Følner Cutoff `χ_N : ℝ → ℝ` -/

/-- A fixed smooth unit bump on `ℝ` equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
private def realHalfBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma realHalfBump_contDiff : ContDiff ℝ ∞ (realHalfBump : ℝ → ℝ) :=
  realHalfBump.contDiff (n := (⊤ : ℕ∞))

private lemma realHalfBump_deriv_bdd :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, |deriv (realHalfBump : ℝ → ℝ) t| ≤ D := by
  have hcont : Continuous (deriv (realHalfBump : ℝ → ℝ)) :=
    realHalfBump_contDiff.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv (realHalfBump : ℝ → ℝ)) :=
    realHalfBump.hasCompactSupport.deriv
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨max 0 D, le_max_left _ _, fun t => by
    have h1 : |deriv (realHalfBump : ℝ → ℝ) t| ≤ D := by
      simpa [Real.norm_eq_abs] using hD t
    exact h1.trans (le_max_right _ _)⟩

/-- Smooth 1D Følner plateau cutoff: `1` on `[-2π N, 2π N]`, `0` outside `(-2π(N+1), 2π(N+1))`,
with values in `[0, 1]` and derivative uniformly bounded independently of `N`. -/
private def foelnerCutoff (N : ℕ) (y : ℝ) : ℝ :=
  if y ≤ -(2 * Real.pi * (N : ℝ)) then
    realHalfBump ((y + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi))
  else if y ≤ 2 * Real.pi * (N : ℝ) then
    1
  else
    realHalfBump ((y - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi))

private lemma foelnerCutoff_bounds (N : ℕ) (y : ℝ) :
    0 ≤ foelnerCutoff N y ∧ foelnerCutoff N y ≤ 1 := by
  dsimp only [foelnerCutoff]
  split_ifs
  · exact ⟨realHalfBump.nonneg, realHalfBump.le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨realHalfBump.nonneg, realHalfBump.le_one⟩

private lemma foelnerCutoff_eq_one (N : ℕ) {y : ℝ} (hy : |y| ≤ 2 * Real.pi * (N : ℝ)) :
    foelnerCutoff N y = 1 := by
  have hle := abs_le.mp hy
  dsimp only [foelnerCutoff]
  split_ifs with h1 h2
  · have hEq : y = -(2 * Real.pi * (N : ℝ)) := le_antisymm h1 hle.1
    rw [hEq, neg_add_cancel, zero_div]
    exact realHalfBump.one_of_mem_closedBall (by simp [realHalfBump])
  · rfl
  · exfalso; exact h2 hle.2

private lemma foelnerCutoff_eq_zero (N : ℕ) {y : ℝ} (hy : 2 * Real.pi * ((N : ℝ) + 1) ≤ |y|) :
    foelnerCutoff N y = 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  dsimp only [foelnerCutoff]
  rcases le_or_gt y (-(2 * Real.pi * (N : ℝ))) with hL | hL
  · rw [ite_eq_left hL]
    apply realHalfBump.zero_of_le_dist
    change (1 : ℝ) ≤ |(y + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi) - 0|
    rw [sub_zero, abs_div, abs_of_pos hpi, one_le_div hpi]
    have hy_neg : y ≤ 0 := by linarith [mul_nonneg hpi.le (Nat.cast_nonneg (α := ℝ) N)]
    rw [abs_of_nonpos hy_neg] at hy
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [ite_eq_right (not_le.mpr hL)]
    have hgt : 2 * Real.pi * (N : ℝ) < y := by
      by_contra hle; push Not at hle
      have habs : |y| ≤ 2 * Real.pi * (N : ℝ) := abs_le.mpr ⟨hL.le, hle⟩
      linarith [Real.pi_pos]
    rw [ite_eq_right (not_le.mpr hgt)]
    apply realHalfBump.zero_of_le_dist
    change (1 : ℝ) ≤ |(y - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi) - 0|
    rw [sub_zero, abs_div, abs_of_pos hpi, one_le_div hpi]
    have hy_pos : 0 ≤ y := by linarith [mul_nonneg hpi.le (Nat.cast_nonneg (α := ℝ) N)]
    rw [abs_of_nonneg hy_pos] at hy
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma foelnerCutoff_eq_left_near (N : ℕ) (hN : 1 ≤ N) {y : ℝ}
    (hy : y < -(2 * Real.pi * (N : ℝ)) + Real.pi) :
    foelnerCutoff N y = realHalfBump ((y + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  dsimp only [foelnerCutoff]
  split_ifs with h1 h2
  · rfl
  · symm
    apply realHalfBump.one_of_mem_closedBall
    change |(y + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi) - 0| ≤ 1 / 2
    rw [sub_zero, abs_div, abs_of_pos hpi, div_le_iff₀ hpi, abs_of_nonneg (by linarith)]
    linarith
  · exfalso
    nlinarith [Real.pi_pos]

private lemma foelnerCutoff_eq_right_near (N : ℕ) (hN : 1 ≤ N) {y : ℝ}
    (hy : 2 * Real.pi * (N : ℝ) - Real.pi < y) :
    foelnerCutoff N y = realHalfBump ((y - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  dsimp only [foelnerCutoff]
  split_ifs with h1 h2
  · exfalso
    nlinarith [Real.pi_pos]
  · symm
    apply realHalfBump.one_of_mem_closedBall
    change |(y - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi) - 0| ≤ 1 / 2
    rw [sub_zero, abs_div, abs_of_pos hpi, div_le_iff₀ hpi, abs_of_nonpos (by linarith)]
    linarith
  · rfl

private lemma foelnerCutoff_contDiff (N : ℕ) (hN : 1 ≤ N) :
    ContDiff ℝ ∞ (foelnerCutoff N) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hL : y < -(2 * Real.pi * (N : ℝ)) + Real.pi
  · have hev : foelnerCutoff N =ᶠ[𝓝 y] fun t => realHalfBump ((t + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
      filter_upwards [Iio_mem_nhds hL] with t ht
      exact foelnerCutoff_eq_left_near N hN ht
    have hsm : ContDiffAt ℝ ∞ (fun t => realHalfBump ((t + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi))) y :=
      realHalfBump_contDiff.contDiffAt.comp y
        (((contDiffAt_id.add contDiffAt_const).div_const (2 * Real.pi)))
    exact hsm.congr_of_eventuallyEq hev
  · by_cases hR : 2 * Real.pi * (N : ℝ) - Real.pi < y
    · have hev : foelnerCutoff N =ᶠ[𝓝 y] fun t => realHalfBump ((t - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
        filter_upwards [Ioi_mem_nhds hR] with t ht
        exact foelnerCutoff_eq_right_near N hN ht
      have hsm : ContDiffAt ℝ ∞ (fun t => realHalfBump ((t - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi))) y :=
        realHalfBump_contDiff.contDiffAt.comp y
          (((contDiffAt_id.sub contDiffAt_const).div_const (2 * Real.pi)))
      exact hsm.congr_of_eventuallyEq hev
    · push Not at hL hR
      have hev : foelnerCutoff N =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (show -(2 * Real.pi * (N : ℝ)) < y by linarith)
          (show y < 2 * Real.pi * (N : ℝ) by linarith)] with t ⟨ht1, ht2⟩
        exact foelnerCutoff_eq_one N (abs_le.mpr ⟨ht1.le, ht2.le⟩)
      exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma foelnerCutoff_deriv_bdd :
    ∃ D_f : ℝ, 0 ≤ D_f ∧ ∀ (N : ℕ), 1 ≤ N → ∀ y : ℝ, |deriv (foelnerCutoff N) y| ≤ D_f := by
  obtain ⟨D, hD0, hD⟩ := realHalfBump_deriv_bdd
  refine ⟨D / (2 * Real.pi), by positivity, fun N hN y => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hL : y < -(2 * Real.pi * (N : ℝ)) + Real.pi
  · have hev : foelnerCutoff N =ᶠ[𝓝 y] fun t => realHalfBump ((t + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
      filter_upwards [Iio_mem_nhds hL] with t ht
      exact foelnerCutoff_eq_left_near N hN ht
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun t : ℝ => (t + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) (1 / (2 * Real.pi)) y := by
      simpa using ((hasDerivAt_id y).add_const (2 * Real.pi * (N : ℝ))).div_const (2 * Real.pi)
    have hd2 : HasDerivAt (fun t => realHalfBump ((t + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)))
        (deriv (realHalfBump : ℝ → ℝ) ((y + 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) * (1 / (2 * Real.pi))) y :=
      (realHalfBump_contDiff.differentiable (by simp) _).hasDerivAt.comp y hd1
    rw [hd2.deriv, abs_mul, one_div, abs_inv, abs_of_pos hpi, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hD _) hpi.le
  · by_cases hR : 2 * Real.pi * (N : ℝ) - Real.pi < y
    · have hev : foelnerCutoff N =ᶠ[𝓝 y] fun t => realHalfBump ((t - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) := by
        filter_upwards [Ioi_mem_nhds hR] with t ht
        exact foelnerCutoff_eq_right_near N hN ht
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun t : ℝ => (t - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) (1 / (2 * Real.pi)) y := by
        simpa using ((hasDerivAt_id y).sub_const (2 * Real.pi * (N : ℝ))).div_const (2 * Real.pi)
      have hd2 : HasDerivAt (fun t => realHalfBump ((t - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)))
          (deriv (realHalfBump : ℝ → ℝ) ((y - 2 * Real.pi * (N : ℝ)) / (2 * Real.pi)) * (1 / (2 * Real.pi))) y :=
        (realHalfBump_contDiff.differentiable (by simp) _).hasDerivAt.comp y hd1
      rw [hd2.deriv, abs_mul, one_div, abs_inv, abs_of_pos hpi, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hD _) hpi.le
    · push Not at hL hR
      have hev : foelnerCutoff N =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (show -(2 * Real.pi * (N : ℝ)) < y by linarith)
          (show y < 2 * Real.pi * (N : ℝ) by linarith)] with t ⟨ht1, ht2⟩
        exact foelnerCutoff_eq_one N (abs_le.mpr ⟨ht1.le, ht2.le⟩)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      positivity

/-! ### Part 2: Exact Exponential Change of Variables on a Fundamental Strip -/

private lemma complex_exp_fderiv_real (w : ℂ) :
    HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ) w :=
  (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ

private lemma det_exp_fderiv_real (w : ℂ) :
    LinearMap.det
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ).toLinearMap) =
      ‖Complex.exp w‖ ^ 2 := by
  set u : ℂ := Complex.exp w
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).toLinearMap) 0 0 = u.re := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).toLinearMap) 1 0 = u.im := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).toLinearMap) 0 1 = -u.im := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).toLinearMap) 1 1 = u.re := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma volume_complex_im_eq_const_zero (c : ℝ) :
    volume {z : ℂ | z.im = c} = 0 := by
  have hpre : {z : ℂ | z.im = c} = Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {c}) := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet]
  simp [Measure.volume_eq_prod]

private lemma volume_complex_re_eq_const_zero (c : ℝ) :
    volume {z : ℂ | z.re = c} = 0 := by
  have hpre : {z : ℂ | z.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ (univ : Set ℝ)) := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet]
  simp [Measure.volume_eq_prod]

private def expStrip (a b : ℝ) (k : ℤ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ioo a b ∧ w.im ∈ Ioo (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))}

private lemma isOpen_expStrip (a b : ℝ) (k : ℤ) : IsOpen (expStrip a b k) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma volume_real_expStrip (a b : ℝ) (hab : a ≤ b) (k : ℤ) :
    volume.real (expStrip a b k) = (b - a) * (2 * Real.pi) := by
  have hpre : expStrip a b k = Complex.measurableEquivRealProd ⁻¹'
      (Ioo a b ×ˢ Ioo (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) := by
    ext w; simp [expStrip, Complex.measurableEquivRealProd_apply]
  rw [Measure.real, hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hdiff : 2 * Real.pi * ((k : ℝ) + 1) - 2 * Real.pi * (k : ℝ) = 2 * Real.pi := by ring
  rw [hdiff, ENNReal.toReal_ofReal (by positivity)]

private lemma injOn_exp_expStrip (a b : ℝ) (k : ℤ) : InjOn Complex.exp (expStrip a b k) := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : w₁.im = w₂.im + (m : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : (m : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
      linarith [hw₁.2.1, hw₂.2.2]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [hw₁.2.2, hw₂.2.1]
  rw [hm0] at hm
  simpa using hm

private lemma exp_image_expStrip (a b : ℝ) (k : ℤ) :
    Complex.exp '' expStrip a b k =
      {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b} \ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Complex.norm_exp]; exact Real.exp_strictMono hw.1.1
    · rw [Complex.norm_exp]; exact Real.exp_strictMono hw.1.2
    · rintro ⟨him0, hre0⟩
      rw [Complex.exp_im, mul_eq_zero] at him0
      have hsin : Real.sin w.im = 0 := him0.resolve_left (Real.exp_pos _).ne'
      rw [Complex.exp_re] at hre0
      have hcos : 0 ≤ Real.cos w.im := nonneg_of_mul_nonneg_right hre0 (Real.exp_pos _)
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      have hcos_val : Real.cos ((m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := by
        rw [Real.cos_int_mul_pi]
      rw [← hm, hcos_val] at hcos
      have heven : Even m := by
        rcases Int.even_or_odd m with he | ho
        · exact he
        · exfalso
          have hneg : (-1 : ℝ) ^ m = -1 := by
            obtain ⟨j, rfl⟩ := ho
            rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul, zpow_two]
            norm_num
          linarith
      obtain ⟨j, rfl⟩ := heven
      have hm_eq : w.im = 2 * Real.pi * (j : ℝ) := by
        push_cast at hm; linarith
      rcases hw with ⟨_, hw_im1, hw_im2⟩
      rw [hm_eq] at hw_im1 hw_im2
      have hpi : 0 < 2 * Real.pi := by positivity
      have hkj1 : (k : ℝ) < (j : ℝ) := by nlinarith [hw_im1]
      have hkj2 : (j : ℝ) < (k : ℝ) + 1 := by nlinarith [hw_im2]
      have hkj1' : k < j := by exact_mod_cast hkj1
      have hkj2' : j < k + 1 := by exact_mod_cast hkj2
      omega
  · rintro ⟨⟨hlo, hhi⟩, hnot_ray⟩
    have hz_pos : 0 < ‖z‖ := lt_trans (Real.exp_pos a) hlo
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have harg_ne0 : Complex.arg z ≠ 0 := by
      intro h0
      apply hnot_ray
      have h1 := (Complex.arg_eq_zero_iff (z := z)).mp h0
      exact ⟨h1.2, h1.1⟩
    let θ : ℝ := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hθ_in : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp only [θ]
      split_ifs with hp
      · exact ⟨hp, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩
      · have hlt0 : Complex.arg z < 0 := lt_of_le_of_ne (not_lt.mp hp) harg_ne0
        have hgt := Complex.neg_pi_lt_arg z
        exact ⟨by linarith, by linarith⟩
    let w : ℂ := ⟨Real.log ‖z‖, 2 * Real.pi * (k : ℝ) + θ⟩
    refine ⟨w, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · change a < Real.log ‖z‖
      rw [Real.lt_log_iff_exp_lt hz_pos]; exact hlo
    · change Real.log ‖z‖ < b
      rw [Real.log_lt_iff_lt_exp hz_pos]; exact hhi
    · change 2 * Real.pi * (k : ℝ) < 2 * Real.pi * (k : ℝ) + θ; linarith [hθ_in.1]
    · change 2 * Real.pi * (k : ℝ) + θ < 2 * Real.pi * ((k : ℝ) + 1); linarith [hθ_in.2]
    · have hw_split : w = (Real.log ‖z‖ : ℂ) + ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [w]
      rw [hw_split, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz_pos]
      have hexp_im : Complex.exp (((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) * I) =
          Complex.exp ((Complex.arg z : ℂ) * I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        dsimp only [θ]
        split_ifs with hp
        · refine ⟨k, ?_⟩; push_cast; ring
        · refine ⟨k + 1, ?_⟩; push_cast; ring
      rw [hexp_im]
      exact Complex.norm_mul_exp_arg_mul_I z

/-- Exact change of variables on a single fundamental strip `expStrip a b k`:
for any function `F : ℂ → ℝ` vanishing outside `{Real.exp a < ‖z‖ < Real.exp b}`,
`∫ w in expStrip a b k, ‖Complex.exp w‖ ^ 2 * F (Complex.exp w) = ∫ z : ℂ, F z`. -/
private lemma setIntegral_expStrip_eq_integral {a b : ℝ} (k : ℤ) {F : ℂ → ℝ}
    (hsupp : ∀ z : ℂ, ¬ (Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b) → F z = 0) :
    (∫ w in expStrip a b k, ‖Complex.exp w‖ ^ 2 * F (Complex.exp w)) = ∫ z : ℂ, F z := by
  have hmeas : MeasurableSet (expStrip a b k) := (isOpen_expStrip a b k).measurableSet
  have hf' : ∀ w ∈ expStrip a b k,
      HasFDerivWithinAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)
        (expStrip a b k) w := fun w _ => (complex_exp_fderiv_real w).hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) hmeas hf' (injOn_exp_expStrip a b k) F
  have hlhs_eq : (∫ w in expStrip a b k, ‖Complex.exp w‖ ^ 2 * F (Complex.exp w)) =
      ∫ z in Complex.exp '' expStrip a b k, F z := by
    rw [hcov]
    refine setIntegral_congr_fun hmeas fun w _ => ?_
    change ‖Complex.exp w‖ ^ 2 * F (Complex.exp w) =
      |LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ).toLinearMap)| *
        F (Complex.exp w)
    rw [det_exp_fderiv_real w, abs_of_nonneg (sq_nonneg _)]
  rw [hlhs_eq, exp_image_expStrip a b k]
  let Ann : Set ℂ := {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b}
  let Ray : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}
  have hRay0 : volume Ray = 0 :=
    measure_mono_null (fun z hz => hz.1) (volume_complex_im_eq_const_zero 0)
  have hae : (Ann \ Ray : Set ℂ) =ᵐ[volume] Ann :=
    MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hRay0)
  rw [MeasureTheory.setIntegral_congr_set hae]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hsupp z hz

/-- Conformal invariance of the Dirichlet energy integrand under `Complex.exp`. -/
private lemma grad_sq_comp_exp {φ : ℂ → ℝ} {w : ℂ} (hdiff : DifferentiableAt ℝ φ (Complex.exp w)) :
    (fderiv ℝ (φ ∘ Complex.exp) w 1) ^ 2 + (fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 =
      ‖Complex.exp w‖ ^ 2 *
        ((fderiv ℝ φ (Complex.exp w) 1) ^ 2 + (fderiv ℝ φ (Complex.exp w) I) ^ 2) := by
  have hcomp : HasFDerivAt (φ ∘ Complex.exp)
      ((fderiv ℝ φ (Complex.exp w)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp w)).restrictScalars ℝ)) w :=
    hdiff.hasFDerivAt.comp w (complex_exp_fderiv_real w)
  rw [hcomp.fderiv]
  set u : ℂ := Complex.exp w
  set L : ℂ →L[ℝ] ℝ := fderiv ℝ φ u
  have h1 : (L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ)) 1 =
      u.re * L 1 + u.im * L I := by
    change L ((1 : ℂ) * u) = _
    rw [one_mul]
    have hu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hI : (L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ)) I =
      -u.im * L 1 + u.re * L I := by
    change L (I * u) = _
    have hu : I * u = (-u.im) • (1 : ℂ) + u.re • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h1, hI, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-! ### Part 3: `ℤ`-Amenability Følner Averaging + Module 9a Zero-Capacity Stability -/

set_option maxHeartbeats 1200000 in
/-- Core Følner averaging lemma: if `∫ (|∇ ψ|² - Q(exp w) |exp w|² ψ²) ≥ 0` on all smooth
compactly supported `ψ` supported in `{w | w.re < B}`, then `∫ (|∇ φ|² - Q(z) φ²) ≥ 0` for all
smooth compactly supported `φ` supported in `{z | z ≠ 0 ∧ ‖z‖ < Real.exp B}`. -/
private lemma punctured_stability_of_exp_halfplane_stability {B : ℝ} {Q : ℂ → ℝ}
    (hQ : ContinuousOn Q (ball (0 : ℂ) (Real.exp B) \ {(0 : ℂ)}))
    (hstab : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {w : ℂ | w.re < B} →
      0 ≤ ∫ w : ℂ, (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
        Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ ball (0 : ℂ) (Real.exp B) \ {(0 : ℂ)}) :
    0 ≤ ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2 := by
  by_cases hempty : tsupport φ = ∅
  · have hφ0 : φ = 0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty z)
    subst hφ0
    simp
  have hne : (tsupport φ).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  -- Compact radial bounds `0 < r_min ≤ ‖z‖ ≤ r_max < Real.exp B` on `tsupport φ`!
  obtain ⟨z_min, hz_min, hmin_le⟩ := hφ_c.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨z_max, hz_max, hmax_ge⟩ := hφ_c.exists_isMaxOn hne continuous_norm.continuousOn
  have hr_min_pos : 0 < ‖z_min‖ := norm_pos_iff.mpr (hφ_sub hz_min).2
  have hr_max_lt : ‖z_max‖ < Real.exp B := mem_ball_zero_iff.mp (hφ_sub hz_max).1
  have hr_min_le_max : ‖z_min‖ ≤ ‖z_max‖ := hmin_le hz_max
  let a : ℝ := Real.log ‖z_min‖ - 1
  let b : ℝ := (Real.log ‖z_max‖ + B) / 2
  have hlog_max_lt : Real.log ‖z_max‖ < B :=
    (Real.log_lt_iff_lt_exp (lt_of_lt_of_le hr_min_pos hr_min_le_max)).mpr hr_max_lt
  have hlog_min_le : Real.log ‖z_min‖ ≤ Real.log ‖z_max‖ :=
    Real.log_le_log hr_min_pos hr_min_le_max
  have ha_lt_log_min : a < Real.log ‖z_min‖ := by dsimp [a]; linarith
  have hlog_max_lt_b : Real.log ‖z_max‖ < b := by dsimp [b]; linarith
  have hb_lt_B : b < B := by dsimp [b]; linarith
  have hab : a ≤ b := by linarith
  have htsupp_ann : ∀ z ∈ tsupport φ, Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b := fun z hz => by
    have h1 : ‖z_min‖ ≤ ‖z‖ := hmin_le hz
    have h2 : ‖z‖ ≤ ‖z_max‖ := hmax_ge hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr_min_pos h1
    constructor
    · calc Real.exp a < Real.exp (Real.log ‖z_min‖) := Real.exp_strictMono ha_lt_log_min
        _ = ‖z_min‖ := Real.exp_log hr_min_pos
        _ ≤ ‖z‖ := h1
    · calc ‖z‖ ≤ ‖z_max‖ := h2
        _ = Real.exp (Real.log ‖z_max‖) := (Real.exp_log (lt_of_lt_of_le hr_min_pos hr_min_le_max)).symm
        _ < Real.exp b := Real.exp_strictMono hlog_max_lt_b
  -- Uniform bounds on `φ`, `∇φ`, `Q` over `K_ann := {z | Real.exp a ≤ ‖z‖ ≤ Real.exp b}`!
  let K_ann : Set ℂ := closedBall (0 : ℂ) (Real.exp b) \ ball (0 : ℂ) (Real.exp a)
  have hK_comp : IsCompact K_ann := (isCompact_closedBall (0 : ℂ) (Real.exp b)).diff isOpen_ball
  have hK_sub : K_ann ⊆ ball (0 : ℂ) (Real.exp B) \ {(0 : ℂ)} := by
    intro z ⟨hz_hi, hz_lo⟩
    rw [mem_closedBall_zero_iff] at hz_hi
    rw [mem_ball_zero_iff, not_lt] at hz_lo
    refine ⟨mem_ball_zero_iff.mpr (hz_hi.trans_lt (Real.exp_strictMono hb_lt_B)), fun hz0 => ?_⟩
    rw [hz0, norm_zero] at hz_lo
    linarith [Real.exp_pos a]
  obtain ⟨Mφ, hMφ0, hMφ⟩ : ∃ M ≥ 0, ∀ z : ℂ, |φ z| ≤ M := by
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφ_c
    exact ⟨max 0 M, le_max_left _ _, fun z =>
      (show |φ z| ≤ M by simpa [Real.norm_eq_abs] using hM z).trans (le_max_right _ _)⟩
  obtain ⟨Mgrad, hMgrad0, hMgrad⟩ : ∃ M ≥ 0, ∀ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 ≤ M := by
    have hc : Continuous (fun z : ℂ => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
    have hsp : HasCompactSupport (fun z : ℂ => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2) :=
      HasCompactSupport.intro hφ_c fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ hz]; simp
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hsp
    exact ⟨max 0 M, le_max_left _ _, fun z =>
      (le_abs_self _).trans ((show |(fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2| ≤ M by
        simpa [Real.norm_eq_abs] using hM z).trans (le_max_right _ _))⟩
  obtain ⟨MQ, hMQ0, hMQ⟩ : ∃ M ≥ 0, ∀ z ∈ K_ann, |Q z| ≤ M := by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hQ.mono hK_sub)
    exact ⟨max 0 M, le_max_left _ _, fun z hz =>
      (show |Q z| ≤ M by simpa [Real.norm_eq_abs] using hM z hz).trans (le_max_right _ _)⟩
  obtain ⟨D_f, hDf0, hDf⟩ := foelnerCutoff_deriv_bdd
  -- For any `N ≥ 1`, build `ψ_N w = foelnerCutoff N w.im * φ (Complex.exp w)` and bound its integral!
  let Iφ : ℝ := ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2
  let M_bd : ℝ := 2 * Real.exp (2 * b) * Mgrad + 2 * D_f ^ 2 * Mφ ^ 2 + Real.exp (2 * b) * MQ * Mφ ^ 2
  have hMbd_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
  let C_bd : ℝ := 2 * ((b - a) * (2 * Real.pi) * M_bd)
  have hmain (N : ℕ) (hN : 1 ≤ N) : 0 ≤ (2 * (N : ℝ)) * Iφ + C_bd := by
    let ψ : ℂ → ℝ := fun w => foelnerCutoff N w.im * φ (Complex.exp w)
    have hψ_sm : ContDiff ℝ ∞ ψ :=
      ((foelnerCutoff_contDiff N hN).comp Complex.imCLM.contDiff).mul
        (hφ.comp ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ))
    let Rect : Set ℂ := {w : ℂ | w.re ∈ Icc a b ∧ w.im ∈ Icc (-(2 * Real.pi * ((N : ℝ) + 1))) (2 * Real.pi * ((N : ℝ) + 1))}
    have hRect_comp : IsCompact Rect := by
      have heq : Rect = Complex.equivRealProdCLM.symm ''
          (Icc a b ×ˢ Icc (-(2 * Real.pi * ((N : ℝ) + 1))) (2 * Real.pi * ((N : ℝ) + 1))) := by
        ext w; constructor
        · intro hw
          refine ⟨(w.re, w.im), hw, ?_⟩
          exact Complex.equivRealProdCLM.symm_apply_apply w
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          exact ⟨by simpa using hx, by simpa using hy⟩
      rw [heq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hψ_supp_sub : Function.support ψ ⊆ Rect := by
      intro w hw
      rw [Function.mem_support] at hw
      have hφ_ne : φ (Complex.exp w) ≠ 0 := fun h0 => hw (by simp [ψ, h0])
      have hχ_ne : foelnerCutoff N w.im ≠ 0 := fun h0 => hw (by simp [ψ, h0])
      have hexp_ts : Complex.exp w ∈ tsupport φ := subset_tsupport φ hφ_ne
      obtain ⟨hlo, hhi⟩ := htsupp_ann _ hexp_ts
      rw [Complex.norm_exp] at hlo hhi
      have hre : w.re ∈ Icc a b := ⟨(Real.exp_lt_exp.mp hlo).le, (Real.exp_lt_exp.mp hhi).le⟩
      have him : w.im ∈ Icc (-(2 * Real.pi * ((N : ℝ) + 1))) (2 * Real.pi * ((N : ℝ) + 1)) := by
        by_contra hnot
        have habs : 2 * Real.pi * ((N : ℝ) + 1) ≤ |w.im| := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨(abs_le.mp hlt.le).1, (abs_le.mp hlt.le).2⟩
        exact hχ_ne (foelnerCutoff_eq_zero N habs)
      exact ⟨hre, him⟩
    have hψ_c : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hRect_comp hψ_supp_sub
    have hψ_ts_sub : tsupport ψ ⊆ Rect := closure_minimal hψ_supp_sub hRect_comp.isClosed
    have hψ_half : tsupport ψ ⊆ {w : ℂ | w.re < B} := fun w hw =>
      lt_of_le_of_lt (hψ_ts_sub hw).1.2 hb_lt_B
    have hstab_ψ := hstab ψ hψ_sm hψ_c hψ_half
    let G : ℂ → ℝ := fun w =>
      (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 - Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2
    have hG_int : Integrable G := by
      have hg1 : Integrable (fun w : ℂ => (fderiv ℝ ψ w 1) ^ 2) :=
        (((hψ_sm.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hψ_c fun w hw => by
            change (fderiv ℝ ψ w 1) ^ 2 = 0; rw [fderiv_of_notMem_tsupport ℝ hw]; simp)
      have hgI : Integrable (fun w : ℂ => (fderiv ℝ ψ w I) ^ 2) :=
        (((hψ_sm.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hψ_c fun w hw => by
            change (fderiv ℝ ψ w I) ^ 2 = 0; rw [fderiv_of_notMem_tsupport ℝ hw]; simp)
      have hpot : Integrable (fun w : ℂ => Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) := by
        have hcont_on : ContinuousOn (fun w : ℂ => Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) (tsupport ψ) := by
          have hQcomp : ContinuousOn (fun w : ℂ => Q (Complex.exp w)) (tsupport ψ) :=
            hQ.comp Complex.continuous_exp.continuousOn fun w hw => by
              have hre := (hψ_ts_sub hw).1
              refine ⟨?_, Complex.exp_ne_zero w⟩
              rw [mem_ball_zero_iff, Complex.norm_exp]
              exact Real.exp_strictMono (lt_of_le_of_lt hre.2 hb_lt_B)
          exact (hQcomp.mul (Complex.continuous_exp.norm.pow 2).continuousOn).mul
            (hψ_sm.continuous.pow 2).continuousOn
        have hsp : Function.support (fun w : ℂ => Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) ⊆ tsupport ψ := by
          intro w hw; by_contra hnot
          have : ψ w = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hw (by simp [this])
        exact (hcont_on.integrableOn_compact hψ_c).integrable_of_forall_notMem_eq_zero fun w hw =>
          by_contra fun hne => hw (hsp hne)
      exact (hg1.add hgI).sub hpot
    -- Decompose `∫ G` over the `2N + 2` disjoint open strips `expStrip a b k` (`k ∈ Ico (-N-1) (N+1)`)!
    let Ks : Finset ℤ := Finset.Ico (-(N : ℤ) - 1) ((N : ℤ) + 1)
    let U_all : Set ℂ := ⋃ k ∈ Ks, expStrip a b k
    have hG_zero_out : ∀ w ∉ Rect, G w = 0 := fun w hw => by
      have hnot_ts : w ∉ tsupport ψ := fun hts => hw (hψ_ts_sub hts)
      have hψ0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
      have hfd0 : fderiv ℝ ψ w = 0 := fderiv_of_notMem_tsupport ℝ hnot_ts
      simp [G, hψ0, hfd0]
    have hRect_ae_sub : (Rect : Set ℂ) ≤ᵐ[volume] U_all := by
      -- `Rect \ U_all` is covered by the finitely many boundary lines `w.re = a`, `w.re = b`, and `w.im = 2π k`!
      let Bad : Set ℂ := {w : ℂ | w.re = a} ∪ {w : ℂ | w.re = b} ∪
        ⋃ k ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1), {w : ℂ | w.im = 2 * Real.pi * (k : ℝ)}
      have hBad0 : volume Bad = 0 := by
        refine measure_union_null (measure_union_null (volume_complex_re_eq_const_zero a)
          (volume_complex_re_eq_const_zero b)) ?_
        exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun k _ =>
          volume_complex_im_eq_const_zero _
      have hsub : Rect \ U_all ⊆ Bad := by
        intro w ⟨hwR, hwU⟩
        by_cases hra : w.re = a
        · exact Or.inl (Or.inl hra)
        by_cases hrb : w.re = b
        · exact Or.inl (Or.inr hrb)
        have hre_ioo : w.re ∈ Ioo a b := ⟨lt_of_le_of_ne hwR.1.1 (Ne.symm hra), lt_of_le_of_ne hwR.1.2 hrb⟩
        right
        -- Check if `w.im = 2π k` for some `k ∈ Icc (-N-1) (N+1)`
        let k : ℤ := ⌊w.im / (2 * Real.pi)⌋
        have hpi : 0 < 2 * Real.pi := by positivity
        have hk_le : (k : ℝ) ≤ w.im / (2 * Real.pi) := Int.floor_le _
        have hk_lt : w.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : 2 * Real.pi * (k : ℝ) ≤ w.im := by
          have := (le_div_iff₀ hpi).mp hk_le; linarith
        have h2 : w.im < 2 * Real.pi * ((k : ℝ) + 1) := by
          have := (div_lt_iff₀ hpi).mp hk_lt; linarith
        have hk_lo : -(N : ℤ) - 1 ≤ k := by
          have hlow : (-(N : ℤ) - 1 : ℝ) ≤ w.im / (2 * Real.pi) := by
            rw [le_div_iff₀ hpi]; push_cast; linarith [hwR.2.1]
          exact Int.le_floor.mpr (by exact_mod_cast hlow)
        by_cases heq_top : w.im = 2 * Real.pi * ((N : ℝ) + 1)
        · refine mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
          change w.im = 2 * Real.pi * (((N : ℤ) + 1 : ℤ) : ℝ)
          push_cast; exact heq_top
        · have hk_hi : k < (N : ℤ) + 1 := by
            have hlt_top : w.im < 2 * Real.pi * ((N : ℝ) + 1) := lt_of_le_of_ne hwR.2.2 heq_top
            have hdiv_lt : w.im / (2 * Real.pi) < (((N : ℤ) + 1 : ℤ) : ℝ) := by
              rw [div_lt_iff₀ hpi]; push_cast; linarith
            exact_mod_cast (hk_le.trans_lt hdiv_lt)
          have hk_mem : k ∈ Ks := Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩
          by_cases hkeq : w.im = 2 * Real.pi * (k : ℝ)
          · exact mem_biUnion (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi.le⟩) hkeq
          · exfalso
            exact hwU (mem_biUnion hk_mem ⟨hre_ioo, ⟨lt_of_le_of_ne h1 (Ne.symm hkeq), h2⟩⟩)
      have hdiff0 : volume (Rect \ U_all) = 0 := measure_mono_null hsub hBad0
      rw [MeasureTheory.ae_le_set]; exact hdiff0
    have hG_int_eq : (∫ w : ℂ, G w) = ∑ k ∈ Ks, ∫ w in expStrip a b k, G w := by
      have hU_sub_Rect : U_all ⊆ Rect := by
        intro w hw
        obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.mp hw
        have hk' := Finset.mem_Ico.mp hk
        have hk1 : -(N : ℝ) - 1 ≤ (k : ℝ) := by
          have : (-(N : ℤ) - 1 : ℤ) ≤ k := hk'.1
          exact_mod_cast this
        have hk2 : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by
          have : k + 1 ≤ (N : ℤ) + 1 := hk'.2
          exact_mod_cast this
        have hpi : 0 < 2 * Real.pi := by positivity
        exact ⟨⟨hwk.1.1.le, hwk.1.2.le⟩, ⟨by nlinarith [hwk.2.1, hk1, hpi], by nlinarith [hwk.2.2, hk2, hpi]⟩⟩
      have hEq_set : (U_all : Set ℂ) =ᵐ[volume] Rect := by
        rw [MeasureTheory.ae_eq_set]
        exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hU_sub_Rect ▸ subset_rfl) measure_empty,
          MeasureTheory.ae_le_set.mp hRect_ae_sub⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_out, ← setIntegral_congr_set hEq_set]
      refine MeasureTheory.integral_biUnion_finset Ks (fun k _ => (isOpen_expStrip a b k).measurableSet)
        ?_ (fun k _ => hG_int.integrableOn)
      intro k₁ _ k₂ _ hne
      change Disjoint (expStrip a b k₁) (expStrip a b k₂)
      rw [Set.disjoint_left]
      intro w hw1 hw2
      have hpi : 0 < 2 * Real.pi := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
        nlinarith [hw1.2.2, hw2.2.1]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [hw2.2.2, hw1.2.1]
    -- On every bulk strip `k ∈ Ico (-N) N`, `∫_{expStrip a b k} G = Iφ`!
    let Ks_bulk : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
    have hbulk_eq : ∀ k ∈ Ks_bulk, (∫ w in expStrip a b k, G w) = Iφ := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hk1 : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
      have hk2 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk'.2
      have hpi : 0 < 2 * Real.pi := by positivity
      have hcongr : ∀ w ∈ expStrip a b k,
          G w = ‖Complex.exp w‖ ^ 2 *
            ((fderiv ℝ φ (Complex.exp w) 1) ^ 2 + (fderiv ℝ φ (Complex.exp w) I) ^ 2 -
              Q (Complex.exp w) * (φ (Complex.exp w)) ^ 2) := by
        intro w hw
        have hψ_eq : ψ =ᶠ[𝓝 w] φ ∘ Complex.exp := by
          filter_upwards [(isOpen_expStrip a b k).mem_nhds hw] with ζ hζ
          have habs : |ζ.im| ≤ 2 * Real.pi * (N : ℝ) := abs_le.mpr ⟨by nlinarith [hζ.2.1], by nlinarith [hζ.2.2]⟩
          change foelnerCutoff N ζ.im * φ (Complex.exp ζ) = φ (Complex.exp ζ)
          rw [foelnerCutoff_eq_one N habs, one_mul]
        have hval : ψ w = φ (Complex.exp w) := hψ_eq.self_of_nhds
        have hfd : fderiv ℝ ψ w = fderiv ℝ (φ ∘ Complex.exp) w := hψ_eq.fderiv_eq
        dsimp only [G]
        rw [hval, hfd, grad_sq_comp_exp (hφ.differentiable (by simp) (Complex.exp w))]
        ring
      rw [setIntegral_congr_fun (isOpen_expStrip a b k).measurableSet hcongr]
      dsimp only [Iφ]
      exact setIntegral_expStrip_eq_integral (a := a) (b := b) k
        (F := fun z : ℂ => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)
        fun z hz => by
          have hnot_ts : z ∉ tsupport φ := fun hts => hz (htsupp_ann z hts)
          have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
          have hfd0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot_ts
          simp [hφ0, hfd0]
    -- On the two boundary strips `k = -N-1` and `k = N`, `∫_{expStrip a b k} G ≤ (b - a) * 2π * M_bd`!
    have hbd_strip (k : ℤ) : (∫ w in expStrip a b k, G w) ≤ (b - a) * (2 * Real.pi) * M_bd := by
      have hpt : ∀ w ∈ expStrip a b k, G w ≤ M_bd := by
        intro w hw
        have hχb := foelnerCutoff_bounds N w.im
        have hχd : ContDiffAt ℝ ∞ (fun ζ : ℂ => foelnerCutoff N ζ.im) w :=
          (foelnerCutoff_contDiff N hN).contDiffAt.comp w Complex.imCLM.contDiff.contDiffAt
        have hφe_d : DifferentiableAt ℝ (φ ∘ Complex.exp) w :=
          (hφ.differentiable (by simp) _).comp w (complex_exp_fderiv_real w).differentiableAt
        have hprod : HasFDerivAt ψ
            (foelnerCutoff N w.im • fderiv ℝ (φ ∘ Complex.exp) w +
              φ (Complex.exp w) • fderiv ℝ (fun ζ : ℂ => foelnerCutoff N ζ.im) w) w :=
          (hχd.differentiableAt (by simp)).hasFDerivAt.mul hφe_d.hasFDerivAt
        have hχ_fd (v : ℂ) : fderiv ℝ (fun ζ : ℂ => foelnerCutoff N ζ.im) w v =
            deriv (foelnerCutoff N) w.im * v.im := by
          have h1 : HasFDerivAt (fun ζ : ℂ => foelnerCutoff N ζ.im)
              (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (foelnerCutoff N) w.im))).comp Complex.imCLM) w :=
            ((foelnerCutoff_contDiff N hN).differentiable (by simp) w.im).hasDerivAt.hasFDerivAt.comp w
              Complex.imCLM.hasFDerivAt
          rw [h1.fderiv]; simp [smul_eq_mul, mul_comm]
        have hψ1 : fderiv ℝ ψ w 1 = foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w 1 := by
          rw [hprod.fderiv]; simp [hχ_fd 1]
        have hψI : fderiv ℝ ψ w I =
            foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w I +
              φ (Complex.exp w) * deriv (foelnerCutoff N) w.im := by
          rw [hprod.fderiv]; simp [hχ_fd I]
        have hnorm_sq : ‖Complex.exp w‖ ^ 2 ≤ Real.exp (2 * b) := by
          rw [Complex.norm_exp, ← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by push_cast; linarith [hw.1.2])
        have hgrad_e : (fderiv ℝ (φ ∘ Complex.exp) w 1) ^ 2 + (fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 ≤
            Real.exp (2 * b) * Mgrad := by
          rw [grad_sq_comp_exp (hφ.differentiable (by simp) _)]
          exact mul_le_mul hnorm_sq (hMgrad _) (by positivity) (by positivity)
        have hsq1 : (fderiv ℝ ψ w 1) ^ 2 ≤ (fderiv ℝ (φ ∘ Complex.exp) w 1) ^ 2 := by
          rw [hψ1, mul_pow]
          have hle1 : (foelnerCutoff N w.im) ^ 2 ≤ 1 := by nlinarith [hχb.1, hχb.2]
          nlinarith [sq_nonneg (fderiv ℝ (φ ∘ Complex.exp) w 1)]
        have hsqI : (fderiv ℝ ψ w I) ^ 2 ≤
            2 * (fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 + 2 * (D_f ^ 2 * Mφ ^ 2) := by
          rw [hψI]
          have h2ab : (foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w I +
              φ (Complex.exp w) * deriv (foelnerCutoff N) w.im) ^ 2 ≤
              2 * (foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 +
              2 * (φ (Complex.exp w) * deriv (foelnerCutoff N) w.im) ^ 2 := by
            nlinarith [sq_nonneg (foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w I -
              φ (Complex.exp w) * deriv (foelnerCutoff N) w.im)]
          have hA : (foelnerCutoff N w.im * fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 ≤
              (fderiv ℝ (φ ∘ Complex.exp) w I) ^ 2 := by
            have hle1 : (foelnerCutoff N w.im) ^ 2 ≤ 1 := by nlinarith [hχb.1, hχb.2]
            rw [mul_pow]; nlinarith [hle1, sq_nonneg (fderiv ℝ (φ ∘ Complex.exp) w I)]
          have hB : (φ (Complex.exp w) * deriv (foelnerCutoff N) w.im) ^ 2 ≤ D_f ^ 2 * Mφ ^ 2 := by
            have h1 : |φ (Complex.exp w) * deriv (foelnerCutoff N) w.im| ≤ D_f * Mφ := by
              rw [abs_mul, mul_comm]
              exact mul_le_mul (hDf N hN w.im) (hMφ _) (abs_nonneg _) hDf0
            calc (φ (Complex.exp w) * deriv (foelnerCutoff N) w.im) ^ 2
                = |φ (Complex.exp w) * deriv (foelnerCutoff N) w.im| ^ 2 := (sq_abs _).symm
              _ ≤ (D_f * Mφ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = D_f ^ 2 * Mφ ^ 2 := mul_pow _ _ _
          linarith
        have hKann : Complex.exp w ∈ K_ann := by
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall_zero_iff, Complex.norm_exp]
            exact Real.exp_le_exp.mpr hw.1.2.le
          · rw [mem_ball_zero_iff, Complex.norm_exp, not_lt]
            exact Real.exp_le_exp.mpr hw.1.1.le
        have hpot_le : -(Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) ≤
            Real.exp (2 * b) * MQ * Mφ ^ 2 := by
          have hψ_sq : (ψ w) ^ 2 ≤ Mφ ^ 2 := by
            have h1 : |ψ w| ≤ Mφ := by
              dsimp only [ψ]; rw [abs_mul, abs_of_nonneg hχb.1]
              calc foelnerCutoff N w.im * |φ (Complex.exp w)| ≤ 1 * Mφ :=
                    mul_le_mul hχb.2 (hMφ _) (abs_nonneg _) zero_le_one
                _ = Mφ := one_mul _
            calc (ψ w) ^ 2 = |ψ w| ^ 2 := (sq_abs _).symm
              _ ≤ Mφ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          have hQabs : -Q (Complex.exp w) ≤ MQ := by
            have := (abs_le.mp (hMQ _ hKann)).1; linarith
          calc -(Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2)
              = (-Q (Complex.exp w)) * (‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) := by ring
            _ ≤ MQ * (Real.exp (2 * b) * Mφ ^ 2) :=
                mul_le_mul hQabs (mul_le_mul hnorm_sq hψ_sq (sq_nonneg _) (by positivity))
                  (by positivity) hMQ0
            _ = Real.exp (2 * b) * MQ * Mφ ^ 2 := by ring
        dsimp only [G, M_bd]
        nlinarith [sq_nonneg (fderiv ℝ (φ ∘ Complex.exp) w 1)]
      have hmeas_lt : volume (expStrip a b k) ≠ ⊤ := by
        have hpre : expStrip a b k = Complex.measurableEquivRealProd ⁻¹'
            (Ioo a b ×ˢ Ioo (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) := by
          ext w; simp [expStrip, Complex.measurableEquivRealProd_apply]
        rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hle := setIntegral_mono_on hG_int.integrableOn
        (integrableOn_const (hs := hmeas_lt)) (isOpen_expStrip a b k).measurableSet hpt
      rw [setIntegral_const, smul_eq_mul, volume_real_expStrip a b hab k] at hle
      exact hle
    -- Split `Ks = insert (-N-1) (insert N Ks_bulk)`!
    have hKs_split : Ks = insert (-(N : ℤ) - 1) (insert (N : ℤ) Ks_bulk) := by
      ext k; simp only [Ks, Ks_bulk, Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : (-(N : ℤ) - 1) ∉ insert (N : ℤ) Ks_bulk := by
      simp only [Ks_bulk, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot2 : (N : ℤ) ∉ Ks_bulk := by
      simp only [Ks_bulk, Finset.mem_Ico]; omega
    rw [hG_int_eq, hKs_split, Finset.sum_insert hnot1, Finset.sum_insert hnot2] at hstab_ψ
    have hbulk_sum : ∑ k ∈ Ks_bulk, ∫ w in expStrip a b k, G w = (2 * (N : ℝ)) * Iφ := by
      rw [Finset.sum_congr rfl hbulk_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard : Ks_bulk.card = 2 * N := by
        dsimp [Ks_bulk]; rw [Int.card_Ico]; omega
      rw [hcard]; push_cast; ring
    rw [hbulk_sum] at hstab_ψ
    have hb1 := hbd_strip (-(N : ℤ) - 1)
    have hb2 := hbd_strip (N : ℤ)
    dsimp only [C_bd]
    linarith
  -- Let `N → ∞`: `0 ≤ 2 N * Iφ + C_bd` for all `N ≥ 1` forces `0 ≤ Iφ`!
  by_contra hneg
  push Not at hneg
  obtain ⟨m, hm⟩ := exists_nat_gt (C_bd / (2 * (-Iφ)))
  have hm1 : C_bd / (2 * (-Iφ)) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpos : 0 < 2 * (-Iφ) := by linarith
  have hlt := (div_lt_iff₀ hpos).mp hm1
  have hge := hmain (m + 1) (Nat.succ_pos m)
  linarith

/-- **`ℤ`-Amenability + Zero-Capacity Filled-Disk Stability**:
if a planar Jacobi form on `{w : ℂ | w.re < log r₀}` (the universal cover of `ball 0 r₀ \ {0}`
via `Complex.exp`) is nonnegative on all smooth compactly supported tests, then the planar Jacobi
form on the **FILLED** disk `ball 0 r₀` (including tests nonzero at `0`!) is nonnegative! -/
theorem punctured_disk_stability_of_exp_cover_stability {r₀ : ℝ} (hr₀ : 0 < r₀) {Q : ℂ → ℝ}
    (hQ : ContinuousOn Q (ball (0 : ℂ) r₀))
    (hstab : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {w : ℂ | w.re < Real.log r₀} →
      0 ≤ ∫ w : ℂ, (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
        Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ ball (0 : ℂ) r₀) :
    0 ≤ ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2 := by
  refine zero_capacity_punctured_stability_plane isOpen_ball (mem_ball_self hr₀) hQ ?_ hφ hφ_c hφ_sub
  intro ψ hψ hψ_c hψ_sub
  have hexp_eq : Real.exp (Real.log r₀) = r₀ := Real.exp_log hr₀
  exact punctured_stability_of_exp_halfplane_stability
    (B := Real.log r₀) (by rw [hexp_eq]; exact hQ.mono Set.sdiff_subset) hstab hψ hψ_c
    (by rwa [hexp_eq])

/-- **`ℤ`-Amenability + Zero-Capacity Entire-Plane Stability**:
if a planar Jacobi form pulled back along `Complex.exp : ℂ → ℂ \ {0}` is nonnegative on all
smooth compactly supported tests on `ℂ`, then the planar Jacobi form on **ALL OF `ℂ`** (including
tests nonzero at `0`!) is nonnegative! -/
theorem punctured_plane_stability_of_exp_cover_stability {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hstab : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      0 ≤ ∫ w : ℂ, (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
        Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ) :
    0 ≤ ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2 := by
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R > 0, tsupport φ ⊆ ball (0 : ℂ) R := by
    obtain ⟨R, hR⟩ := hφ_c.isBounded.subset_ball (0 : ℂ)
    exact ⟨max 1 R, by positivity, hR.trans (ball_subset_ball (le_max_right _ _))⟩
  exact punctured_disk_stability_of_exp_cover_stability hR_pos hQ.continuousOn
    (fun ψ hψ hψ_c _ => hstab ψ hψ hψ_c) hφ hφ_c hR_sub

/-! ### Part 4: Conformal Scaling of `jacobiPotentialDensity` Under `w ↦ Complex.exp (w₀ + w)` -/

private lemma harmonicAt_comp_exp_add {f : ℂ → ℝ} {w₀ w : ℂ}
    (hf : InnerProductSpace.HarmonicAt f (Complex.exp (w₀ + w))) :
    InnerProductSpace.HarmonicAt (fun ζ => f (Complex.exp (w₀ + ζ))) w := by
  obtain ⟨r, hr_pos, hr_harm⟩ := Metric.mem_nhds_iff.mp hf.eventually
  obtain ⟨F, hF_an, hF_eq⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hr_harm
  have hg_an : AnalyticAt ℂ (fun ζ => Complex.exp (w₀ + ζ)) w :=
    (analyticAt_const.add analyticAt_id).cexp
  have hcomp_an : AnalyticAt ℂ (fun ζ => F (Complex.exp (w₀ + ζ))) w :=
    AnalyticAt.comp (g := F) (f := fun ζ => Complex.exp (w₀ + ζ))
      (hF_an (Complex.exp (w₀ + w)) (mem_ball_self hr_pos)) hg_an
  have hcomp_harm : InnerProductSpace.HarmonicAt (fun ζ => (F (Complex.exp (w₀ + ζ))).re) w :=
    hcomp_an.harmonicAt.comp_CLM Complex.reCLM
  have hev : (fun ζ => f (Complex.exp (w₀ + ζ))) =ᶠ[𝓝 w] (fun ζ => (F (Complex.exp (w₀ + ζ))).re) := by
    filter_upwards [hg_an.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr_pos)] with ζ hζ
    exact (hF_eq hζ).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr hcomp_harm

private lemma fderiv_comp_exp_add {Y : ℂ → Fin 3 → ℝ} {w₀ w : ℂ}
    (hdiff : DifferentiableAt ℝ Y (Complex.exp (w₀ + w))) :
    let u := Complex.exp (w₀ + w)
    fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w 1 =
      u.re • fderiv ℝ Y u 1 + u.im • fderiv ℝ Y u I ∧
    fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w I =
      (-u.im) • fderiv ℝ Y u 1 + u.re • fderiv ℝ Y u I := by
  set u : ℂ := Complex.exp (w₀ + w)
  have hg : HasFDerivAt (fun ζ => Complex.exp (w₀ + ζ))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) w := by
    have h1 : HasDerivAt (fun ζ : ℂ => w₀ + ζ) 1 w := (hasDerivAt_id w).const_add w₀
    have h2 : HasDerivAt (fun ζ : ℂ => Complex.exp (w₀ + ζ)) (u * 1) w :=
      (Complex.hasDerivAt_exp (w₀ + w)).comp w h1
    rw [mul_one] at h2
    exact h2.hasFDerivAt.restrictScalars ℝ
  have hcomp := hdiff.hasFDerivAt.comp w hg
  have hfd : fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w =
      (fderiv ℝ Y u).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) :=
    hcomp.fderiv
  rw [hfd]
  set L : ℂ →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ Y u
  constructor
  · change L ((1 : ℂ) * u) = _
    rw [one_mul]
    have hu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  · change L (I * u) = _
    have hu : I * u = (-u.im) • (1 : ℂ) + u.re • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]

private lemma conformal_and_inj_comp_exp_add {Y : ℂ → Fin 3 → ℝ} {w₀ w : ℂ}
    (hdiff : DifferentiableAt ℝ Y (Complex.exp (w₀ + w)))
    (hconf : ConformalCoordinateDerivatives Y (Complex.exp (w₀ + w)))
    (hinj : Injective (fderiv ℝ Y (Complex.exp (w₀ + w)))) :
    ConformalCoordinateDerivatives (fun ζ => Y (Complex.exp (w₀ + ζ))) w ∧
    Injective (fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w) := by
  set u : ℂ := Complex.exp (w₀ + w)
  obtain ⟨h1, hI⟩ := fderiv_comp_exp_add (w₀ := w₀) (w := w) hdiff
  obtain ⟨heq, horth⟩ := (conformalCoordinateDerivatives_iff_dot hdiff).mp hconf
  have hg_diff : DifferentiableAt ℝ (fun ζ => Complex.exp (w₀ + ζ)) w :=
    ((differentiableAt_const (𝕜 := ℂ) w₀).add (differentiableAt_id (𝕜 := ℂ))).cexp.restrictScalars ℝ
  have hcomp_diff : DifferentiableAt ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w :=
    hdiff.comp w hg_diff
  constructor
  · rw [conformalCoordinateDerivatives_iff_dot hcomp_diff]
    rw [h1, hI]
    set a := fderiv ℝ Y u 1
    set b := fderiv ℝ Y u I
    have hab : a ⬝ᵥ b = 0 := horth
    have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact horth
    have haa : a ⬝ᵥ a = b ⬝ᵥ b := heq
    constructor
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hab, hba, haa]
      ring
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hab, hba, haa]
      ring
  · have hg : HasFDerivAt (fun ζ => Complex.exp (w₀ + ζ))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) w := by
      have h1' : HasDerivAt (fun ζ : ℂ => w₀ + ζ) 1 w := (hasDerivAt_id w).const_add w₀
      have h2' : HasDerivAt (fun ζ : ℂ => Complex.exp (w₀ + ζ)) (u * 1) w :=
        (Complex.hasDerivAt_exp (w₀ + w)).comp w h1'
      rw [mul_one] at h2'
      exact h2'.hasFDerivAt.restrictScalars ℝ
    have hfd : fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w =
        (fderiv ℝ Y u).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) :=
      (hdiff.hasFDerivAt.comp w hg).fderiv
    rw [hfd]
    intro v₁ v₂ hv
    have hmul : v₁ * u = v₂ * u := hinj hv
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul

private lemma harmonicChartNormal_comp_exp_add {Y : ℂ → Fin 3 → ℝ} {w₀ w : ℂ}
    (hdiff : DifferentiableAt ℝ Y (Complex.exp (w₀ + w)))
    (hconf : ConformalCoordinateDerivatives Y (Complex.exp (w₀ + w))) :
    harmonicChartNormal (fun ζ => Y (Complex.exp (w₀ + ζ))) w =
      harmonicChartNormal Y (Complex.exp (w₀ + w)) := by
  set u : ℂ := Complex.exp (w₀ + w)
  obtain ⟨h1, hI⟩ := fderiv_comp_exp_add (w₀ := w₀) (w := w) hdiff
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _))
  have hcross : crossProduct (fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w 1)
      (fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w I) =
      (‖u‖ ^ 2) • crossProduct (fderiv ℝ Y u 1) (fderiv ℝ Y u I) := by
    rw [h1, hI]
    ext j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases j <;> simp [crossProduct] <;> ring
  obtain ⟨heq, horth⟩ := (conformalCoordinateDerivatives_iff_dot hdiff).mp hconf
  have hdot1 : (fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w 1) ⬝ᵥ
      (fderiv ℝ (fun ζ => Y (Complex.exp (w₀ + ζ))) w 1) =
      ‖u‖ ^ 2 * ((fderiv ℝ Y u 1) ⬝ᵥ (fderiv ℝ Y u 1)) := by
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    set a := fderiv ℝ Y u 1
    set b := fderiv ℝ Y u I
    have hab : a ⬝ᵥ b = 0 := horth
    have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact horth
    have haa : a ⬝ᵥ a = b ⬝ᵥ b := heq
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hab, hba, haa]
    ring
  dsimp only [harmonicChartNormal, planePartial]
  rw [hcross, hdot1, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]

private lemma jacobiPotentialDensity_comp_exp_add {Y : ℂ → Fin 3 → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hgeom : ∀ z ∈ U, (∀ j, InnerProductSpace.HarmonicAt (fun ζ => Y ζ j) z) ∧
      ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    {w₀ w : ℂ} (hw : Complex.exp (w₀ + w) ∈ U) :
    jacobiPotentialDensity (fun ζ => Y (Complex.exp (w₀ + ζ))) w =
      jacobiPotentialDensity Y (Complex.exp (w₀ + w)) * ‖Complex.exp (w₀ + w)‖ ^ 2 := by
  set u : ℂ := Complex.exp (w₀ + w)
  have hY_an : AnalyticAt ℝ Y u :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hgeom u hw).1 j)
  have hN_an : AnalyticAt ℝ (harmonicChartNormal Y) u :=
    (harmonicChartNormal_data hY_an (hgeom u hw).2.1 (hgeom u hw).2.2).1
  have hN_eq : harmonicChartNormal (fun ζ => Y (Complex.exp (w₀ + ζ))) =ᶠ[𝓝 w]
      fun ζ => harmonicChartNormal Y (Complex.exp (w₀ + ζ)) := by
    have hcont : ContinuousAt (fun ζ => Complex.exp (w₀ + ζ)) w :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.add continuousAt_id)
    filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds hw)] with ζ hζ
    have hYζ_an : AnalyticAt ℝ Y (Complex.exp (w₀ + ζ)) :=
      analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hgeom _ hζ).1 j)
    exact harmonicChartNormal_comp_exp_add hYζ_an.differentiableAt (hgeom _ hζ).2.1
  have hfd_eq : fderiv ℝ (harmonicChartNormal (fun ζ => Y (Complex.exp (w₀ + ζ)))) w =
      fderiv ℝ (fun ζ => harmonicChartNormal Y (Complex.exp (w₀ + ζ))) w :=
    hN_eq.fderiv_eq
  obtain ⟨h1, hI⟩ := fderiv_comp_exp_add (Y := harmonicChartNormal Y) (w₀ := w₀) (w := w)
    hN_an.differentiableAt
  dsimp only [jacobiPotentialDensity, planePartial]
  rw [hfd_eq, h1, hI, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  set a := fderiv ℝ (harmonicChartNormal Y) u 1
  set b := fderiv ℝ (harmonicChartNormal Y) u I
  have hcomm : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm b a
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm]
  ring

/-! ### Part 5: Double-Sheeted Leaf Filled-Disk Stability & Punctured-Plane Planarity -/

/-- **Filled-Disk `c = 1` Jacobi Stability Across a Singular Puncture of a Double-Sheeted Leaf**:
given any double-sheeted regular blowdown leaf `Λ = A.leaf x` (`HasDoubleNormalSheets`) and any
smooth harmonic conformal immersion `Y : ℂ → Fin 3 → ℝ` on `ball 0 r₀` whose punctured disk
`ball 0 r₀ \ {0}` lifts smoothly into `IntrinsicBlowdownLeaf A x`, the **filled** disk `ball 0 r₀`
(including tests nonzero at `0`!) satisfies the full `c = 1` Jacobi stability inequality! -/
theorem BlowdownRegularAtlas.double_leaf_punctured_disk_filled_stable
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ {r₀ : ℝ}, 0 < r₀ →
      ∀ (Y : ℂ → Fin 3 → ℝ) (F : ℂ → IntrinsicBlowdownLeaf A x),
        (∀ z ∈ ball (0 : ℂ) r₀,
          (∀ j, InnerProductSpace.HarmonicAt (fun w => Y w j) z) ∧
          ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
        (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
          ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z ∧ IntrinsicBlowdownLeaf.cartesian A (F z) = Y z) →
        ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : ℂ) r₀ →
          0 ≤ ∫ z : ℂ, planeGradientSq φ z - jacobiPotentialDensity Y z * (φ z) ^ 2 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  intro r₀ hr₀ Y F hY_geom hF_lift φ hφ hφ_c hφ_sub
  -- Continuity of `jacobiPotentialDensity Y` on `ball 0 r₀`
  have hQ_cont : ContinuousOn (jacobiPotentialDensity Y) (ball (0 : ℂ) r₀) := by
    intro z hz
    have hY_an : AnalyticAt ℝ Y z :=
      analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hY_geom z hz).1 j)
    have hN_an : AnalyticAt ℝ (harmonicChartNormal Y) z :=
      (harmonicChartNormal_data hY_an (hY_geom z hz).2.1 (hY_geom z hz).2.2).1
    have h1 := planePartial_analyticAt hN_an 1
    have hI := planePartial_analyticAt hN_an I
    exact (((spatialDotBilinear.analyticAt_bilinear _).comp₂ h1 h1).add
      ((spatialDotBilinear.analyticAt_bilinear _).comp₂ hI hI)).continuousAt.continuousWithinAt
  -- Apply `punctured_disk_stability_of_exp_cover_stability`!
  have hres := punctured_disk_stability_of_exp_cover_stability hr₀ hQ_cont ?_ hφ hφ_c hφ_sub
  · simpa only [planeGradientSq, planePartial] using hres
  · intro ψ hψ hψ_c hψ_half
    by_cases hempty : tsupport ψ = ∅
    · have hψ0 : ψ = 0 := by
        funext w
        exact image_eq_zero_of_notMem_tsupport (by rw [hempty]; exact notMem_empty w)
      subst hψ0; simp
    have hne : (tsupport ψ).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    -- Find a shift `w₀ = ⟨x₀, y₀⟩` and radii `0 < r < R` with `tsupport ψ ⊆ ball w₀ r` and `closedBall w₀ R ⊆ {w.re < log r₀}`!
    obtain ⟨w_max, hw_max, hre_le⟩ := hψ_c.exists_isMaxOn hne Complex.continuous_re.continuousOn
    have hmax_lt : w_max.re < Real.log r₀ := hψ_half hw_max
    obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ : ∃ R₀ > 0, tsupport ψ ⊆ ball (0 : ℂ) R₀ := by
      obtain ⟨R₀, hR₀⟩ := hψ_c.isBounded.subset_ball (0 : ℂ)
      exact ⟨max 1 R₀, by positivity, hR₀.trans (ball_subset_ball (le_max_right _ _))⟩
    let δ : ℝ := (Real.log r₀ - w_max.re) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    -- Pick center `w₀ := ⟨w_max.re - D, 0⟩` with `D` huge so `closedBall w₀ R ⊆ {w.re < log r₀}` and `tsupport ψ ⊆ ball w₀ r`!
    let D : ℝ := (R₀ ^ 2 + (R₀ + |w_max.re|) ^ 2 + 1) / δ + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let w₀ : ℂ := ⟨w_max.re - D, 0⟩
    let r : ℝ := D + δ / 2
    let R : ℝ := D + δ
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt_R : r < R := by dsimp [r, R]; linarith
    have hts_in_ball : tsupport ψ ⊆ ball w₀ r := by
      intro w hw
      have hw_norm : ‖w‖ < R₀ := mem_ball_zero_iff.mp (hR₀_sub hw)
      have hw_re_le : w.re ≤ w_max.re := hre_le hw
      have hw_im_sq : w.im ^ 2 ≤ R₀ ^ 2 := by
        have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        rw [← sq_abs w.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hw_norm.le) 2
      have hw_dx : 0 ≤ w_max.re - w.re := sub_nonneg.mpr hw_re_le
      have hw_dx_le : w_max.re - w.re ≤ R₀ + |w_max.re| := by
        have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        linarith [(abs_le.mp h1).1, le_abs_self w_max.re]
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖w - w₀‖ ^ 2 < r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, w₀, sub_zero]
        have hre_diff : w.re - (w_max.re - D) = D - (w_max.re - w.re) := by ring
        rw [hre_diff]
        have hD_big : R₀ ^ 2 + (R₀ + |w_max.re|) ^ 2 + 1 < D * δ := by
          dsimp [D]
          have h1 : (R₀ ^ 2 + (R₀ + |w_max.re|) ^ 2 + 1) / δ * δ = R₀ ^ 2 + (R₀ + |w_max.re|) ^ 2 + 1 :=
            div_mul_cancel₀ _ hδ_pos.ne'
          nlinarith
        have hdx_sq : (w_max.re - w.re) ^ 2 ≤ (R₀ + |w_max.re|) ^ 2 :=
          pow_le_pow_left₀ hw_dx hw_dx_le 2
        dsimp only [r]
        nlinarith [sq_nonneg δ, mul_nonneg hD_pos.le hw_dx]
      exact (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mp hsq
    let Ω : Set ℂ := {ζ : ℂ | (w₀ + ζ).re < Real.log r₀}
    have hΩ_open : IsOpen Ω :=
      isOpen_Iio.preimage (Complex.continuous_re.comp (continuous_const.add continuous_id))
    have hR_sub_Ω : closedBall (0 : ℂ) R ⊆ Ω := by
      intro ζ hζ
      have h1 : ζ.re ≤ R := (Complex.re_le_norm ζ).trans (mem_closedBall_zero_iff.mp hζ)
      change w_max.re - D + ζ.re < Real.log r₀
      dsimp only [R, δ] at *; linarith
    -- Define shifted map `G ζ := F (Complex.exp (w₀ + ζ))` and shifted test `ψ_s ζ := ψ (w₀ + ζ)`!
    let G : ℂ → IntrinsicBlowdownLeaf A x := fun ζ => F (Complex.exp (w₀ + ζ))
    let Y_s : ℂ → Fin 3 → ℝ := IntrinsicBlowdownLeaf.cartesian A ∘ G
    have hΩ_exp_in : ∀ ζ ∈ Ω, Complex.exp (w₀ + ζ) ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} := fun ζ hζ => by
      refine ⟨?_, Complex.exp_ne_zero _⟩
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hr₀]
      exact Real.exp_strictMono hζ
    have hYs_eq_on : ∀ ζ ∈ Ω, Y_s ζ = Y (Complex.exp (w₀ + ζ)) := fun ζ hζ =>
      (hF_lift _ (hΩ_exp_in ζ hζ)).2
    have hYs_eq_nhds : ∀ ζ ∈ Ω, Y_s =ᶠ[𝓝 ζ] fun t => Y (Complex.exp (w₀ + t)) := fun ζ hζ =>
      Filter.mem_of_superset (hΩ_open.mem_nhds hζ) hYs_eq_on
    have hG_sm : ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G ζ := fun ζ hζ => by
      have hexp_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun t => Complex.exp (w₀ + t)) ζ :=
        (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp ζ
          (contDiffAt_const.add contDiffAt_id)).contMDiffAt
      change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ fun t => Complex.exp (w₀ + t)) ζ
      exact (hF_lift _ (hΩ_exp_in ζ hζ)).1.comp ζ hexp_sm
    have hYs_geom : ∀ ζ ∈ Ω,
        (∀ j, InnerProductSpace.HarmonicAt (fun t => Y_s t j) ζ) ∧
        ConformalCoordinateDerivatives Y_s ζ ∧ Injective (fderiv ℝ Y_s ζ) := fun ζ hζ => by
      have hz_in := hΩ_exp_in ζ hζ
      have hev := hYs_eq_nhds ζ hζ
      have hY_an : AnalyticAt ℝ Y (Complex.exp (w₀ + ζ)) :=
        analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hY_geom _ hz_in.1).1 j)
      obtain ⟨hconf, hinj⟩ :=
        conformal_and_inj_comp_exp_add (w₀ := w₀) (w := ζ) hY_an.differentiableAt
          (hY_geom _ hz_in.1).2.1 (hY_geom _ hz_in.1).2.2
      refine ⟨fun j => (InnerProductSpace.harmonicAt_congr_nhds
        (hev.mono fun t ht => congrFun ht j)).mpr (harmonicAt_comp_exp_add ((hY_geom _ hz_in.1).1 j)), ?_, ?_⟩
      · have hfd_j (j : Fin 3) : fderiv ℝ (fun t => Y_s t j) ζ =
            fderiv ℝ (fun t => Y (Complex.exp (w₀ + t)) j) ζ :=
          Filter.EventuallyEq.fderiv_eq (hev.mono fun t ht => congrFun ht j)
        simpa only [ConformalCoordinateDerivatives, planePartial, hfd_j] using hconf
      · rw [hev.fderiv_eq]; exact hinj
    let ψ_s : ℂ → ℝ := fun ζ => ψ (w₀ + ζ)
    have hψs_sm : ContDiff ℝ ∞ ψ_s := hψ.comp (contDiff_const.add contDiff_id)
    have hψs_c : HasCompactSupport ψ_s :=
      hψ_c.comp_homeomorph (Homeomorph.addLeft w₀)
    have hψs_sub : tsupport ψ_s ⊆ ball (0 : ℂ) r := by
      have heq : tsupport ψ_s = (Homeomorph.addLeft w₀) ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ (Homeomorph.addLeft w₀)
      rw [heq]
      intro ζ hζ
      have h1 := hts_in_ball hζ
      simpa [mem_ball, dist_eq_norm] using h1
    have hst := A.physical_double_leaf_stable_on_harmonic_disk hN_cont hN_unit hN_perp
      hfiner regular hits outside reg p double G Ω hΩ_open hG_sm hYs_geom
      r hr_pos R hr_lt_R hR_sub_Ω ψ_s hψs_sm hψs_c hψs_sub
    -- Translate the integral back from `ζ` to `w = w₀ + ζ`!
    have hint_eq :
        (∫ ζ : ℂ, planeGradientSq ψ_s ζ - jacobiPotentialDensity Y_s ζ * (ψ_s ζ) ^ 2) =
        ∫ w : ℂ, (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
          jacobiPotentialDensity Y (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2 := by
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun w => (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
          jacobiPotentialDensity Y (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2) w₀]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      have hfd_s : fderiv ℝ ψ_s ζ = fderiv ℝ ψ (w₀ + ζ) := by
        have h1 := ((hψ.differentiable (by simp) (w₀ + ζ)).hasFDerivAt.comp ζ
          ((hasFDerivAt_id ζ).const_add w₀)).fderiv
        simpa [ψ_s, Function.comp_def] using h1
      by_cases hζ_in : ζ ∈ ball (0 : ℂ) r
      · have hζ_Ω : ζ ∈ Ω := hR_sub_Ω (ball_subset_closedBall (ball_subset_ball hr_lt_R.le hζ_in))
        have hJ_eq : jacobiPotentialDensity Y_s ζ =
            jacobiPotentialDensity Y (Complex.exp (w₀ + ζ)) * ‖Complex.exp (w₀ + ζ)‖ ^ 2 := by
          have hN_eq : harmonicChartNormal Y_s =ᶠ[𝓝 ζ]
              harmonicChartNormal (fun t => Y (Complex.exp (w₀ + t))) := by
            filter_upwards [hΩ_open.mem_nhds hζ_Ω] with t ht
            have hfd_t : fderiv ℝ Y_s t = fderiv ℝ (fun s => Y (Complex.exp (w₀ + s))) t :=
              (hYs_eq_nhds t ht).fderiv_eq
            simp only [harmonicChartNormal, planePartial, hfd_t]
          have hfd_N : fderiv ℝ (harmonicChartNormal Y_s) ζ =
              fderiv ℝ (harmonicChartNormal (fun t => Y (Complex.exp (w₀ + t)))) ζ := hN_eq.fderiv_eq
          have h1 : jacobiPotentialDensity Y_s ζ =
              jacobiPotentialDensity (fun t => Y (Complex.exp (w₀ + t))) ζ := by
            simp only [jacobiPotentialDensity, planePartial, hfd_N]
          rw [h1]
          exact jacobiPotentialDensity_comp_exp_add isOpen_ball hY_geom (hΩ_exp_in ζ hζ_Ω).1
        simp only [planeGradientSq, planePartial, hfd_s, hJ_eq, ψ_s]
      · have hnot_ts : ζ ∉ tsupport ψ_s := fun hts => hζ_in (hψs_sub hts)
        have hψs0 : ψ_s ζ = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
        have hfds0 : fderiv ℝ ψ_s ζ = 0 := fderiv_of_notMem_tsupport ℝ hnot_ts
        have hψ0 : ψ (w₀ + ζ) = 0 := hψs0
        have hfd0 : fderiv ℝ ψ (w₀ + ζ) = 0 := by rw [← hfd_s]; exact hfds0
        simp [planeGradientSq, planePartial, hψs0, hfds0, hψ0, hfd0]
    rwa [← hint_eq]

/-- **Punctured-Plane Double-Sheeted Immersion Planarity**:
if an entire smooth harmonic conformal immersion `Y : ℂ → Fin 3 → ℝ` maps `ℂ \ {0}` smoothly
into a double-sheeted regular blowdown leaf `Λ = A.leaf x`, then `Y` has constant unit normal
and lies in ONE affine plane! -/
theorem BlowdownRegularAtlas.double_leaf_punctured_plane_immersion_planar
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ (Y : ℂ → Fin 3 → ℝ) (F : ℂ → IntrinsicBlowdownLeaf A x),
      (∀ z : ℂ,
        (∀ j, InnerProductSpace.HarmonicAt (fun w => Y w j) z) ∧
        ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      (∀ z : ℂ, z ≠ 0 →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z ∧ IntrinsicBlowdownLeaf.cartesian A (F z) = Y z) →
      let N₀ := harmonicChartNormal Y 0
      N₀ ⬝ᵥ N₀ = 1 ∧ (∀ z : ℂ, harmonicChartNormal Y z = N₀) ∧ ∀ z : ℂ, N₀ ⬝ᵥ (Y z - Y 0) = 0 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro Y F hY_geom hF_lift
  have hstab_all : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      0 ≤ ∫ z : ℂ, planeGradientSq φ z - jacobiPotentialDensity Y z * (φ z) ^ 2 := by
    intro φ hφ hφ_c
    obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R > 0, tsupport φ ⊆ ball (0 : ℂ) R := by
      obtain ⟨R, hR⟩ := hφ_c.isBounded.subset_ball (0 : ℂ)
      exact ⟨max 1 R, by positivity, hR.trans (ball_subset_ball (le_max_right _ _))⟩
    exact A.double_leaf_punctured_disk_filled_stable hN_cont hN_unit hN_perp
      hfiner regular hits outside reg p double hR_pos Y F
      (fun z _ => hY_geom z) (fun z hz => hF_lift z hz.2) φ hφ hφ_c hR_sub
  exact weighted_stable_entire_harmonic_immersion_planar
    (fun z => (hY_geom z).1) (fun z => (hY_geom z).2.1) (fun z => (hY_geom z).2.2)
    zero_lt_one
    (fun v hv hv_c => by
      simpa only [one_mul] using
        product_plane_stability_of_complex_tests hstab_all v hv hv_c)

end TwoAxisHelicoid.Paper
