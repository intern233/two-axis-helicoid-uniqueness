import TwoAxisHelicoid.SublinearSeparationDiskEnergy
import TwoAxisHelicoid.SublinearSeparationCircleSlice

/-!
# Sublinear growth of the separation (CM I Proposition II.2.12, (II.2.14))

Colding–Minicozzi I, Proposition II.2.12: for a multivalued minimal graph with
many sheets the separation `w` between consecutive sheets grows sublinearly,
`sup_{Σ^{0,2π}_{R,s}} w ≤ (s/R)^α sup_{Σ^{0,2π}_{R,R}} w` (II.2.14).

CM obtain (II.2.14) by integrating the pointwise bound (II.2.13)
`|∇ log w| ≤ α / (4R)`, which they derive from (II.2.18) by a Bochner formula,
the rescaling argument of Choi–Schoen and the mean value inequality. Here the
pointwise step is replaced by a two-dimensional argument that needs no
regularity beyond the equation:

* (II.2.18) on the disk `|z - log R| ≤ 10` of the log-polar plane
  (`sublinear_sep_disk_log_energy`): `∫ |∇ log w|² ≤ ε`;
* a Courant–Lebesgue circle `|z - log R| = t`, `7 < t < 9`, on which
  `osc log w ≤ √(9π ε)` (`sublinear_sep_sphere_slice`);
* the maximum and minimum principles for the classical separation equation
  `div_z (M ∇_z w) = 0` (`sublinear_sep_maximum_principle`,
  `sublinear_sep_separation_classical`), which carry the bound from the circle
  to the disk it bounds.

`sublinear_sep_separation_close`: for every `η > 0` there is `N` such that the
separation of every multivalued minimal graph with about `N + 2` sheets, slope
at most `1/2` and positive separation satisfies `w z ≤ e^η w z'` for all
`z, z'` with `|z - log R|, |z' - log R| ≤ 7`. This contains the middle sheet
`Σ^{0,2π}_{R,2R}` (`R ≤ ρ ≤ 2R`, `0 ≤ θ ≤ 2π`).

`sublinear_sep_middle_sheet_growth` is (II.2.14) at the dyadic scale: for every
`α > 0` there is `N` with `w ≤ 2^α · w(z₀)` on `Σ^{0,2π}_{R,2R}` for every
point `z₀` of the inner circle `Σ^{0,2π}_{R,R}`; in particular
`sup_{Σ^{0,2π}_{R,s}} w ≤ 2^α sup_{Σ^{0,2π}_{R,R}} w` for `R ≤ s ≤ 2R`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- The disk `|z - log R| ≤ 10` lies in the sheet region once `N > 10`. -/
theorem sublinear_sep_disk_sub {R N : ℝ} (hN : 10 < N) :
    closedBall (Real.log R : ℂ) 10 ⊆ sublinearSepSheetRegion R N := by
  intro z hz
  have hn : ‖z - (Real.log R : ℂ)‖ ≤ 10 := by rw [← dist_eq_norm]; exact hz
  have h1 := Complex.abs_re_le_norm (z - (Real.log R : ℂ))
  have h2 := Complex.abs_im_le_norm (z - (Real.log R : ℂ))
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  have : 10 < Real.pi * N := by nlinarith [Real.pi_gt_three]
  linarith

/-- **The separation is almost constant on the middle sheets.** For every
`η > 0` there is `N` such that for every multivalued minimal graph over the
graph region (slope `≤ 1/2`) with positive separation on the sheet region,
`w z ≤ e^η w z'` for all `z, z'` in the disk `|z - log R| ≤ 7`. -/
theorem sublinear_sep_separation_close {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ z ∈ closedBall (Real.log R : ℂ) 7, ∀ z' ∈ closedBall (Real.log R : ℂ) 7,
        sublinearSepSeparation u z ≤ Real.exp η * sublinearSepSeparation u z' := by
  have hε : 0 < η ^ 2 / (9 * Real.pi) := by positivity
  obtain ⟨N, hN, energy⟩ := sublinear_sep_disk_log_energy hε
  refine ⟨N, hN, ?_⟩
  intro R u graph positive z hz z' hz'
  set c : ℂ := (Real.log R : ℂ) with hc
  set w := sublinearSepSeparation u with hw
  have openU := sublinear_sep_sheetRegion_open R N
  have diskSub := sublinear_sep_disk_sub (R := R) hN
  obtain ⟨-, -, coercive, -, wsmooth⟩ := sublinear_sep_separation_equation graph
  have logSmooth : ∀ y ∈ sublinearSepSheetRegion R N,
      ContDiffAt ℝ 1 (fun y => Real.log (w y)) y := fun y hy =>
    ((wsmooth y hy).of_le (by simp)).log (positive y hy).ne'
  have ball95 : closedBall c (19 / 2) ⊆ sublinearSepSheetRegion R N :=
    (closedBall_subset_closedBall (by norm_num)).trans diskSub
  obtain ⟨f', hf', agree⟩ := planarDisk_cutoff_extension openU (r := 19 / 2) (by norm_num) ball95
    (fun y hy => (logSmooth y hy).contDiffWithinAt)
  obtain ⟨t, ht, slice⟩ := sublinear_sep_sphere_slice hf' c (r₁ := 7) (r₂ := 9)
    (by norm_num) (by norm_num)
  -- the energy of the annulus
  set A : Set ℂ := {z : ℂ | 7 < ‖z - c‖ ∧ ‖z - c‖ < 9} with hA
  have hAc : Continuous (fun z : ℂ => ‖z - c‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have mA : MeasurableSet A :=
    ((isOpen_lt continuous_const hAc).inter (isOpen_lt hAc continuous_const)).measurableSet
  have A95 : A ⊆ ball c (19 / 2) := fun y hy => by
    rw [mem_ball, dist_eq_norm]
    linarith [hy.2]
  have A10 : A ⊆ closedBall c 10 := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hy.2]
  have gradEq : ∀ y ∈ ball c (19 / 2),
      sublinearSepGradSq f' y = sublinearSepGradSq (fun y => Real.log (w y)) y := by
    intro y hy
    have germ : f' =ᶠ[𝓝 y] fun y => Real.log (w y) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      exact agree x (ball_subset_closedBall hx)
    simp only [sublinearSepGradSq, germ.fderiv_eq]
  have contLog : ContinuousOn (fun y => sublinearSepGradSq (fun y => Real.log (w y)) y)
      (closedBall c 10) := by
    intro y hy
    have d := ((logSmooth y (diskSub hy)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (((d.clm_apply continuousAt_const).pow 2).add
      ((d.clm_apply continuousAt_const).pow 2)).continuousWithinAt
  have Eann : ∫ y in A, sublinearSepGradSq f' y ≤ η ^ 2 / (9 * Real.pi) := by
    calc ∫ y in A, sublinearSepGradSq f' y
        = ∫ y in A, sublinearSepGradSq (fun y => Real.log (w y)) y :=
          setIntegral_congr_fun mA fun y hy => gradEq y (A95 hy)
      _ ≤ ∫ y in closedBall c 10, sublinearSepGradSq (fun y => Real.log (w y)) y :=
          setIntegral_mono_set (contLog.integrableOn_compact (isCompact_closedBall c 10))
            (Eventually.of_forall fun y => sublinear_sep_gradSq_nonneg _ y) A10.eventuallyLE
      _ ≤ η ^ 2 / (9 * Real.pi) := energy R u graph positive
  -- the oscillation of `log w` on the circle
  have sphere95 : sphere c t ⊆ closedBall c (19 / 2) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [ht.2]))
  have osc : ∀ p ∈ sphere c t, ∀ q ∈ sphere c t, Real.log (w p) - Real.log (w q) ≤ η := by
    intro p hp q hq
    have h := slice p hp q hq
    rw [agree p (sphere95 hp), agree q (sphere95 hq)] at h
    have h2 : (Real.log (w p) - Real.log (w q)) ^ 2 ≤ η ^ 2 := by
      refine h.trans ?_
      have hpi := Real.pi_pos
      calc 2 * Real.pi * 9 / (9 - 7) * ∫ y in A, sublinearSepGradSq f' y
          ≤ 2 * Real.pi * 9 / (9 - 7) * (η ^ 2 / (9 * Real.pi)) :=
            mul_le_mul_of_nonneg_left Eann (by positivity)
        _ = η ^ 2 := by field_simp; ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 hη.le)
  -- the extremal values on the circle
  have t0 : 0 ≤ t := by linarith [ht.1]
  have sphereNonempty : (sphere c t).Nonempty := NormedSpace.sphere_nonempty.mpr t0
  have sphere10 : sphere c t ⊆ closedBall c 10 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [ht.2]))
  have wcont : ContinuousOn w (sphere c t) := fun y hy =>
    (wsmooth y (diskSub (sphere10 hy))).continuousAt.continuousWithinAt
  obtain ⟨pmax, hpmax, hmax⟩ := (isCompact_sphere c t).exists_isMaxOn sphereNonempty wcont
  obtain ⟨pmin, hpmin, hmin⟩ := (isCompact_sphere c t).exists_isMinOn sphereNonempty wcont
  -- the maximum and minimum principles
  have ballt : closedBall c t ⊆ sublinearSepSheetRegion R N :=
    (closedBall_subset_closedBall (by linarith [ht.2])).trans diskSub
  have smoothM : ∀ i j, ∀ y ∈ sublinearSepSheetRegion R N, ContDiffAt ℝ 1
      (fun y => sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)) y i j) y :=
    fun i j y hy => sublinear_sep_log_coefficient_contDiffAt
      (sublinear_sep_sheets_smooth graph hy).1 (sublinear_sep_sheets_smooth graph hy).2 i j
  have w2 : ∀ y ∈ sublinearSepSheetRegion R N, ContDiffAt ℝ 2 w y :=
    fun y hy => (wsmooth y hy).of_le (by simp)
  have equation := sublinear_sep_separation_classical graph
  have upper := sublinear_sep_maximum_principle openU ballt (by norm_num : (0 : ℝ) < 1 / 2)
    smoothM coercive w2 equation (m := w pmax) (fun y hy => hmax hy)
  have lower := sublinear_sep_minimum_principle openU ballt (by norm_num : (0 : ℝ) < 1 / 2)
    smoothM coercive w2 equation (m := w pmin) (fun y hy => hmin hy)
  have hzt : z ∈ closedBall c t :=
    closedBall_subset_closedBall (by linarith [ht.1]) hz
  have hz't : z' ∈ closedBall c t :=
    closedBall_subset_closedBall (by linarith [ht.1]) hz'
  have a1 := upper z hzt
  have a2 := lower z' hz't
  have a3 := osc pmax hpmax pmin hpmin
  have posMax : 0 < w pmax := positive pmax (diskSub (sphere10 hpmax))
  have posMin : 0 < w pmin := positive pmin (diskSub (sphere10 hpmin))
  calc w z ≤ w pmax := a1
    _ = Real.exp (Real.log (w pmax)) := (Real.exp_log posMax).symm
    _ ≤ Real.exp (η + Real.log (w pmin)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp η * w pmin := by rw [Real.exp_add, Real.exp_log posMin]
    _ ≤ Real.exp η * w z' := mul_le_mul_of_nonneg_left a2 (Real.exp_pos η).le

/-- The middle sheet `R ≤ ρ ≤ 2R`, `0 ≤ θ ≤ 2π` lies in the disk
`|z - log R| ≤ 7` of the log-polar plane. -/
theorem sublinear_sep_middle_sheet_mem {R : ℝ} (hR : 0 < R) {z : ℂ}
    (low : Real.log R ≤ z.re) (high : z.re ≤ Real.log (2 * R)) (bottom : 0 ≤ z.im)
    (top : z.im ≤ 2 * Real.pi) : z ∈ closedBall (Real.log R : ℂ) 7 := by
  rw [mem_closedBall, dist_eq_norm]
  have hlog : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) hR.ne'
  have two : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have pi := Real.pi_lt_d2
  have sq : ‖z - (Real.log R : ℂ)‖ ^ 2 = (z.re - Real.log R) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have bound : ‖z - (Real.log R : ℂ)‖ ^ 2 ≤ 7 ^ 2 := by
    rw [sq]
    have h1 : (z.re - Real.log R) ^ 2 ≤ (7 / 10) ^ 2 := by nlinarith
    have h2 : z.im ^ 2 ≤ (63 / 10) ^ 2 := by nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp bound

/-- **CM I (II.2.14) at the dyadic scale.** For every `α > 0` there is `N`
such that for every multivalued minimal graph with positive separation as
above, the separation on the middle sheet `R ≤ ρ ≤ 2R`, `0 ≤ θ ≤ 2π` is at most
`2^α` times its value at any point `z₀` of the inner circle `ρ = R`,
`0 ≤ θ ≤ 2π`. -/
theorem sublinear_sep_middle_sheet_growth {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ z : ℂ, Real.log R ≤ z.re → z.re ≤ Real.log (2 * R) → 0 ≤ z.im → z.im ≤ 2 * Real.pi →
      ∀ z₀ : ℂ, z₀.re = Real.log R → 0 ≤ z₀.im → z₀.im ≤ 2 * Real.pi →
        sublinearSepSeparation u z ≤ (2 : ℝ) ^ α * sublinearSepSeparation u z₀ := by
  have hη : 0 < α * Real.log 2 := mul_pos hα (Real.log_pos (by norm_num))
  obtain ⟨N, hN, close⟩ := sublinear_sep_separation_close hη
  refine ⟨N, hN, ?_⟩
  intro R u hR graph positive z low high bottom top z₀ re₀ bottom₀ top₀
  have hz := sublinear_sep_middle_sheet_mem hR low high bottom top
  have hlog : Real.log R ≤ Real.log (2 * R) := Real.log_le_log hR (by linarith)
  have hz₀ := sublinear_sep_middle_sheet_mem hR re₀.ge (re₀.le.trans hlog) bottom₀ top₀
  have key := close R u graph positive z hz z₀ hz₀
  rwa [show Real.exp (α * Real.log 2) = (2 : ℝ) ^ α by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]] at key

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_separation_close
#print axioms TwoAxisHelicoid.sublinear_sep_middle_sheet_growth
