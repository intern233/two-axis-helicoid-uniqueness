import TwoAxisHelicoid.SublinearSeparationGradient

/-!
# (II.2.14) in the exact form `(s/R)^α`, from the estimate between the sheets

CM I obtain (II.2.14), `sup_{Σ_{R,s}} w ≤ (s/R)^α sup_{Σ_{R,R}} w`, by
integrating (II.2.13). Under the explicit hypothesis
`SublinearSepSheetGradientEstimate C` (see `SublinearSeparationGradient`),
`sublinear_sep_log_gradient_of_sheet_estimate` gives `|∇_z log w| ≤ α` on
`|z - log R| ≤ 6`; integrating `∂ₓ log w ≤ α` along the radial segment from
`log R + iθ` to `log s + iθ` gives
`w(log s + iθ) ≤ (s/R)^α w(log R + iθ)` for `R ≤ s ≤ 2R`, `|θ| ≤ π`
(`sublinear_sep_exact_growth_of_sheet_estimate`), that is (II.2.14) on the
sheet `Σ^{-π,π}_{R,2R}`.

The dyadic form `w ≤ 2^α w(z₀)` on `Σ^{0,2π}_{R,2R}` is proved without any
hypothesis in `sublinear_sep_middle_sheet_growth`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- The radial segment `x + iθ`, `log R ≤ x ≤ log (2R)`, `|θ| ≤ π`, lies in the
disk `|z - log R| ≤ 6`. -/
theorem sublinear_sep_segment_mem {R : ℝ} (hR : 0 < R) {x θ : ℝ} (hθ : |θ| ≤ Real.pi)
    (low : Real.log R ≤ x) (high : x ≤ Real.log (2 * R)) :
    (x : ℂ) + θ * I ∈ closedBall (Real.log R : ℂ) 6 := by
  rw [mem_closedBall, dist_eq_norm]
  have hlog : Real.log (2 * R) = Real.log 2 + Real.log R := Real.log_mul (by norm_num) hR.ne'
  have two : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have pi := Real.pi_lt_d2
  have sq : ‖(x : ℂ) + θ * I - (Real.log R : ℂ)‖ ^ 2 = (x - Real.log R) ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have bound : ‖(x : ℂ) + θ * I - (Real.log R : ℂ)‖ ^ 2 ≤ 6 ^ 2 := by
    rw [sq]
    have h1 : (x - Real.log R) ^ 2 ≤ (7 / 10) ^ 2 := by nlinarith
    have h2 : θ ^ 2 ≤ (315 / 100) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg θ]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp bound

/-- **CM I (II.2.14), exact form, from the estimate between the sheets.** -/
theorem sublinear_sep_exact_growth_of_sheet_estimate {C : ℝ} (hC : 0 < C)
    (estimate : SublinearSepSheetGradientEstimate C) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ θ : ℝ, |θ| ≤ Real.pi → ∀ s : ℝ, R ≤ s → s ≤ 2 * R →
        sublinearSepSeparation u ((Real.log s : ℂ) + θ * I) ≤
          (s / R) ^ α * sublinearSepSeparation u ((Real.log R : ℂ) + θ * I) := by
  obtain ⟨N, hN, grad⟩ := sublinear_sep_log_gradient_of_sheet_estimate hC estimate hα
  refine ⟨N, hN, ?_⟩
  intro R u hR graph positive θ hθ s hs₁ hs₂
  have hs : 0 < s := lt_of_lt_of_le hR hs₁
  have diskSub := sublinear_sep_disk_sub (R := R) hN
  have hlog₁ : Real.log R ≤ Real.log s := Real.log_le_log hR hs₁
  have hlog₂ : Real.log s ≤ Real.log (2 * R) := Real.log_le_log hs hs₂
  set γ : ℝ → ℂ := fun x => (x : ℂ) + θ * I with hγ
  set L : ℂ → ℝ := fun z => Real.log (sublinearSepSeparation u z) with hL
  have onDisk : ∀ x ∈ Icc (Real.log R) (Real.log s), γ x ∈ closedBall (Real.log R : ℂ) 6 :=
    fun x hx => sublinear_sep_segment_mem hR hθ hx.1 (hx.2.trans hlog₂)
  have inSheet : ∀ x ∈ Icc (Real.log R) (Real.log s), γ x ∈ sublinearSepSheetRegion R N :=
    fun x hx => diskSub (closedBall_subset_closedBall (by norm_num) (onDisk x hx))
  have Lsmooth : ∀ x ∈ Icc (Real.log R) (Real.log s), ContDiffAt ℝ 1 L (γ x) := by
    intro x hx
    obtain ⟨-, -, -, -, wsmooth⟩ := sublinear_sep_separation_equation graph
    exact ((wsmooth _ (inSheet x hx)).of_le (by simp)).log (positive _ (inSheet x hx)).ne'
  have path : ∀ x : ℝ, HasDerivAt γ 1 x := fun x => by
    have h := ((hasDerivAt_id x).ofReal_comp).add_const ((θ : ℂ) * I)
    simpa [hγ] using h
  have deriv : ∀ x ∈ Icc (Real.log R) (Real.log s),
      HasDerivAt (fun x => L (γ x)) (fderiv ℝ L (γ x) 1) x := fun x hx =>
    ((Lsmooth x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (path x)
  have bound : ∀ x ∈ Icc (Real.log R) (Real.log s), fderiv ℝ L (γ x) 1 ≤ α := by
    intro x hx
    have g := grad R u graph positive (γ x) (onDisk x hx)
    have h1 : fderiv ℝ L (γ x) 1 ^ 2 ≤ α ^ 2 := by
      have := sq_nonneg (fderiv ℝ L (γ x) I)
      unfold sublinearSepGradSq at g
      linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 hα.le)
  have mvt := (convex_Icc (Real.log R) (Real.log s)).image_sub_le_mul_sub_of_deriv_le
    (f := fun x => L (γ x))
    (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(deriv x (interior_subset hx)).deriv]
      exact bound x (interior_subset hx))
    (Real.log R) (left_mem_Icc.mpr hlog₁) (Real.log s) (right_mem_Icc.mpr hlog₁) hlog₁
  have wR : 0 < sublinearSepSeparation u (γ (Real.log R)) :=
    positive _ (inSheet _ (left_mem_Icc.mpr hlog₁))
  have wS : 0 < sublinearSepSeparation u (γ (Real.log s)) :=
    positive _ (inSheet _ (right_mem_Icc.mpr hlog₁))
  have ratio : (s / R) ^ α = Real.exp (α * (Real.log s - Real.log R)) := by
    rw [Real.rpow_def_of_pos (div_pos hs hR), Real.log_div hs.ne' hR.ne', mul_comm]
  change sublinearSepSeparation u (γ (Real.log s)) ≤
    (s / R) ^ α * sublinearSepSeparation u (γ (Real.log R))
  rw [ratio]
  calc sublinearSepSeparation u (γ (Real.log s))
      = Real.exp (L (γ (Real.log s))) := (Real.exp_log wS).symm
    _ ≤ Real.exp (α * (Real.log s - Real.log R) + L (γ (Real.log R))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (α * (Real.log s - Real.log R)) *
          sublinearSepSeparation u (γ (Real.log R)) := by
        rw [Real.exp_add, hL, Real.exp_log wR]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_exact_growth_of_sheet_estimate
