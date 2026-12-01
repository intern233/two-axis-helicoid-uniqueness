import TwoAxisHelicoid.ThinSlabUTSBasics
import TwoAxisHelicoid.UTSMinimalGraphCM
import TwoAxisHelicoid.AlmostFlatSubsectorSublinear
import TwoAxisHelicoid.HorizontalProjectionNormBounds

/-!
# Thin-slab UTS window and frame-free decay (Node F3: CM7 Cor 1.14′ / Cor 4.5)

Connects `UTSMinimalGraphCM` / `UTSMinimalGraphFlip` directly to `AlmostFlatMultigraph`:
* `utsGrowthSheets` / `uts_mg_jump_decay_signed` / `uts_mg_uniform_of_growth_signed`
* `almostFlatMultigraph_uts_window`
* `almostFlatMultigraph_uts_normalized_decay` (CM7 Cor 1.14′)
* `almostFlatMultigraph_uts_height_decay` & `almostFlatMultigraph_uts_horizontal_height_decay` (Cor 4.5 / `(III.2.3')`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-! ## Canonical UTS sheet count and unified signed growth theorem -/

/-- Canonical sheet count from `uts_mg_jump_decay` (shared by both positive and negative
separation signs). -/
def utsGrowthSheets : ℝ := Classical.choose uts_mg_jump_decay

theorem utsGrowthSheets_gt_ten : 10 < utsGrowthSheets :=
  (Classical.choose_spec uts_mg_jump_decay).1

theorem utsGrowthSheets_pos : 0 < utsGrowthSheets := by
  linarith [utsGrowthSheets_gt_ten]

/-- The explicit UTS pair constant for `a = b = 1 / 2`:
`utsMgConstant * (1 + 8 * π * sublinearSepSheetGradientConstant)`. -/
def utsPairFactor : ℝ :=
  utsMgConstant * (1 + 8 * Real.pi * sublinearSepSheetGradientConstant)

theorem utsPairFactor_pos : 0 < utsPairFactor := by
  unfold utsPairFactor
  have h1 := uts_mg_constant_pos
  have h2 := Real.pi_pos
  have h3 := sublinearSepSheetGradientConstant_pos
  positivity

/-- Jump decay with the canonical `utsGrowthSheets`, valid for either separation sign. -/
theorem uts_mg_jump_decay_signed {R₀ ε₀ : ℝ} {u : ℂ → ℝ} {k : ℕ} {ℓ : ℤ} (hR : 0 < R₀)
    (hyp : ∀ j : ℕ, j ≤ k →
      SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
        (sublinearSepGraphRegion (2 ^ j * R₀) utsGrowthSheets))
    (hsign : (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        0 < sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z) ∨
      (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z < 0))
    (base : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε₀)
    {ζ : ℂ} (h1 : Real.log R₀ ≤ ζ.re) (h2 : ζ.re ≤ Real.log (2 ^ (k + 1) * R₀))
    (h3 : 2 * Real.pi * ℓ ≤ ζ.im) (h4 : ζ.im ≤ 2 * Real.pi * ℓ + 2 * Real.pi) :
    ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ ≤
      8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
        Real.exp (-(ζ.re - Real.log R₀) / 2) := by
  have hdecay := (Classical.choose_spec uts_mg_jump_decay).2
  rcases hsign with hpos | hneg
  · exact hdecay R₀ ε₀ u k ℓ hR (fun j hj => ⟨hyp j hj, hpos j hj⟩) base ζ h1 h2 h3 h4
  · have h := hdecay R₀ ε₀ (fun w => -u w) k ℓ hR
      (fun j hj => ⟨uts_mg_flip_graph (hyp j hj), fun z hz => by
        rw [uts_mg_flip_separation]; linarith [hneg j hj z hz]⟩)
      (fun s hs => by rw [uts_mg_flip_slope, norm_neg]; exact base s hs)
      ζ h1 h2 h3 h4
    rw [uts_mg_flip_slope, uts_mg_flip_slope] at h
    have heq : ‖-utsMgSlope u (ζ + logarithmicGraphStep) - -utsMgSlope u ζ‖ =
        ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ := by
      rw [← norm_neg]; congr 1; ring
    rwa [heq] at h

/-- Weight identity in `Real.sqrt` form for `a = b = 1 / 2`. -/
theorem uts_mg_weight_half_sqrt {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hρ : 0 < ρ) :
    utsMgWeight (1 / 2) (1 / 2) (Real.log R₁) (Real.log R₂) (Real.log ρ) =
      Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ) := by
  rw [uts_mg_weight_radius (1 / 2) (1 / 2) (Real.log R₁) (Real.log R₂) hρ,
    Real.exp_log hR₁, Real.exp_log hR₂, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- Unified sign-agnostic UTS-M from dyadic sublinear growth with `a = b = 1 / 2` and canonical
`utsGrowthSheets`. -/
theorem uts_mg_uniform_of_growth_signed {u : ℂ → ℝ} {R₀ ε₀ t₁ t₂ : ℝ} {k : ℕ} {ℓ : ℤ}
    (hR : 0 < R₀) (ht₁ : Real.log R₀ ≤ t₁) (ht₂ : t₂ ≤ Real.log (2 ^ (k + 1) * R₀))
    (long : t₁ + 4 ≤ t₂) (hε : 0 < ε₀) (small : ε₀ ≤ 1 / 3)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hyp : ∀ j : ℕ, j ≤ k →
      SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
        (sublinearSepGraphRegion (2 ^ j * R₀) utsGrowthSheets))
    (hsign : (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        0 < sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z) ∨
      (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z < 0))
    (base : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε₀)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ (2 * Real.pi * ℓ + 2 * Real.pi), ‖utsMgSlope u z‖ ≤ ε₀) :
    ∃ V : ℂ, ‖V‖ ≤ ε₀ ∧
      (∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
        utsMgHess u z ≤ utsPairFactor * ε₀ * utsMgWeight (1 / 2) (1 / 2) t₁ t₂ z.re) ∧
      (∀ z : ℂ, t₁ + 1 ≤ z.re → z.re ≤ t₂ - 1 → |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
        ‖utsMgSlope u z - V‖ + utsMgHess u z ≤
          utsPairFactor * ε₀ * utsMgWeight (1 / 2) (1 / 2) t₁ t₂ z.re) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hC := sublinearSepSheetGradientConstant_pos
  have hmin : min (1 / 2 : ℝ) (1 / 2) = 1 / 2 := min_self _
  have hfac : utsMgConstant * (1 + 4 * Real.pi * sublinearSepSheetGradientConstant / min (1 / 2) (1 / 2)) =
      utsPairFactor := by
    rw [hmin]; unfold utsPairFactor; ring
  have hmain := uts_mg_uniform (a := 1 / 2) (b := 1 / 2)
    (Λ := 4 * Real.pi * sublinearSepSheetGradientConstant)
    (by norm_num) le_rfl (by norm_num) le_rfl (by positivity) long hε small (by rwa [hmin])
    smooth minimal slope
    (fun z hz1 hz2 hz3 => by
      have hz3' := abs_le.mp hz3
      have hd := uts_mg_jump_decay_signed hR hyp hsign base (ht₁.trans hz1) (hz2.trans ht₂)
        (by linarith) (by linarith)
      exact uts_mg_jump_hypothesis ht₁ hd hε.le)
  simpa only [hfac] using hmain

/-! ## Direct UTS adapter for `AlmostFlatMultigraph` (Node F3) -/

/-- Region containment helper: translates `sublinearSepGraphRegion (2^j * R₀) utsGrowthSheets`
by `ℓ * 2πi` into `almostFlatLogRegion ρ₁ ρ₂ α N_tot`. -/
private theorem shifted_graphRegion_subset_almostFlatLogRegion
    {ρ₁ ρ₂ α R₀ : ℝ} {N_tot k : ℕ} {ℓ : ℤ}
    (hρ₁ : 0 < ρ₁) (hR₀ : 0 < R₀)
    (hlow : ρ₁ ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ ρ₂)
    (hα1 : α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1))
    (hα2 : 2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      α + 2 * Real.pi * (N_tot : ℝ))
    {j : ℕ} (hj : j ≤ k) {z : ℂ} (hz : z ∈ sublinearSepGraphRegion (2 ^ j * R₀) utsGrowthSheets) :
    z + (ℓ : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot := by
  have hre : (z + (ℓ : ℂ) * logarithmicGraphStep).re = z.re := by
    rw [add_re, uts_mg_step_shift_re, add_zero]
  have him : (z + (ℓ : ℂ) * logarithmicGraphStep).im = z.im + 2 * Real.pi * (ℓ : ℝ) := by
    rw [add_im, uts_mg_step_shift_im]
  have h1 := abs_lt.mp hz.1
  have h2 := abs_lt.mp hz.2
  have hpow_ge : R₀ ≤ 2 ^ j * R₀ := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hR₀]
  have hpow_le : (2 : ℝ) ^ j * R₀ ≤ 2 ^ k * R₀ := by
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
    nlinarith only [h1, hR₀]
  have hlog_l : Real.log ρ₁ ≤ Real.log R₀ - (utsGrowthSheets + 1) := by
    have h := Real.log_le_log hρ₁ hlow
    rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at h
    linarith
  have hlog_u : Real.log (2 ^ k * R₀) + (utsGrowthSheets + 1) ≤ Real.log ρ₂ := by
    have h := Real.log_le_log (by positivity) hhigh
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
    linarith
  have hlog_j1 : Real.log R₀ ≤ Real.log (2 ^ j * R₀) := Real.log_le_log hR₀ hpow_ge
  have hlog_j2 : Real.log (2 ^ j * R₀) ≤ Real.log (2 ^ k * R₀) := Real.log_le_log (by positivity) hpow_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]; linarith
  · rw [hre]; linarith
  · rw [him]; linarith
  · rw [him]; linarith

/-- **UTS on an `AlmostFlatMultigraph` (Cor 4.1).**
For any `AlmostFlatMultigraph` with consistent separation sign, small slope `ε`, and radial/angular
margins of width `utsGrowthSheets + 1` around `[R₀, 2^{k+1} R₀]` and turn `ℓ`: there exists
`V : ℂ` with `‖V‖ ≤ ε` such that on the inner window `e * R₀ ≤ ρ ≤ 2^{k+1} R₀ / e`,
`|θ - (2πℓ + 2π)| ≤ π`:
`‖utsMgSlope u z - V‖ + utsMgHess u z ≤ utsPairFactor * ε * (√(ρ / R₂) + √(R₀ / ρ))`. -/
theorem almostFlatMultigraph_uts_window {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N_tot : ℕ} {ε R₀ : ℝ} {k : ℕ} {ℓ : ℤ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N_tot ε)
    (hρ₁ : 0 < ρ₁) (hR₀ : 0 < R₀)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : ρ₁ ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ ρ₂)
    (hα1 : α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1))
    (hα2 : 2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      α + 2 * Real.pi * (N_tot : ℝ))
    (hsign : (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        0 < sublinearSepSeparation u w) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        sublinearSepSeparation u w < 0)) :
    ∃ V : ℂ, ‖V‖ ≤ ε ∧
      (∀ z : ℂ, Real.log R₀ ≤ z.re → z.re ≤ Real.log (2 ^ (k + 1) * R₀) →
        |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
        utsMgHess u z ≤ utsPairFactor * ε *
          (Real.sqrt (Real.exp z.re / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp z.re))) ∧
      (∀ z : ℂ, Real.log R₀ + 1 ≤ z.re → z.re ≤ Real.log (2 ^ (k + 1) * R₀) - 1 →
        |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
        ‖utsMgSlope u z - V‖ + utsMgHess u z ≤ utsPairFactor * ε *
          (Real.sqrt (Real.exp z.re / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp z.re))) := by
  have hpi := Real.pi_pos
  have hN10 := utsGrowthSheets_gt_ten
  have hsub := mg.sublinearSep hε0.le (by linarith)
  have hshift_sub (j : ℕ) (hj : j ≤ k) (z : ℂ)
      (hz : z ∈ sublinearSepGraphRegion (2 ^ j * R₀) utsGrowthSheets) :
      z + (ℓ : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot :=
    shifted_graphRegion_subset_almostFlatLogRegion hρ₁ hR₀ hlow hhigh hα1 hα2 hj hz
  have hhyp : ∀ j : ℕ, j ≤ k →
      SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
        (sublinearSepGraphRegion (2 ^ j * R₀) utsGrowthSheets) := by
    intro j hj
    refine
      { smooth := fun z hz =>
          (hsub.smooth _ (hshift_sub j hj z hz)).comp z (contDiffAt_id.add contDiffAt_const)
        minimal := fun z hz => by
          have hmin := hsub.minimal _ (hshift_sub j hj z hz)
          have hsm : ContDiffAt ℝ 2 (logarithmicGraph u) (z + (ℓ : ℂ) * logarithmicGraphStep) :=
            (logarithmicGraph_contDiffAt (hsub.smooth _ (hshift_sub j hj z hz))).of_le (by norm_num)
          have hrep := minimal_surface_reparametrization (f := fun w => w + (ℓ : ℂ) * logarithmicGraphStep) hsm
            ((contDiffAt_id (n := 2)).add contDiffAt_const) hmin
          have heq : logarithmicGraph u ∘ (fun w => w + (ℓ : ℂ) * logarithmicGraphStep) =
              logarithmicGraph (fun w => u (w + (ℓ : ℂ) * logarithmicGraphStep)) := by
            funext w
            have hexp : exp (w + (ℓ : ℂ) * logarithmicGraphStep) = exp w := by
              rw [exp_add, logarithmicGraphStep, Complex.exp_int_mul_two_pi_mul_I, mul_one]
            ext i; fin_cases i <;> simp [logarithmicGraph, hexp]
          rwa [heq] at hrep
        gradient := fun z hz => by
          rw [fderiv_comp_add_right]
          have hg := hsub.gradient _ (hshift_sub j hj z hz)
          rwa [add_re, uts_mg_step_shift_re, add_zero] at hg }
  have hsign' : (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        0 < sublinearSepSeparation (fun w => u (w + ℓ * logarithmicGraphStep)) z) ∨
      (∀ j : ℕ, j ≤ k → ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets,
        sublinearSepSeparation (fun w => u (w + ℓ * logarithmicGraphStep)) z < 0) := by
    have hsep_eq (z : ℂ) :
        sublinearSepSeparation (fun w => u (w + ℓ * logarithmicGraphStep)) z =
          sublinearSepSeparation u (z + ℓ * logarithmicGraphStep) := by
      unfold sublinearSepSeparation
      congr 1; ring_nf
    have hmem_pair (j : ℕ) (hj : j ≤ k) (z : ℂ)
        (hz : z ∈ sublinearSepSheetRegion (2 ^ j * R₀) utsGrowthSheets) :
        z + (ℓ : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot ∧
        (z + (ℓ : ℂ) * logarithmicGraphStep) + logarithmicGraphStep ∈
          almostFlatLogRegion ρ₁ ρ₂ α N_tot := by
      have h1 := sublinear_sep_ball_graphRegion hz (Or.inl (mem_ball_self one_pos))
      have h2 := sublinear_sep_ball_graphRegion hz (Or.inr (mem_ball_self one_pos))
      refine ⟨hshift_sub j hj z h1, ?_⟩
      have hrew : z + (ℓ : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
          (z + logarithmicGraphStep) + (ℓ : ℂ) * logarithmicGraphStep := by ring
      rw [hrew]
      exact hshift_sub j hj _ h2
    rcases hsign with hp | hn
    · left; intro j hj z hz
      rw [hsep_eq]; exact hp _ (hmem_pair j hj z hz).1 (hmem_pair j hj z hz).2
    · right; intro j hj z hz
      rw [hsep_eq]; exact hn _ (hmem_pair j hj z hz).1 (hmem_pair j hj z hz).2
  have hbase : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε := by
    intro s hs
    apply almostFlatMultigraph_utsMgSlope_le mg hε0.le
    have hrew : (Real.log R₀ : ℂ) + (ℓ : ℂ) * logarithmicGraphStep + (s : ℂ) * I =
        ((Real.log R₀ : ℂ) + (s : ℂ) * I) + (ℓ : ℂ) * logarithmicGraphStep := by ring
    rw [hrew]
    apply hshift_sub 0 (Nat.zero_le k)
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, one_mul, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero, sub_self, abs_zero]
      linarith
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero, abs_of_nonneg hs.1]
      nlinarith only [hs.2, hN10, Real.pi_pos]
  have hbox_sub : utsMgBox (Real.log R₀) (Real.log (2 ^ (k + 1) * R₀))
      (2 * Real.pi * ℓ + 2 * Real.pi) ⊆ almostFlatLogRegion ρ₁ ρ₂ α N_tot := by
    intro z hz
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_l : Real.log ρ₁ ≤ Real.log R₀ - (utsGrowthSheets + 1) := by
      have h := Real.log_le_log hρ₁ hlow
      rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at h
      linarith
    have hlog_u : Real.log (2 ^ k * R₀) + (utsGrowthSheets + 1) ≤ Real.log ρ₂ := by
      have h := Real.log_le_log (by positivity) hhigh
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
      linarith
    have hlog_succ : Real.log (2 ^ (k + 1) * R₀) = Real.log 2 + Real.log (2 ^ k * R₀) := by
      rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    have him := abs_le.mp hz.2.2
    refine ⟨by linarith only [hz.1, hlog_l, hN10], by linarith only [hz.2.1, hlog_u, hlog_succ, hlog2, hN10],
      by nlinarith only [him.1, hα1, hN10, Real.pi_gt_three],
      by nlinarith only [him.2, hα2, hN10, Real.pi_gt_three]⟩
  obtain ⟨V, hV, hH, hSH⟩ := uts_mg_uniform_of_growth_signed hR₀ le_rfl le_rfl hlong hε0 hε3 htiny
    hhyp hsign' hbase
    (fun z hz => mg.smooth z (hbox_sub hz))
    (fun z hz => mg.minimal z (hbox_sub hz))
    (fun z hz => almostFlatMultigraph_utsMgSlope_le mg hε0.le (hbox_sub hz))
  have hweight (z : ℂ) :
      utsMgWeight (1 / 2) (1 / 2) (Real.log R₀) (Real.log (2 ^ (k + 1) * R₀)) z.re =
        Real.sqrt (Real.exp z.re / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp z.re) := by
    have h1 := uts_mg_weight_half_sqrt hR₀ (by positivity : 0 < 2 ^ (k + 1) * R₀) (Real.exp_pos z.re)
    rwa [Real.log_exp] at h1
  refine ⟨V, hV, fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_⟩
  · simpa only [hweight z] using hH z h1 h2 h3
  · simpa only [hweight z] using hSH z h1 h2 h3

/-- **CM7 Cor 1.14′ (inner normalized decay for an `AlmostFlatMultigraph`).**
If `utsMgSlope u zn = 0` at a point `zn` in the inner half of `[R₀, 2^{k+1} R₀]`, then
`‖utsMgSlope u z‖ ≤ 4 * utsPairFactor * ε * √(R₀ / exp z.re)` for `e * R₀ ≤ exp z.re ≤ exp zn.re`. -/
theorem almostFlatMultigraph_uts_normalized_decay {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N_tot : ℕ} {ε R₀ : ℝ} {k : ℕ} {ℓ : ℤ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N_tot ε)
    (hρ₁ : 0 < ρ₁) (hR₀ : 0 < R₀)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : ρ₁ ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ ρ₂)
    (hα1 : α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1))
    (hα2 : 2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      α + 2 * Real.pi * (N_tot : ℝ))
    (hsign : (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        0 < sublinearSepSeparation u w) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        sublinearSepSeparation u w < 0))
    {zn : ℂ} (hn2 : zn.re ≤ (Real.log R₀ + Real.log (2 ^ (k + 1) * R₀)) / 2)
    (hn3 : |zn.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi)
    (hnorm : utsMgSlope u zn = 0)
    {z : ℂ} (hz1 : Real.log R₀ + 1 ≤ z.re) (hzzn : z.re ≤ zn.re)
    (hz3 : |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi) :
    ‖utsMgSlope u z‖ ≤ 4 * utsPairFactor * ε * Real.sqrt (R₀ / Real.exp z.re) := by
  obtain ⟨V, -, -, hSH⟩ := almostFlatMultigraph_uts_window mg hρ₁ hR₀ hε0 hε3 htiny hlong
    hlow hhigh hα1 hα2 hsign
  have hmid : (Real.log R₀ + Real.log (2 ^ (k + 1) * R₀)) / 2 ≤ Real.log (2 ^ (k + 1) * R₀) - 1 := by
    linarith
  have h1 := hSH z hz1 ((hzzn.trans hn2).trans hmid) hz3
  have h2 := hSH zn (hz1.trans hzzn) (hn2.trans hmid) hn3
  rw [hnorm, zero_sub, norm_neg] at h2
  have hH1 : 0 ≤ utsMgHess u z := norm_nonneg _
  have hH2 : 0 ≤ utsMgHess u zn := norm_nonneg _
  have htri : ‖utsMgSlope u z‖ ≤ ‖utsMgSlope u z - V‖ + ‖V‖ := by
    have := norm_add_le (utsMgSlope u z - V) V
    rwa [sub_add_cancel] at this
  have hR₂_pos : 0 < 2 ^ (k + 1) * R₀ := by positivity
  have hweight_eq (t : ℝ) :
      Real.sqrt (Real.exp t / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp t) =
        utsMgWeight (1 / 2) (1 / 2) (Real.log R₀) (Real.log (2 ^ (k + 1) * R₀)) t := by
    have h := uts_mg_weight_half_sqrt hR₀ hR₂_pos (Real.exp_pos t)
    rw [Real.log_exp] at h
    exact h.symm
  have hwz : utsMgWeight (1 / 2) (1 / 2) (Real.log R₀) (Real.log (2 ^ (k + 1) * R₀)) z.re ≤
      2 * Real.exp (-(1 / 2) * (z.re - Real.log R₀)) :=
    uts_mg_weight_inner_half (by norm_num) le_rfl (by linarith) (hzzn.trans hn2)
  have hwzn : utsMgWeight (1 / 2) (1 / 2) (Real.log R₀) (Real.log (2 ^ (k + 1) * R₀)) zn.re ≤
      2 * Real.exp (-(1 / 2) * (zn.re - Real.log R₀)) :=
    uts_mg_weight_inner_half (by norm_num) le_rfl (by linarith) hn2
  have hmono : Real.exp (-(1 / 2) * (zn.re - Real.log R₀)) ≤
      Real.exp (-(1 / 2) * (z.re - Real.log R₀)) := Real.exp_le_exp.mpr (by linarith)
  have hsqrt_eq : Real.exp (-(1 / 2) * (z.re - Real.log R₀)) = Real.sqrt (R₀ / Real.exp z.re) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hR₀ (Real.exp_pos _)),
      Real.log_div hR₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    congr 1; ring
  have hK : 0 ≤ utsPairFactor * ε := mul_nonneg utsPairFactor_pos.le hε0.le
  rw [hweight_eq z.re] at h1
  rw [hweight_eq zn.re] at h2
  rw [← hsqrt_eq]
  nlinarith only [h1, h2, hH1, hH2, htri, hwz, hwzn, hmono, hK]

/-! ## Frame-free UTS height decay (CM7 Cor 4.5 / `(III.2.3')`) -/

/-- **CM7 Cor 4.5 / `(III.2.3')` (frame-free radial height decay).**
Along a radial ray `t ↦ t + iθ` (`log s ≤ t ≤ log ρ`) where `‖utsMgSlope u - V‖ ≤ C_U * (√(e^t / R₂) + √(R₁ / e^t))`,
the height relative to the tilt-plane normal `n_V = T.symm (utsSlopeUnitNormal V)` changes by at most
`2 * C_U * (√(ρ / R₂) + √(R₁ / ρ)) * ρ`. Zero rotation of `ℝ³` is used. -/
theorem almostFlatMultigraph_uts_height_decay {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε C_U R₁ R₂ s ρ θ : ℝ} {V : ℂ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hCU : 0 ≤ C_U) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hs : 0 < s) (hsρ : s ≤ ρ)
    (hray : ∀ t ∈ Icc (Real.log s) (Real.log ρ),
      (t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
      ‖utsMgSlope u ((t : ℂ) + (θ : ℂ) * I) - V‖ ≤
        C_U * (Real.sqrt (Real.exp t / R₂) + Real.sqrt (R₁ / Real.exp t))) :
    let n_V : Fin 3 → ℝ := T.symm (utsSlopeUnitNormal V)
    |(X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I))) ⬝ᵥ n_V| ≤
      2 * C_U * (Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ)) * ρ := by
  intro n_V
  have hρ : 0 < ρ := lt_of_lt_of_le hs hsρ
  have hlog_le : Real.log s ≤ Real.log ρ := Real.log_le_log hs hsρ
  set ts : ℝ := Real.log s
  set tρ : ℝ := Real.log ρ
  let γ : ℝ → ℂ := fun t => (t : ℂ) + (θ : ℂ) * I
  let hV : ℝ → ℝ := fun t =>
    u (γ t) - (V.re * (Complex.exp (γ t)).re + V.im * (Complex.exp (γ t)).im)
  let G : ℝ → ℝ := fun t =>
    C_U * ((2 / 3 : ℝ) * Real.exp ((3 / 2 : ℝ) * t) / Real.sqrt R₂ +
      2 * Real.sqrt R₁ * Real.exp ((1 / 2 : ℝ) * t))
  -- Exact identity: `(X (Ψ (γ t)) - X (Ψ (γ ts))) ⬝ᵥ n_V = (hV t - hV ts) / √(1 + ‖V‖²)`.
  have hdot_eq (t : ℝ) (ht : t ∈ Icc ts tρ) :
      X (Ψ (γ t)) ⬝ᵥ n_V = hV t / Real.sqrt (1 + ‖V‖ ^ 2) := by
    have h1 : X (Ψ (γ t)) ⬝ᵥ n_V = T (X (Ψ (γ t))) ⬝ᵥ utsSlopeUnitNormal V := by
      have := mg.orthogonal (X (Ψ (γ t))) n_V
      rw [← this]
      simp only [n_V, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1, mg.graph _ (hray t ht).1, utsSlopeUnitNormal]
    simp only [logarithmicGraph, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hV]
    ring
  -- Derivative of `hV` and `G` on `[ts, tρ]`.
  have hhV_deriv (t : ℝ) (ht : t ∈ Icc ts tρ) :
      HasDerivAt hV
        ((Complex.exp (γ t)).re * (utsMgSlope u (γ t) - V).re +
         (Complex.exp (γ t)).im * (utsMgSlope u (γ t) - V).im) t := by
    have hγd : HasDerivAt γ 1 t := by
      simpa [γ] using (hasDerivAt_id t).ofReal_comp.add_const ((θ : ℂ) * I)
    have hdu : HasDerivAt (fun x => u (γ x)) (fderiv ℝ u (γ t) 1) t :=
      ((mg.smooth _ (hray t ht).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd
    have hexp_d : HasDerivAt (fun x => Complex.exp (γ x)) (Complex.exp (γ t)) t := by
      have h1 := ((Complex.hasDerivAt_exp (γ t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγd
      exact h1.congr_deriv (one_smul ℂ _)
    have hre_d : HasDerivAt (fun x => (Complex.exp (γ x)).re) (Complex.exp (γ t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hexp_d
    have him_d : HasDerivAt (fun x => (Complex.exp (γ x)).im) (Complex.exp (γ t)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hexp_d
    have hlin_d := (hre_d.const_mul V.re).fun_add (him_d.const_mul V.im)
    have hdiff := hdu.fun_sub hlin_d
    -- Check `fderiv ℝ u (γ t) 1 = (exp (γ t)).re * (utsMgSlope u (γ t)).re + (exp (γ t)).im * (utsMgSlope u (γ t)).im`.
    have hgrad_id : fderiv ℝ u (γ t) 1 =
        (Complex.exp (γ t)).re * (utsMgSlope u (γ t)).re +
          (Complex.exp (γ t)).im * (utsMgSlope u (γ t)).im := by
      have h1 : utsMgGrad u (γ t) = (starRingEnd ℂ) (Complex.exp (γ t)) * utsMgSlope u (γ t) := by
        unfold utsMgSlope
        rw [← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          map_one, one_mul]
      have h2 := congrArg Complex.re h1
      simpa only [utsMgGrad, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add] using h2
    convert hdiff using 1
    rw [hgrad_id, Complex.sub_re, Complex.sub_im]
    ring
  have hG_deriv (t : ℝ) :
      HasDerivAt G (C_U * (Real.sqrt (Real.exp t / R₂) + Real.sqrt (R₁ / Real.exp t)) * Real.exp t) t := by
    have hd1 : HasDerivAt (fun x => Real.exp ((3 / 2 : ℝ) * x)) ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).exp
    have hd2 : HasDerivAt (fun x => Real.exp ((1 / 2 : ℝ) * x)) ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).exp
    have hcomb := (((hd1.const_mul (2 / 3 : ℝ)).div_const (Real.sqrt R₂)).fun_add
      (hd2.const_mul (2 * Real.sqrt R₁))).const_mul C_U
    convert hcomb using 1
    have hs1 : Real.sqrt (Real.exp t / R₂) * Real.exp t = Real.exp ((3 / 2 : ℝ) * t) / Real.sqrt R₂ := by
      rw [Real.sqrt_div (Real.exp_pos t).le, div_mul_eq_mul_div]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_add]
      congr 1; ring
    have hs2 : Real.sqrt (R₁ / Real.exp t) * Real.exp t = Real.sqrt R₁ * Real.exp ((1 / 2 : ℝ) * t) := by
      rw [Real.sqrt_div hR₁.le, div_mul_eq_mul_div, mul_div_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_sub]
      congr 1; ring
    rw [mul_add, add_mul, mul_assoc C_U, mul_assoc C_U, hs1, hs2]
    ring
  have hderiv_le (t : ℝ) (ht : t ∈ Icc ts tρ) :
      |(Complex.exp (γ t)).re * (utsMgSlope u (γ t) - V).re +
        (Complex.exp (γ t)).im * (utsMgSlope u (γ t) - V).im| ≤
        C_U * (Real.sqrt (Real.exp t / R₂) + Real.sqrt (R₁ / Real.exp t)) * Real.exp t := by
    have hcs : |(Complex.exp (γ t)).re * (utsMgSlope u (γ t) - V).re +
        (Complex.exp (γ t)).im * (utsMgSlope u (γ t) - V).im| ≤
        ‖Complex.exp (γ t)‖ * ‖utsMgSlope u (γ t) - V‖ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      nlinarith only [sq_nonneg ((Complex.exp (γ t)).re * (utsMgSlope u (γ t) - V).im -
        (Complex.exp (γ t)).im * (utsMgSlope u (γ t) - V).re)]
    have hnorm_e : ‖Complex.exp (γ t)‖ = Real.exp t := by
      rw [Complex.norm_exp]; simp [γ]
    rw [hnorm_e] at hcs
    calc _ ≤ Real.exp t * ‖utsMgSlope u (γ t) - V‖ := hcs
      _ ≤ Real.exp t * (C_U * (Real.sqrt (Real.exp t / R₂) + Real.sqrt (R₁ / Real.exp t))) :=
          mul_le_mul_of_nonneg_left (hray t ht).2 (Real.exp_pos t).le
      _ = _ := by ring
  have hG_cont : ContinuousOn G (Icc ts tρ) := fun t _ => (hG_deriv t).continuousAt.continuousWithinAt
  have hhV_cont : ContinuousOn hV (Icc ts tρ) := fun t ht => (hhV_deriv t ht).continuousAt.continuousWithinAt
  have hplus : MonotoneOn (fun t => G t + hV t) (Icc ts tρ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ts tρ)
    · exact hG_cont.add hhV_cont
    · intro t ht
      exact ((hG_deriv t).fun_add (hhV_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [((hG_deriv t).fun_add (hhV_deriv t ht')).deriv]
      linarith [(abs_le.mp (hderiv_le t ht')).1]
  have hminus : MonotoneOn (fun t => G t - hV t) (Icc ts tρ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ts tρ)
    · exact hG_cont.sub hhV_cont
    · intro t ht
      exact ((hG_deriv t).fun_sub (hhV_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [((hG_deriv t).fun_sub (hhV_deriv t ht')).deriv]
      linarith [(abs_le.mp (hderiv_le t ht')).2]
  have hm1 := hplus (left_mem_Icc.mpr hlog_le) (right_mem_Icc.mpr hlog_le) hlog_le
  have hm2 := hminus (left_mem_Icc.mpr hlog_le) (right_mem_Icc.mpr hlog_le) hlog_le
  dsimp only at hm1 hm2
  have hGts_nn : 0 ≤ G ts := by unfold G; positivity
  have hdiff_hV : |hV tρ - hV ts| ≤ G tρ := by
    rw [abs_le]; constructor <;> linarith
  have hGtρ_le : G tρ ≤ 2 * C_U * (Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ)) * ρ := by
    unfold G
    have hsqrt_ρ : Real.exp ((1 / 2 : ℝ) * tρ) = Real.sqrt ρ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hρ]
      congr 1; dsimp [tρ]; ring
    have he1 : Real.exp ((3 / 2 : ℝ) * tρ) / Real.sqrt R₂ = Real.sqrt (ρ / R₂) * ρ := by
      have h1 : Real.exp ((3 / 2 : ℝ) * tρ) = Real.sqrt ρ * ρ := by
        rw [show (3 / 2 : ℝ) * tρ = (1 / 2 : ℝ) * tρ + tρ by ring, Real.exp_add, hsqrt_ρ,
          Real.exp_log hρ]
      rw [h1, Real.sqrt_div hρ.le, div_mul_eq_mul_div]
    have he2 : Real.sqrt R₁ * Real.exp ((1 / 2 : ℝ) * tρ) = Real.sqrt (R₁ / ρ) * ρ := by
      rw [hsqrt_ρ, Real.sqrt_div hR₁.le, div_mul_eq_mul_div]
      have hne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      field_simp [hne]
      rw [Real.sq_sqrt hρ.le]
    rw [mul_div_assoc, he1, mul_assoc (2 : ℝ), he2]
    have hnn1 : 0 ≤ Real.sqrt (ρ / R₂) * ρ := by positivity
    nlinarith only [hCU, hnn1]
  have hdot_sub : (X (Ψ (γ tρ)) - X (Ψ (γ ts))) ⬝ᵥ n_V =
      (hV tρ - hV ts) / Real.sqrt (1 + ‖V‖ ^ 2) := by
    rw [sub_dotProduct, hdot_eq tρ (right_mem_Icc.mpr hlog_le),
      hdot_eq ts (left_mem_Icc.mpr hlog_le), ← sub_div]
  have hW_ge : 1 ≤ Real.sqrt (1 + ‖V‖ ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [sq_nonneg ‖V‖]
  rw [show (Real.log ρ : ℂ) + (θ : ℂ) * I = γ tρ from rfl,
    show (Real.log s : ℂ) + (θ : ℂ) * I = γ ts from rfl, hdot_sub, abs_div,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hW_ge)]
  calc |hV tρ - hV ts| / Real.sqrt (1 + ‖V‖ ^ 2)
      ≤ |hV tρ - hV ts| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hW_ge
    _ = |hV tρ - hV ts| := div_one _
    _ ≤ G tρ := hdiff_hV
    _ ≤ 2 * C_U * (Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ)) * ρ := hGtρ_le

/-- **CM7 Cor 4.5 (horizontal height difference, frame-free).**
Combines `almostFlatMultigraph_uts_height_decay` with a normal tilt bound
`‖σ • n_V - e₃‖ ≤ η_tilt` (`σ = ±1`) to bound the actual horizontal height difference
`|X (Ψ (log ρ + iθ)) 2 - X (Ψ (log s + iθ)) 2|`. -/
theorem almostFlatMultigraph_uts_horizontal_height_decay {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε C_U R₁ R₂ s ρ θ η_tilt σ : ℝ} {V : ℂ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hCU : 0 ≤ C_U) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hs : 0 < s) (hsρ : s ≤ ρ)
    (hray : ∀ t ∈ Icc (Real.log s) (Real.log ρ),
      (t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
      ‖utsMgSlope u ((t : ℂ) + (θ : ℂ) * I) - V‖ ≤
        C_U * (Real.sqrt (Real.exp t / R₂) + Real.sqrt (R₁ / Real.exp t)))
    (hσ : σ = 1 ∨ σ = -1)
    (htilt : ‖coordinateToEuclidean (σ • T.symm (utsSlopeUnitNormal V)) -
      coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ η_tilt) :
    |X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 2 - X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)) 2| ≤
      2 * C_U * (Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ)) * ρ +
        η_tilt * dist (coordinateToEuclidean (X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))))
          (coordinateToEuclidean (X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)))) := by
  set n_V : Fin 3 → ℝ := T.symm (utsSlopeUnitNormal V)
  set Δ : Fin 3 → ℝ :=
    X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I))
  have h1 := almostFlatMultigraph_uts_height_decay mg hCU hR₁ hR₂ hs hsρ hray
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdot_split : Δ 2 = Δ ⬝ᵥ (σ • n_V) +
      ⟪coordinateToEuclidean Δ,
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ) - coordinateToEuclidean (σ • n_V)⟫ := by
    rw [inner_sub_right, cartesian_vertical_physical_inner, coordinateToEuclidean_apply,
      coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    ring
  have h2 : |Δ ⬝ᵥ (σ • n_V)| ≤ 2 * C_U * (Real.sqrt (ρ / R₂) + Real.sqrt (R₁ / ρ)) * ρ := by
    rw [dotProduct_smul, smul_eq_mul, abs_mul, hσ_abs, one_mul]
    exact h1
  have h3 : |⟪coordinateToEuclidean Δ,
      coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ) - coordinateToEuclidean (σ • n_V)⟫| ≤
      η_tilt * dist (coordinateToEuclidean (X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))))
        (coordinateToEuclidean (X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)))) := by
    have hcs := abs_real_inner_le_norm (coordinateToEuclidean Δ)
      (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ) - coordinateToEuclidean (σ • n_V))
    rw [norm_sub_rev] at hcs
    have hdist : ‖coordinateToEuclidean Δ‖ =
        dist (coordinateToEuclidean (X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))))
          (coordinateToEuclidean (X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)))) := by
      rw [dist_eq_norm, ← map_sub]
    rw [hdist] at hcs
    calc _ ≤ dist (coordinateToEuclidean (X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))))
            (coordinateToEuclidean (X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)))) *
            ‖coordinateToEuclidean (σ • n_V) - coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ := hcs
      _ ≤ dist _ _ * η_tilt := mul_le_mul_of_nonneg_left htilt dist_nonneg
      _ = _ := mul_comm _ _
  have hΔ2 : Δ 2 = X (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 2 -
      X (Ψ ((Real.log s : ℂ) + (θ : ℂ) * I)) 2 := rfl
  rw [← hΔ2, hdot_split]
  exact (abs_add_le _ _).trans (add_le_add h2 h3)


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.utsGrowthSheets_gt_ten
#print axioms TwoAxisHelicoid.uts_mg_jump_decay_signed
#print axioms TwoAxisHelicoid.uts_mg_uniform_of_growth_signed
#print axioms TwoAxisHelicoid.almostFlatMultigraph_uts_window
#print axioms TwoAxisHelicoid.almostFlatMultigraph_uts_normalized_decay
#print axioms TwoAxisHelicoid.almostFlatMultigraph_uts_height_decay
#print axioms TwoAxisHelicoid.almostFlatMultigraph_uts_horizontal_height_decay
