import TwoAxisHelicoid.MinimalGraphIsothermal
import TwoAxisHelicoid.MinimalChartComplexData
import TwoAxisHelicoid.GraphPhysicalGeometry
import TwoAxisHelicoid.GraphMeanCurvature
import TwoAxisHelicoid.MinimalSurfaceReparametrization
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bers–Lewy Removable Singularity for Punctured Small-Slope Minimal Graphs

This file proves the classical Bers–Lewy removable singularity theorem for a `C^∞` minimal graph
`u : ℂ → ℝ` defined on a punctured disk `ball 0 r₀ \ {0}` with small gradient `‖fderiv ℝ u z‖ ≤ 1/16`
and continuous extension `u 0 = 0`:

  `bers_lewy_removable_singularity`: `ContDiffAt ℝ ∞ u 0 ∧ MinimalGraphEquation u 0`.

## Proof Outline (Zero `sorry`, Zero `TraceData`, Pure Standard Axioms)
1. Using the closed conjugate 1-form `ω_form = graphConjugateForm (graphSlope u 1) (graphSlope u I)`
   from `MinimalGraphClosedForm.lean`, define the global conjugate coordinate directly by radial
   integration from `0`: `η(z) = ∫ t in 0..1, ω_form (t • z) z`.
2. For any `z₀ ∈ ball 0 r₀ \ {0}` and `w ∈ ball z₀ ρ ⊆ ball 0 r₀ \ {0}`, Fubini's theorem applied to
   `∂_s [ω_form(t•γ(s))(γ(s))] = ∂_t [t • ω_form(t•γ(s))(w - z₀)]` on `[0, 1] × [ε, 1]` and letting `ε → 0⁺`
   shows `η w - η z₀ = η_loc w - η_loc z₀`, where `η_loc` is the local primitive from
   `minimal_graph_horizontal_conjugate`. Hence `η` is `C^∞` on `ball 0 r₀ \ {0}` with `dη = ω_form`.
3. From `‖fderiv ℝ u z‖ ≤ 1/16`, we get `|A| ≤ 1/256`, `|B - 1| ≤ 1/64`, `|η(z) - z.im| ≤ ‖z‖/32`.
   Along every vertical slice `x = const`, `y ↦ η ⟨x, y⟩` is continuous and strictly increasing,
   so by IVT `Φ(z) = ⟨z.re, η z⟩` admits a global inverse `Ψ : ball 0 (r₀/4) → ball 0 (r₀/2)` with
   `Ψ 0 = 0`, `‖Ψ ζ‖ ≤ 2 ‖ζ‖`, and `Ψ` is `C^∞` on `ball 0 (r₀/4) \ {0}` (by IFT).
4. By `graph_horizontal_metric_identity`, `Y_conf := euclideanGraph u ∘ Ψ` is conformal and minimal on
   `ball 0 (r₀/4) \ {0}`. By `minimal_chart_actual_complex_data`, each component of
   `immersionComplexCoefficient Y_conf` is holomorphic and bounded (`‖·‖ ≤ 16`) on `ball 0 (r₀/4) \ {0}`.
5. By Riemann's removable singularity theorem (`Complex.differentiableOn_update_limUnder_of_bddAbove`)
   and exactness on `ball 0 (r₀/4)`, `Y_conf` equals the real part of a holomorphic primitive on
   `ball 0 (r₀/4)` (using connectedness of `ball 0 (r₀/4) \ {0}` and continuity at `0`).
   Hence `Y_conf` and `Ψ = (Y_conf·0, Y_conf·1)` are `C^∞` at `0`.
6. Since `(fderiv ℝ Ψ 0 v).re = v.re` and `(fderiv ℝ Ψ 0 I).im ≥ 32/33 > 0`, `fderiv ℝ Ψ 0` is
   bijective, so `Ψ` has a `C^∞` local inverse `Φ_inv` at `0` with `u =ᶠ[𝓝 0] (fun z => Y_conf (Φ_inv z) 2)`.
   Thus `ContDiffAt ℝ ∞ u 0`, and `MinimalGraphEquation u 0` follows by continuity from `ball 0 r₀ \ {0}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper

open Complex Set Metric Filter Topology MeasureTheory Function
open scoped Topology ContDiff

/-! ### Part 1: Elementary Slope & Conjugate Form Bounds -/

private lemma conj_coeff_bounds {p q : ℝ} (hp : |p| ≤ 1 / 16) (hq : |q| ≤ 1 / 16) :
    1 ≤ graphAreaWeight p q ∧ graphAreaWeight p q ≤ 1 + 1 / 128 ∧
    |graphConjugateA p q| ≤ 1 / 256 ∧ |graphConjugateB p q - 1| ≤ 1 / 64 := by
  have hp2 : p ^ 2 ≤ 1 / 256 := by
    have := mul_self_le_mul_self (abs_nonneg p) hp
    nlinarith [sq_abs p]
  have hq2 : q ^ 2 ≤ 1 / 256 := by
    have := mul_self_le_mul_self (abs_nonneg q) hq
    nlinarith [sq_abs q]
  set W := graphAreaWeight p q
  have hW_pos : 0 < W := graphAreaWeight_pos p q
  have hW_sq : W ^ 2 = 1 + p ^ 2 + q ^ 2 := graphAreaWeight_sq p q
  have hW_ge : 1 ≤ W := by
    nlinarith [sq_nonneg p, sq_nonneg q, hW_sq, hW_pos]
  have hW_le : W ≤ 1 + 1 / 128 := by
    nlinarith [hp2, hq2, hW_sq, hW_pos]
  have hA : |graphConjugateA p q| ≤ 1 / 256 := by
    unfold graphConjugateA
    rw [abs_div, abs_mul, abs_of_pos hW_pos]
    rw [div_le_iff₀ hW_pos]
    have hpq : |p| * |q| ≤ 1 / 256 := by
      have := mul_le_mul hp hq (abs_nonneg q) (by norm_num)
      linarith
    nlinarith [hW_ge]
  have hB : |graphConjugateB p q - 1| ≤ 1 / 64 := by
    unfold graphConjugateB
    rw [abs_le]
    have hdiff : (1 + q ^ 2) / W - 1 = (1 + q ^ 2 - W) / W := by
      field_simp [hW_pos.ne']
    rw [hdiff]
    constructor
    · rw [le_div_iff₀ hW_pos]; nlinarith [sq_nonneg q, hW_le, hW_ge]
    · rw [div_le_iff₀ hW_pos]; nlinarith [hq2, hW_ge]
  exact ⟨hW_ge, hW_le, hA, hB⟩

private lemma conj_form_bounds {u : ℂ → ℝ} {z : ℂ} (hgrad : ‖fderiv ℝ u z‖ ≤ 1 / 16) (v : ℂ) :
    |graphConjugateForm (graphSlope u 1) (graphSlope u I) z v - v.im| ≤ (1 / 32) * ‖v‖ ∧
    |graphConjugateForm (graphSlope u 1) (graphSlope u I) z v| ≤ 2 * ‖v‖ := by
  have hp : |graphSlope u 1 z| ≤ 1 / 16 := by
    calc |graphSlope u 1 z| = ‖fderiv ℝ u z 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u z‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 16 := by rw [norm_one, mul_one]; exact hgrad
  have hq : |graphSlope u I z| ≤ 1 / 16 := by
    calc |graphSlope u I z| = ‖fderiv ℝ u z I‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u z‖ * ‖(I : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 16 := by rw [norm_I, mul_one]; exact hgrad
  obtain ⟨_, _, hA, hB⟩ := conj_coeff_bounds hp hq
  have hre : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have him : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have hval : graphConjugateForm (graphSlope u 1) (graphSlope u I) z v =
      graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
      graphConjugateB (graphSlope u 1 z) (graphSlope u I z) * v.im := rfl
  rw [hval]
  have hsub : |graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
      graphConjugateB (graphSlope u 1 z) (graphSlope u I z) * v.im - v.im| ≤ (1 / 32) * ‖v‖ := by
    have hrw : graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
        graphConjugateB (graphSlope u 1 z) (graphSlope u I z) * v.im - v.im =
        graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
        (graphConjugateB (graphSlope u 1 z) (graphSlope u I z) - 1) * v.im := by ring
    rw [hrw]
    calc |graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
          (graphConjugateB (graphSlope u 1 z) (graphSlope u I z) - 1) * v.im|
        ≤ |graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re| +
          |(graphConjugateB (graphSlope u 1 z) (graphSlope u I z) - 1) * v.im| := abs_add_le _ _
      _ = |graphConjugateA (graphSlope u 1 z) (graphSlope u I z)| * |v.re| +
          |graphConjugateB (graphSlope u 1 z) (graphSlope u I z) - 1| * |v.im| := by
            rw [abs_mul, abs_mul]
      _ ≤ (1 / 256) * ‖v‖ + (1 / 64) * ‖v‖ := by
            gcongr
      _ ≤ (1 / 32) * ‖v‖ := by nlinarith [norm_nonneg v]
  refine ⟨hsub, ?_⟩
  have htri := abs_add_le (graphConjugateA (graphSlope u 1 z) (graphSlope u I z) * v.re +
      graphConjugateB (graphSlope u 1 z) (graphSlope u I z) * v.im - v.im) v.im
  simp only [sub_add_cancel] at htri
  linarith [htri, hsub, him, norm_nonneg v]

/-! ### Part 2: Connectedness of Punctured Disk -/

private lemma isPreconnected_ball_diff_zero {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : ℂ) r \ {(0 : ℂ)}) := by
  let S₁ : Set ℂ := {z ∈ ball (0 : ℂ) r | 0 < z.re}
  let S₂ : Set ℂ := {z ∈ ball (0 : ℂ) r | 0 < z.im}
  let S₃ : Set ℂ := {z ∈ ball (0 : ℂ) r | z.re < 0}
  let S₄ : Set ℂ := {z ∈ ball (0 : ℂ) r | z.im < 0}
  have hS₁ : IsPreconnected S₁ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hS₂ : IsPreconnected S₂ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hS₃ : IsPreconnected S₃ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hS₄ : IsPreconnected S₄ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hunion : ball (0 : ℂ) r \ {(0 : ℂ)} = ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    ext z
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, S₁, S₂, S₃, S₄, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzb, hzne⟩
      by_cases hre : z.re ≠ 0
      · rcases lt_or_gt_of_ne hre with h | h
        · left; right; exact ⟨hzb, h⟩
        · left; left; left; exact ⟨hzb, h⟩
      · push Not at hre
        have him : z.im ≠ 0 := fun h => hzne (Complex.ext hre h)
        rcases lt_or_gt_of_ne him with h | h
        · right; exact ⟨hzb, h⟩
        · left; left; right; exact ⟨hzb, h⟩
    · rintro (((⟨hzb, h⟩ | ⟨hzb, h⟩) | ⟨hzb, h⟩) | ⟨hzb, h⟩)
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
  rw [hunion]
  have h12 : (S₁ ∩ S₂).Nonempty := ⟨⟨r / 4, r / 4⟩, by
    have hnorm : ‖(⟨r / 4, r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨r / 4, r / 4⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 + (r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨r / 4, r / 4⟩ : ℂ)]
    exact ⟨⟨by simpa [mem_ball, dist_zero_right] using hnorm, by positivity⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by positivity⟩⟩⟩
  have h23 : ((S₁ ∪ S₂) ∩ S₃).Nonempty := ⟨⟨-r / 4, r / 4⟩, by
    have hnorm : ‖(⟨-r / 4, r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨-r / 4, r / 4⟩ : ℂ)‖ ^ 2 = (-r / 4) ^ 2 + (r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨-r / 4, r / 4⟩ : ℂ)]
    exact ⟨Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by positivity⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩⟩⟩
  have h34 : (((S₁ ∪ S₂) ∪ S₃) ∩ S₄).Nonempty := ⟨⟨-r / 4, -r / 4⟩, by
    have hnorm : ‖(⟨-r / 4, -r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨-r / 4, -r / 4⟩ : ℂ)‖ ^ 2 = (-r / 4) ^ 2 + (-r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨-r / 4, -r / 4⟩ : ℂ)]
    exact ⟨Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩⟩⟩
  exact ((hS₁.union' h12 hS₂).union' h23 hS₃).union' h34 hS₄

/-! ### Part 3: Main Bers–Lewy Removable Singularity Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Bers–Lewy Removable Singularity Theorem**:
a `C^∞` minimal graph `u` on a punctured disk `ball 0 r₀ \ {0}` with small slope `‖∇ u‖ ≤ 1/16`
and continuous value `u 0 = 0` extends `C^∞` across `0` and satisfies `MinimalGraphEquation u 0`. -/
theorem bers_lewy_removable_singularity {u : ℂ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hsm : ∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ContDiffAt ℝ ∞ u z)
    (hmin : ∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, MinimalGraphEquation u z)
    (hgrad : ∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ‖fderiv ℝ u z‖ ≤ 1 / 16)
    (hu0 : u 0 = 0) (hcont0 : ContinuousAt u 0) :
    ContDiffAt ℝ ∞ u 0 ∧ MinimalGraphEquation u 0 := by
  classical
  let U₀ : Set ℂ := ball (0 : ℂ) r₀ \ {(0 : ℂ)}
  let p : ℂ → ℝ := graphSlope u 1
  let q : ℂ → ℝ := graphSlope u I
  let ω_form : ℂ → (ℂ →L[ℝ] ℝ) := graphConjugateForm p q
  have hω_sm : ∀ z ∈ U₀, ContDiffAt ℝ ∞ ω_form z := fun z hz =>
    graphConjugateForm_smooth
      (((hsm z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      (((hsm z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have hω_symm : ∀ z ∈ U₀, ∀ v w : ℂ, fderiv ℝ ω_form z v w = fderiv ℝ ω_form z w v := fun z hz v w => by
    have hsm2 : ContDiffAt ℝ 2 u z := (hsm z hz).of_le (by norm_num)
    apply minimal_graph_conjugate_closed (graphSlope_smooth hsm2 1) (graphSlope_smooth hsm2 I) _ (hmin z hz)
    rw [graphSlope_fderiv hsm2, graphSlope_fderiv hsm2]
    exact ((hsm z hz).isSymmSndFDerivAt (by simp)).eq I 1
  have hscale_in : ∀ {z : ℂ} {t : ℝ}, z ∈ U₀ → 0 < t → t ≤ 1 → (t : ℝ) • z ∈ U₀ := by
    intro z t hz ht0 ht1
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have hz_lt : ‖z‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hz.1
      nlinarith [norm_nonneg z]
    · intro h0
      exact hz.2 ((smul_eq_zero.mp h0).resolve_left ht0.ne')
  -- Step 1: Global conjugate `η(z) = ∫ t in 0..1, ω_form (t • z) z`.
  let η : ℂ → ℝ := fun z => ∫ t in (0 : ℝ)..1, ω_form (t • z) z
  have hη0 : η 0 = 0 := by simp [η]
  have hint_rad : ∀ z ∈ U₀, IntervalIntegrable (fun t : ℝ => ω_form (t • z) z) volume 0 1 := by
    intro z hz
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hcont_Ioc : ContinuousOn (fun t : ℝ => ω_form (t • z) z) (Ioc 0 1) := fun t ht => by
      have htz : t • z ∈ U₀ := hscale_in hz ht.1 ht.2
      have h1 : ContinuousAt (fun s : ℝ => ω_form (s • z)) t :=
        ((hω_sm _ htz).continuousAt).comp (f := fun s : ℝ => s • z)
          (continuousAt_id.smul continuousAt_const)
      exact (h1.clm_apply continuousAt_const).continuousWithinAt
    refine Integrable.mono' (integrableOn_const (C := 2 * ‖z‖) (hs := measure_Ioc_lt_top.ne))
      (hcont_Ioc.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact (conj_form_bounds (hgrad _ (hscale_in hz ht.1 ht.2)) z).2
  have hη_close : ∀ z ∈ ball (0 : ℂ) r₀, |η z - z.im| ≤ (1 / 32) * ‖z‖ := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [hη0]
    · have hzU : z ∈ U₀ := ⟨hz, hz0⟩
      have hsub_eq : η z - z.im = ∫ t in (0 : ℝ)..1, (ω_form (t • z) z - z.im) := by
        rw [intervalIntegral.integral_sub (hint_rad z hzU) intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp [η]
      rw [hsub_eq, ← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 32) * ‖z‖)
        (a := (0 : ℝ)) (b := 1) (f := fun t => ω_form (t • z) z - z.im) (fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          exact (conj_form_bounds (hgrad _ (hscale_in hzU ht.1 ht.2)) z).1)
      simpa using hle
  -- Step 2: `η` equals a local primitive on every ball `ball z ρ ⊆ U₀`, hence `HasFDerivAt η (ω_form z) z`.
  have hη_fderiv : ∀ z ∈ U₀, HasFDerivAt η (ω_form z) z := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hz_lt : ‖z‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hz.1
    set ρ : ℝ := min (‖z‖ / 2) ((r₀ - ‖z‖) / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hz_pos) (half_pos (sub_pos.mpr hz_lt))
    have hball_sub : ball z ρ ⊆ U₀ := by
      intro w hw
      have hdw : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - z) z
        have hρ2 : ρ ≤ (r₀ - ‖z‖) / 2 := min_le_right _ _
        linarith
      · intro hw0
        rw [hw0, zero_sub, norm_neg] at hdw
        have hρ1 : ρ ≤ ‖z‖ / 2 := min_le_left _ _
        linarith
    obtain ⟨η_loc, hη_loc⟩ := minimal_graph_horizontal_conjugate isOpen_ball (convex_ball z ρ)
      (fun w hw => (hsm w (hball_sub hw)).of_le (by norm_num))
      (fun w hw => hmin w (hball_sub hw))
    have hagree : ∀ w ∈ ball z ρ, η w - η z = η_loc w - η_loc z := by
      intro w hw
      let v : ℂ := w - z
      let γ : ℝ → ℂ := fun s => z + s • v
      have hγ_ball : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball z ρ := fun s hs => by
        have hconv := (convex_ball z ρ) (mem_ball_self hρ_pos) hw (sub_nonneg.mpr hs.2) hs.1
          (sub_add_cancel 1 s)
        have heq : (1 - s) • z + s • w = γ s := by
          simp only [γ, v, sub_smul, one_smul, smul_sub]; abel
        rwa [heq] at hconv
      have hγ_U : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U₀ := fun s hs => hball_sub (hγ_ball s hs)
      have hloc_ftc : η_loc w - η_loc z = ∫ s in (0 : ℝ)..1, ω_form (γ s) v := by
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => η_loc (γ r)) (ω_form (γ s) v) s := by
          intro s hs
          rw [uIcc_of_le zero_le_one] at hs
          have hγd : HasDerivAt γ v s := by
            simpa only [γ, one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
          exact (hη_loc (γ s) (hγ_ball s hs)).comp_hasDerivAt s hγd
        have hint : IntervalIntegrable (fun s => ω_form (γ s) v) volume 0 1 := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le zero_le_one]
          intro s hs
          have h1 : ContinuousAt (fun r => ω_form (γ r)) s :=
            (hω_sm _ (hγ_U s hs)).continuousAt.comp (f := γ)
              (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          exact (h1.clm_apply continuousAt_const).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ1 : γ 1 = w := by simp [γ, v]
        rw [hγ0, hγ1] at hftc
        exact hftc.symm
      -- For every `ε ∈ Ioo 0 1`, Fubini on `[0, 1] × [ε, 1]` gives the exact boundary identity.
      have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
          |(η w - η z) - (η_loc w - η_loc z)| ≤ (2 * ‖w‖ + 2 * ‖z‖ + 2 * ‖v‖) * ε := by
        intro ε hε0 hε1
        let H : ℝ × ℝ → ℝ := fun st =>
          ω_form (st.2 • γ st.1) v + st.2 * fderiv ℝ ω_form (st.2 • γ st.1) v (γ st.1)
        have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc ε 1) := by
          rintro ⟨s, t⟩ ⟨hs, ht⟩
          have hstU : t • γ s ∈ U₀ := hscale_in (hγ_U s hs) (lt_of_lt_of_le hε0 ht.1) ht.2
          have hmap_cont : ContinuousAt (fun p : ℝ × ℝ => p.2 • γ p.1) (s, t) :=
            continuousAt_snd.smul
              (continuousAt_const.add (continuousAt_fst.smul continuousAt_const))
          have hγ_cont : ContinuousAt (fun p : ℝ × ℝ => γ p.1) (s, t) :=
            continuousAt_const.add (continuousAt_fst.smul continuousAt_const)
          have h1 : ContinuousAt (fun p : ℝ × ℝ => ω_form (p.2 • γ p.1) v) (s, t) :=
            ((hω_sm _ hstU).continuousAt.comp (f := fun p : ℝ × ℝ => p.2 • γ p.1) hmap_cont).clm_apply
              continuousAt_const
          have hDω_cont : ContinuousAt (fderiv ℝ ω_form) (t • γ s) :=
            ((hω_sm _ hstU).fderiv_right (m := 1) (by simp)).continuousAt
          have h2 : ContinuousAt (fun p : ℝ × ℝ =>
              p.2 * fderiv ℝ ω_form (p.2 • γ p.1) v (γ p.1)) (s, t) :=
            continuousAt_snd.mul
              (((hDω_cont.comp (f := fun p : ℝ × ℝ => p.2 • γ p.1) hmap_cont).clm_apply
                continuousAt_const).clm_apply hγ_cont)
          exact (h1.add h2).continuousWithinAt
        have hH_int : Integrable (Function.uncurry fun s t => H (s, t))
            ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc ε 1))) := by
          rw [Measure.prod_restrict]
          have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc ε 1) := isCompact_Icc.prod isCompact_Icc
          exact (hH_cont.integrableOn_compact hcomp).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        have hswap := MeasureTheory.integral_integral_swap hH_int
        have hLHS_s : ∀ t ∈ Icc ε 1,
            ∫ s in (0 : ℝ)..1, H (s, t) = ω_form (t • w) w - ω_form (t • z) z := by
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
          have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun r => ω_form (t • γ r) (γ r)) (H (s, t)) s := by
            intro s hs
            rw [uIcc_of_le zero_le_one] at hs
            have hstU : t • γ s ∈ U₀ := hscale_in (hγ_U s hs) ht0 ht.2
            have hγd : HasDerivAt γ v s := by
              simpa only [γ, one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
            have htγd : HasDerivAt (fun r => t • γ r) (t • v) s := hγd.const_smul t
            have hωd :=
              ((hω_sm _ hstU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s htγd
            have hprod := hωd.clm_apply hγd
            have heq : fderiv ℝ ω_form (t • γ s) (t • v) (γ s) + ω_form (t • γ s) v = H (s, t) := by
              simp only [H, map_smul, smul_apply, smul_eq_mul]; ring
            simpa only [Function.comp_apply, heq] using hprod
          have hint_s : IntervalIntegrable (fun s => H (s, t)) volume 0 1 := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le zero_le_one]
            exact hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
              (fun s hs => ⟨hs, ht⟩)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s
          have hγ0 : γ 0 = z := by simp [γ]
          have hγ1 : γ 1 = w := by simp [γ, v]
          simpa only [hγ0, hγ1] using hftc
        have hRHS_t : ∀ s ∈ Icc (0 : ℝ) 1,
            ∫ t in ε..1, H (s, t) = ω_form (γ s) v - ε * ω_form (ε • γ s) v := by
          intro s hs
          have hderiv : ∀ t ∈ uIcc ε 1,
              HasDerivAt (fun r => r * ω_form (r • γ s) v) (H (s, t)) t := by
            intro t ht
            rw [uIcc_of_le hε1.le] at ht
            have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
            have hstU : t • γ s ∈ U₀ := hscale_in (hγ_U s hs) ht0 ht.2
            have hrgd : HasDerivAt (fun r : ℝ => r • γ s) (γ s) t := by
              simpa only [one_smul] using (hasDerivAt_id' t).smul_const (γ s)
            have hωd : HasDerivAt (fun r => ω_form (r • γ s) v)
                (fderiv ℝ ω_form (t • γ s) (γ s) v) t := by
              have h1 := (((hω_sm _ hstU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hrgd).clm_apply
                (hasDerivAt_const t v)
              simpa only [Function.comp_apply, map_zero, add_zero] using h1
            have hprod := (hasDerivAt_id' t).mul hωd
            have heq : 1 * ω_form (t • γ s) v + t * fderiv ℝ ω_form (t • γ s) (γ s) v = H (s, t) := by
              simp only [H, one_mul, hω_symm _ hstU v (γ s)]
            change HasDerivAt (fun r => r * ω_form (r • γ s) v) _ t at hprod
            rwa [heq] at hprod
          have hint_t : IntervalIntegrable (fun t => H (s, t)) volume ε 1 := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hε1.le]
            exact hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
              (fun t ht => ⟨hs, ht⟩)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t
          simpa only [one_smul, one_mul] using hftc
        have hswap_int : (∫ t in ε..1, (ω_form (t • w) w - ω_form (t • z) z)) =
            ∫ s in (0 : ℝ)..1, (ω_form (γ s) v - ε * ω_form (ε • γ s) v) := by
          calc (∫ t in ε..1, (ω_form (t • w) w - ω_form (t • z) z))
              = ∫ t in Ioc ε 1, (ω_form (t • w) w - ω_form (t • z) z) :=
                  intervalIntegral.integral_of_le hε1.le
            _ = ∫ t in Ioc ε 1, (∫ s in Ioc (0 : ℝ) 1, H (s, t)) := by
                  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
                  rw [← intervalIntegral.integral_of_le zero_le_one,
                    hLHS_s t (Ioc_subset_Icc_self ht)]
            _ = ∫ s in Ioc (0 : ℝ) 1, (∫ t in Ioc ε 1, H (s, t)) := hswap.symm
            _ = ∫ s in Ioc (0 : ℝ) 1, (ω_form (γ s) v - ε * ω_form (ε • γ s) v) := by
                  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
                  rw [← intervalIntegral.integral_of_le hε1.le,
                    hRHS_t s (Ioc_subset_Icc_self hs)]
            _ = ∫ s in (0 : ℝ)..1, (ω_form (γ s) v - ε * ω_form (ε • γ s) v) :=
                  (intervalIntegral.integral_of_le zero_le_one).symm
        have hwU : w ∈ U₀ := hball_sub hw
        have hε_uIcc : ε ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; exact ⟨hε0.le, hε1.le⟩
        have hw_split : η w - ∫ t in ε..1, ω_form (t • w) w = ∫ t in (0 : ℝ)..ε, ω_form (t • w) w := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((hint_rad w hwU).mono_set (uIcc_subset_uIcc_left hε_uIcc))
            ((hint_rad w hwU).mono_set (uIcc_subset_uIcc_right hε_uIcc))
          change (∫ t in (0 : ℝ)..1, ω_form (t • w) w) - ∫ t in ε..1, ω_form (t • w) w =
            ∫ t in (0 : ℝ)..ε, ω_form (t • w) w
          rw [← h1]; ring
        have hz_split : η z - ∫ t in ε..1, ω_form (t • z) z = ∫ t in (0 : ℝ)..ε, ω_form (t • z) z := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((hint_rad z hz).mono_set (uIcc_subset_uIcc_left hε_uIcc))
            ((hint_rad z hz).mono_set (uIcc_subset_uIcc_right hε_uIcc))
          change (∫ t in (0 : ℝ)..1, ω_form (t • z) z) - ∫ t in ε..1, ω_form (t • z) z =
            ∫ t in (0 : ℝ)..ε, ω_form (t • z) z
          rw [← h1]; ring
        have hLHS_sub : ∫ t in ε..1, (ω_form (t • w) w - ω_form (t • z) z) =
            (∫ t in ε..1, ω_form (t • w) w) - ∫ t in ε..1, ω_form (t • z) z :=
          intervalIntegral.integral_sub
            ((hint_rad w hwU).mono_set (uIcc_subset_uIcc_right hε_uIcc))
            ((hint_rad z hz).mono_set (uIcc_subset_uIcc_right hε_uIcc))
        have hint_γ1 : IntervalIntegrable (fun s => ω_form (γ s) v) volume 0 1 := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le zero_le_one]
          intro s hs
          have hγc : ContinuousAt γ s := by dsimp [γ]; fun_prop
          exact (((hω_sm _ (hγ_U s hs)).continuousAt.comp (f := γ) hγc).clm_apply
              continuousAt_const).continuousWithinAt
        have hint_γε : IntervalIntegrable (fun s => ε * ω_form (ε • γ s) v) volume 0 1 := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le zero_le_one]
          intro s hs
          have hεγc : ContinuousAt (fun r : ℝ => ε • γ r) s := by dsimp [γ]; fun_prop
          exact (continuousAt_const.mul
            (((hω_sm _ (hscale_in (hγ_U s hs) hε0 hε1.le)).continuousAt.comp (f := fun r : ℝ => ε • γ r) hεγc).clm_apply
                  continuousAt_const)).continuousWithinAt
        have hRHS_sub : ∫ s in (0 : ℝ)..1, (ω_form (γ s) v - ε * ω_form (ε • γ s) v) =
            (∫ s in (0 : ℝ)..1, ω_form (γ s) v) - ∫ s in (0 : ℝ)..1, ε * ω_form (ε • γ s) v :=
          intervalIntegral.integral_sub hint_γ1 hint_γε
        have hdiff_eq : (η w - η z) - (η_loc w - η_loc z) =
            (∫ t in (0 : ℝ)..ε, ω_form (t • w) w) - (∫ t in (0 : ℝ)..ε, ω_form (t • z) z) -
              (∫ s in (0 : ℝ)..1, ε * ω_form (ε • γ s) v) := by
          rw [hloc_ftc]; linarith [hswap_int, hLHS_sub, hRHS_sub, hw_split, hz_split]
        have hb_w : |∫ t in (0 : ℝ)..ε, ω_form (t • w) w| ≤ (2 * ‖w‖) * ε := by
          rw [← Real.norm_eq_abs]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖w‖)
            (a := (0 : ℝ)) (b := ε) (f := fun t => ω_form (t • w) w) (fun t ht => by
              rw [Set.uIoc_of_le hε0.le] at ht
              rw [Real.norm_eq_abs]
              exact (conj_form_bounds (hgrad _ (hscale_in hwU ht.1 (ht.2.trans hε1.le))) w).2)
          simpa [abs_of_pos hε0] using h
        have hb_z : |∫ t in (0 : ℝ)..ε, ω_form (t • z) z| ≤ (2 * ‖z‖) * ε := by
          rw [← Real.norm_eq_abs]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖z‖)
            (a := (0 : ℝ)) (b := ε) (f := fun t => ω_form (t • z) z) (fun t ht => by
              rw [Set.uIoc_of_le hε0.le] at ht
              rw [Real.norm_eq_abs]
              exact (conj_form_bounds (hgrad _ (hscale_in hz ht.1 (ht.2.trans hε1.le))) z).2)
          simpa [abs_of_pos hε0] using h
        have hb_v : |∫ s in (0 : ℝ)..1, ε * ω_form (ε • γ s) v| ≤ (2 * ‖v‖) * ε := by
          rw [← Real.norm_eq_abs]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * ‖v‖) * ε)
            (a := (0 : ℝ)) (b := 1) (f := fun s => ε * ω_form (ε • γ s) v) (fun s hs => by
              rw [Set.uIoc_of_le zero_le_one] at hs
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε0]
              have hbv := (conj_form_bounds (hgrad _ (hscale_in (hγ_U s (Ioc_subset_Icc_self hs)) hε0 hε1.le)) v).2
              nlinarith [hε0])
          simpa using h
        rw [hdiff_eq]
        have htri1 := abs_sub ((∫ t in (0 : ℝ)..ε, ω_form (t • w) w) - ∫ t in (0 : ℝ)..ε, ω_form (t • z) z)
          (∫ s in (0 : ℝ)..1, ε * ω_form (ε • γ s) v)
        have htri2 := abs_sub (∫ t in (0 : ℝ)..ε, ω_form (t • w) w) (∫ t in (0 : ℝ)..ε, ω_form (t • z) z)
        linarith [htri1, htri2, hb_w, hb_z, hb_v]
      -- Since the bound holds for all `ε ∈ (0, 1)`, the difference is `0`.
      set D := |(η w - η z) - (η_loc w - η_loc z)|
      set M := 2 * ‖w‖ + 2 * ‖z‖ + 2 * ‖v‖ + 1
      have hM_pos : 0 < M := by positivity
      by_contra hne
      have hD_pos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hne)
      set ε := min (1 / 2) (D / (2 * M))
      have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hD_pos (by positivity))
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hb := hε_bound ε hε0 hε1
      have hε_le : ε ≤ D / (2 * M) := min_le_right _ _
      have hmul : (2 * ‖w‖ + 2 * ‖z‖ + 2 * ‖v‖) * ε ≤ M * (D / (2 * M)) := by
        have h1 : 2 * ‖w‖ + 2 * ‖z‖ + 2 * ‖v‖ ≤ M := by linarith
        have h2 : (2 * ‖w‖ + 2 * ‖z‖ + 2 * ‖v‖) * ε ≤ M * ε :=
          mul_le_mul_of_nonneg_right h1 hε0.le
        have h3 : M * ε ≤ M * (D / (2 * M)) := mul_le_mul_of_nonneg_left hε_le hM_pos.le
        linarith
      have hcancel : M * (D / (2 * M)) = D / 2 := by field_simp [hM_pos.ne']
      linarith
    have hev : η =ᶠ[𝓝 z] fun w => η_loc w - η_loc z + η z := by
      filter_upwards [ball_mem_nhds z hρ_pos] with w hw
      linarith [hagree w hw]
    exact ((hη_loc z (mem_ball_self hρ_pos)).sub_const (η_loc z) |>.add_const (η z)).congr_of_eventuallyEq hev
  -- Bootstrap `η` to `ContDiffAt ℝ ∞` on `U₀`.
  have hη_sm : ∀ z ∈ U₀, ContDiffAt ℝ ∞ η z := by
    have hU₀_open : IsOpen U₀ := isOpen_ball.sdiff isClosed_singleton
    intro z hz
    refine contDiffAt_infty.mpr fun n => ?_
    induction n with
    | zero =>
        exact contDiffAt_zero.mpr ⟨U₀, hU₀_open.mem_nhds hz,
          fun w hw => (hη_fderiv w hw).continuousAt.continuousWithinAt⟩
    | succ k _ =>
        exact (contDiffAt_succ_iff_hasFDerivAt (n := k)).mpr
          ⟨ω_form, ⟨U₀, hU₀_open.mem_nhds hz, hη_fderiv⟩, (hω_sm z hz).of_le (by simp)⟩
  -- Step 3: Global conformal homeomorphism `Φ z = ⟨z.re, η z⟩` and inverse `Ψ` on `ball 0 (r₀/4)`.
  let Φ : ℂ → ℂ := graphHorizontalChart η
  have hΦ_fderiv : ∀ z ∈ U₀, HasFDerivAt Φ
      (graphHorizontalDerivative (graphConjugateA (p z) (q z)) (graphConjugateB (p z) (q z))) z :=
    fun z hz => graphHorizontalChart_hasFDerivAt (hη_fderiv z hz)
  have hΦ_sm : ∀ z ∈ U₀, ContDiffAt ℝ ∞ Φ z := fun z hz =>
    graphHorizontalChart_contDiffAt (hη_sm z hz)
  have hslice_ball : ∀ x y : ℝ, |x| < r₀ / 4 → y ∈ Icc (-r₀ / 2) (r₀ / 2) →
      (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) r₀ := by
    intro x y hx hy
    rw [mem_ball, dist_zero_right]
    have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hx2 : x ^ 2 ≤ (r₀ / 4) ^ 2 := by nlinarith [abs_le.mp hx.le]
    have hy2 : y ^ 2 ≤ (r₀ / 2) ^ 2 := by nlinarith [hy.1, hy.2]
    nlinarith [norm_nonneg (⟨x, y⟩ : ℂ), hsq, hx2, hy2, hr₀]
  have hslice_mono : ∀ x : ℝ, |x| < r₀ / 4 →
      StrictMonoOn (fun y : ℝ => η ⟨x, y⟩) (Icc (-r₀ / 2) (r₀ / 2)) ∧
      ContinuousOn (fun y : ℝ => η ⟨x, y⟩) (Icc (-r₀ / 2) (r₀ / 2)) := by
    intro x hx
    have hcont : ContinuousOn (fun y : ℝ => η ⟨x, y⟩) (Icc (-r₀ / 2) (r₀ / 2)) := by
      intro y hy
      by_cases hxy0 : (⟨x, y⟩ : ℂ) = 0
      · have hx0 : x = 0 := congrArg Complex.re hxy0
        have hy0 : y = 0 := congrArg Complex.im hxy0
        subst hx0; subst hy0
        apply ContinuousAt.continuousWithinAt
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (r₀ / 2) (ε / 2), lt_min (half_pos hr₀) (half_pos hε), fun y' hy' => ?_⟩
        rw [Real.dist_eq, sub_zero] at hy'
        rw [Real.dist_eq]
        change |η ⟨0, y'⟩ - η 0| < ε
        rw [hη0, sub_zero]
        have hball : (⟨0, y'⟩ : ℂ) ∈ ball (0 : ℂ) r₀ := by
          rw [mem_ball, dist_zero_right]
          have hnorm : ‖(⟨0, y'⟩ : ℂ)‖ = |y'| := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, sq_abs]; ring
          rw [hnorm]; exact lt_of_lt_of_le (lt_of_lt_of_le hy' (min_le_left _ _)) (by linarith)
        have hc := hη_close ⟨0, y'⟩ hball
        have hnorm : ‖(⟨0, y'⟩ : ℂ)‖ = |y'| := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, sq_abs]; ring
        rw [hnorm] at hc
        have htri := abs_add_le (η ⟨0, y'⟩ - y') y'
        simp only [sub_add_cancel] at htri
        have hy'_lt : |y'| < ε / 2 := lt_of_lt_of_le hy' (min_le_right _ _)
        linarith
      · have hmem : (⟨x, y⟩ : ℂ) ∈ U₀ := ⟨hslice_ball x y hx hy, hxy0⟩
        have hc1 : ContinuousAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) y := by
          have : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * I := by
            funext t; apply Complex.ext <;> simp
          rw [this]; fun_prop
        exact ((hη_sm _ hmem).continuousAt.comp hc1).continuousWithinAt
    have hderiv_nz : ∀ y ∈ Icc (-r₀ / 2) (r₀ / 2), (⟨x, y⟩ : ℂ) ≠ 0 →
        HasDerivAt (fun t : ℝ => η ⟨x, t⟩) (graphConjugateB (p ⟨x, y⟩) (q ⟨x, y⟩)) y := by
      intro y hy hne
      have hmem : (⟨x, y⟩ : ℂ) ∈ U₀ := ⟨hslice_ball x y hx hy, hne⟩
      have hcd : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I y := by
        have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + t • I) I y := by
          simpa only [one_smul] using ((hasDerivAt_id' y).smul_const I).const_add (x : ℂ)
        have heq : (fun t : ℝ => (x : ℂ) + t • I) = fun t : ℝ => (⟨x, t⟩ : ℂ) := by
          funext t; apply Complex.ext <;> simp [Complex.real_smul]
        rwa [heq] at h1
      have hcomp := (hη_fderiv _ hmem).comp_hasDerivAt y hcd
      have hval : ω_form ⟨x, y⟩ I = graphConjugateB (p ⟨x, y⟩) (q ⟨x, y⟩) := by
        simp [ω_form, graphConjugateForm]
      rw [hval] at hcomp
      exact hcomp
    refine ⟨?_, hcont⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hneg : StrictMonoOn (fun y : ℝ => η ⟨0, y⟩) (Icc (-r₀ / 2) 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact hcont.mono (Icc_subset_Icc_right (by linarith))
        · intro y hy
          rw [interior_Icc] at hy
          have hd := hderiv_nz y ⟨hy.1.le, hy.2.le.trans (by linarith)⟩
            (fun h0 => hy.2.ne (congrArg Complex.im h0))
          rw [hd.deriv]; exact graphConjugateB_pos _ _
      have hpos : StrictMonoOn (fun y : ℝ => η ⟨0, y⟩) (Icc 0 (r₀ / 2)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact hcont.mono (Icc_subset_Icc_left (by linarith))
        · intro y hy
          rw [interior_Icc] at hy
          have hd := hderiv_nz y ⟨(by linarith : -r₀ / 2 ≤ 0).trans hy.1.le, hy.2.le⟩
            (fun h0 => hy.1.ne' (congrArg Complex.im h0))
          rw [hd.deriv]; exact graphConjugateB_pos _ _
      intro y₁ hy₁ y₂ hy₂ hlt
      rcases le_or_gt y₂ 0 with h2 | h2
      · exact hneg ⟨hy₁.1, hlt.le.trans h2⟩ ⟨hy₂.1, h2⟩ hlt
      · rcases le_or_gt 0 y₁ with h1 | h1
        · exact hpos ⟨h1, hy₁.2⟩ ⟨h2.le, hy₂.2⟩ hlt
        · exact lt_trans (hneg ⟨hy₁.1, h1.le⟩ ⟨by linarith, le_rfl⟩ h1)
            (hpos ⟨le_rfl, by linarith⟩ ⟨h2.le, hy₂.2⟩ h2)
    · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
      intro y hy
      rw [interior_Icc] at hy
      have hd := hderiv_nz y (Ioo_subset_Icc_self hy) (fun h0 => hx0 (congrArg Complex.re h0))
      rw [hd.deriv]; exact graphConjugateB_pos _ _
  -- Existence and uniqueness of `y ∈ Icc (-r₀/2) (r₀/2)` solving `η ⟨ζ.re, y⟩ = ζ.im` for `ζ ∈ ball 0 (r₀/4)`.
  have hex_inv : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 4),
      ∃! y : ℝ, y ∈ Icc (-r₀ / 2) (r₀ / 2) ∧ η ⟨ζ.re, y⟩ = ζ.im := by
    intro ζ hζ
    have hζn : ‖ζ‖ < r₀ / 4 := by simpa [mem_ball, dist_zero_right] using hζ
    have hre : |ζ.re| < r₀ / 4 := lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hζn
    have him : |ζ.im| < r₀ / 4 := lt_of_le_of_lt (Complex.abs_im_le_norm ζ) hζn
    obtain ⟨hmono, hcont⟩ := hslice_mono ζ.re hre
    have hlo : η ⟨ζ.re, -r₀ / 2⟩ ≤ ζ.im := by
      have hb := hslice_ball ζ.re (-r₀ / 2) hre ⟨le_rfl, by linarith⟩
      have hc := hη_close ⟨ζ.re, -r₀ / 2⟩ hb
      have hnorm : ‖(⟨ζ.re, -r₀ / 2⟩ : ℂ)‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hb
      linarith [(abs_le.mp hc).2, (abs_le.mp him.le).1, hnorm]
    have hhi : ζ.im ≤ η ⟨ζ.re, r₀ / 2⟩ := by
      have hb := hslice_ball ζ.re (r₀ / 2) hre ⟨by linarith, le_rfl⟩
      have hc := hη_close ⟨ζ.re, r₀ / 2⟩ hb
      have hnorm : ‖(⟨ζ.re, r₀ / 2⟩ : ℂ)‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hb
      linarith [(abs_le.mp hc).1, (abs_le.mp him.le).2, hnorm]
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc (by linarith : -r₀ / 2 ≤ r₀ / 2) hcont ⟨hlo, hhi⟩
    refine ⟨y, ⟨hyIcc, hy_eq⟩, ?_⟩
    intro y' ⟨hy'Icc, hy'_eq⟩
    exact hmono.injOn hy'Icc hyIcc (hy'_eq.trans hy_eq.symm)
  let Ψ : ℂ → ℂ := fun ζ =>
    if h : ζ ∈ ball (0 : ℂ) (r₀ / 4) then ⟨ζ.re, (hex_inv ζ h).choose⟩ else 0
  have hΨ_spec : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 4),
      (Ψ ζ).re = ζ.re ∧ (Ψ ζ).im ∈ Icc (-r₀ / 2) (r₀ / 2) ∧ Φ (Ψ ζ) = ζ := by
    intro ζ hζ
    have hΨ_eq : Ψ ζ = ⟨ζ.re, (hex_inv ζ hζ).choose⟩ := by
      simp only [Ψ, hζ, ↓reduceDIte]
    have hspec := (hex_inv ζ hζ).choose_spec.1
    refine ⟨by rw [hΨ_eq], by rw [hΨ_eq]; exact hspec.1, ?_⟩
    apply Complex.ext
    · rw [hΨ_eq]; rfl
    · rw [hΨ_eq]; exact hspec.2
  have hΨ_unique : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 4), ∀ z : ℂ,
      z.im ∈ Icc (-r₀ / 2) (r₀ / 2) → Φ z = ζ → z = Ψ ζ := by
    intro ζ hζ z hzim hΦz
    have hre : z.re = ζ.re := by simpa [Φ, graphHorizontalChart] using congrArg Complex.re hΦz
    have him : η z = ζ.im := by simpa [Φ, graphHorizontalChart] using congrArg Complex.im hΦz
    have hη_eq : η ⟨ζ.re, z.im⟩ = ζ.im := by
      have : (⟨ζ.re, z.im⟩ : ℂ) = z := Complex.ext hre.symm rfl
      rwa [this]
    have hy_eq : z.im = (hex_inv ζ hζ).choose := (hex_inv ζ hζ).choose_spec.2 z.im ⟨hzim, hη_eq⟩
    have hΨ_eq : Ψ ζ = ⟨ζ.re, (hex_inv ζ hζ).choose⟩ := by simp only [Ψ, hζ, ↓reduceDIte]
    rw [hΨ_eq]
    exact Complex.ext hre hy_eq
  have hΨ0 : Ψ 0 = 0 := by
    symm
    exact hΨ_unique 0 (mem_ball_self (by positivity)) 0
      ⟨by change -r₀ / 2 ≤ (0 : ℂ).im; simp; linarith,
       by change (0 : ℂ).im ≤ r₀ / 2; simp; linarith⟩
      (Complex.ext rfl hη0)
  have hΨ_norm : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 4), ‖Ψ ζ‖ ≤ 2 * ‖ζ‖ := by
    intro ζ hζ
    obtain ⟨hre, himIcc, hΦ⟩ := hΨ_spec ζ hζ
    have hζn : ‖ζ‖ < r₀ / 4 := by simpa [mem_ball, dist_zero_right] using hζ
    have hball : Ψ ζ ∈ ball (0 : ℂ) r₀ := by
      have : Ψ ζ = ⟨ζ.re, (Ψ ζ).im⟩ := Complex.ext hre rfl
      rw [this]
      exact hslice_ball ζ.re (Ψ ζ).im (lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hζn) himIcc
    have hc := hη_close (Ψ ζ) hball
    have hη_val : η (Ψ ζ) = ζ.im := congrArg Complex.im hΦ
    rw [hη_val] at hc
    have hnorm_le : ‖Ψ ζ‖ ≤ |ζ.re| + |(Ψ ζ).im| := by
      rw [← hre]; exact Complex.norm_le_abs_re_add_abs_im (Ψ ζ)
    have him_le : |(Ψ ζ).im| ≤ |ζ.im| + (1 / 32) * ‖Ψ ζ‖ := by
      have htri := abs_add_le ((Ψ ζ).im - ζ.im) ζ.im
      rw [sub_add_cancel, abs_sub_comm] at htri
      linarith
    have habs_re : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
    have habs_im : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
    -- Directly: `‖Ψ ζ‖ ^ 2 = ζ.re ^ 2 + (Ψ ζ).im ^ 2`.
    have h1 : (31 / 32) * |(Ψ ζ).im| ≤ |ζ.im| + (1 / 32) * |ζ.re| := by linarith
    have h2 : |(Ψ ζ).im| ≤ (33 / 31) * ‖ζ‖ := by linarith
    have hsq : ‖Ψ ζ‖ ^ 2 = ζ.re ^ 2 + (Ψ ζ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]; ring
    have hre2 : ζ.re ^ 2 ≤ ‖ζ‖ ^ 2 := by nlinarith [sq_abs ζ.re, habs_re, abs_nonneg ζ.re]
    have him2 : (Ψ ζ).im ^ 2 ≤ ((33 / 31) * ‖ζ‖) ^ 2 := by
      nlinarith [sq_abs (Ψ ζ).im, h2, abs_nonneg (Ψ ζ).im, norm_nonneg ζ]
    nlinarith [norm_nonneg (Ψ ζ), norm_nonneg ζ, hsq, hre2, him2]
  have hΨ_cont0 : ContinuousAt Ψ 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (r₀ / 4) (ε / 2), lt_min (by positivity) (half_pos hε), fun ζ hζ => ?_⟩
    rw [dist_zero_right] at hζ
    rw [hΨ0, dist_zero_right]
    have hζb : ζ ∈ ball (0 : ℂ) (r₀ / 4) := by
      simpa [mem_ball, dist_zero_right] using lt_of_lt_of_le hζ (min_le_left _ _)
    have hζ2 : ‖ζ‖ < ε / 2 := lt_of_lt_of_le hζ (min_le_right _ _)
    linarith [hΨ_norm ζ hζb]
  -- Smoothness and derivative of `Ψ` on `V₀ := ball 0 (r₀/4) \ {0}` via IFT.
  let V₀ : Set ℂ := ball (0 : ℂ) (r₀ / 4) \ {(0 : ℂ)}
  have hΨ_in_U₀ : ∀ ζ ∈ V₀, Ψ ζ ∈ U₀ := by
    intro ζ hζ
    have hζn : ‖ζ‖ < r₀ / 4 := by simpa [mem_ball, dist_zero_right] using hζ.1
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; linarith [hΨ_norm ζ hζ.1]
    · intro h0
      have hΦ0 : Φ (Ψ ζ) = 0 := by rw [h0]; exact Complex.ext rfl hη0
      rw [(hΨ_spec ζ hζ.1).2.2] at hΦ0
      exact hζ.2 hΦ0
  have hΨ_sm : ∀ ζ ∈ V₀, ContDiffAt ℝ ∞ Ψ ζ ∧
      Function.Bijective (fderiv ℝ Ψ ζ) ∧
      (fderiv ℝ Φ (Ψ ζ)).comp (fderiv ℝ Ψ ζ) = ContinuousLinearMap.id ℝ ℂ := by
    intro ζ hζ
    set z₀ := Ψ ζ
    have hz₀U : z₀ ∈ U₀ := hΨ_in_U₀ ζ hζ
    have hA_B := hΦ_fderiv z₀ hz₀U
    let D : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective
        (graphHorizontalDerivative (graphConjugateA (p z₀) (q z₀))
          (graphConjugateB (p z₀) (q z₀))).toLinearMap
        (graphHorizontalDerivative_bijective _ _ (graphConjugateB_pos _ _))).toContinuousLinearEquiv
    have hD : HasFDerivAt Φ (D : ℂ →L[ℝ] ℂ) z₀ := hA_B
    let e := (hΦ_sm z₀ hz₀U).toOpenPartialHomeomorph Φ hD (by simp)
    have hz₀_src : z₀ ∈ e.source := (hΦ_sm z₀ hz₀U).mem_toOpenPartialHomeomorph_source hD (by simp)
    have hζ_tgt : ζ ∈ e.target := by
      have : e z₀ = ζ := (hΨ_spec ζ hζ.1).2.2
      rw [← this]; exact e.map_source hz₀_src
    have he_symm_sm : ContDiffAt ℝ ∞ e.symm ζ := by
      have : e z₀ = ζ := (hΨ_spec ζ hζ.1).2.2
      rw [← this]
      exact (hΦ_sm z₀ hz₀U).to_localInverse hD (by simp)
    have hζn : ‖ζ‖ < r₀ / 4 := by simpa [mem_ball, dist_zero_right] using hζ.1
    have hz₀_im : |(z₀).im| < r₀ / 2 := by
      have h1 : |(z₀).im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
      linarith [hΨ_norm ζ hζ.1, hζn]
    have hev_Ψ : Ψ =ᶠ[𝓝 ζ] e.symm := by
      have hsymm_cont : ContinuousAt e.symm ζ := he_symm_sm.continuousAt
      have hsymm_val : e.symm ζ = z₀ := by
        have : e z₀ = ζ := (hΨ_spec ζ hζ.1).2.2
        rw [← this]; exact e.left_inv hz₀_src
      have him_nb : ∀ᶠ w in 𝓝 ζ, |(e.symm w).im| < r₀ / 2 :=
        ((continuous_abs.comp Complex.continuous_im).continuousAt.comp hsymm_cont).eventually
          (by rw [Function.comp_apply, hsymm_val]; exact Iio_mem_nhds hz₀_im)
      filter_upwards [isOpen_ball.mem_nhds hζ.1, e.open_target.mem_nhds hζ_tgt, him_nb] with w hwb hwt hwim
      symm
      exact hΨ_unique w hwb (e.symm w)
        ⟨by linarith [(abs_le.mp hwim.le).1], by linarith [(abs_le.mp hwim.le).2]⟩
        (e.right_inv hwt)
    have hsm_Ψ : ContDiffAt ℝ ∞ Ψ ζ := he_symm_sm.congr_of_eventuallyEq hev_Ψ
    have hΦΨ_id : Φ ∘ Ψ =ᶠ[𝓝 ζ] id := by
      filter_upwards [isOpen_ball.mem_nhds hζ.1] with w hwb
      exact (hΨ_spec w hwb).2.2
    have hcomp : (fderiv ℝ Φ z₀).comp (fderiv ℝ Ψ ζ) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := ((hΦ_sm z₀ hz₀U).differentiableAt (by simp)).hasFDerivAt.comp ζ
        (hsm_Ψ.differentiableAt (by simp)).hasFDerivAt
      exact (h1.congr_of_eventuallyEq hΦΨ_id.symm).unique (hasFDerivAt_id ζ)
    have hinj : Injective (fderiv ℝ Ψ ζ) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) hcomp
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    exact ⟨hsm_Ψ, ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ Ψ ζ).toLinearMap) hinj⟩, hcomp⟩
  -- Step 4: `Y_conf := euclideanGraph u ∘ Ψ` is conformal and minimal on `V₀`, with bounded holomorphic `∂_ζ Y_conf`.
  let Y_conf : ℂ → Fin 3 → ℝ := euclideanGraph u ∘ Ψ
  have hY_conf_holo : ∀ j : Fin 3, DifferentiableOn ℂ (fun ζ => immersionComplexCoefficient Y_conf ζ j) V₀ := by
    have hY_conf_data : ∀ ζ ∈ V₀,
        ContDiffAt ℝ 2 Y_conf ζ ∧ ConformalCoordinateDerivatives Y_conf ζ ∧
        Injective (fderiv ℝ Y_conf ζ) ∧ coordinateMeanCurvature Y_conf ζ = 0 := by
      intro ζ hζ
      set z₀ := Ψ ζ
      have hz₀U : z₀ ∈ U₀ := hΨ_in_U₀ ζ hζ
      obtain ⟨hΨs, hΨbij, hcomp⟩ := hΨ_sm ζ hζ
      have hY_conf_sm : ContDiffAt ℝ ∞ Y_conf ζ :=
        (euclideanGraph_contDiffAt (hsm z₀ hz₀U)).comp ζ hΨs
      have hY_conf_inj : Injective (fderiv ℝ Y_conf ζ) := by
        have hfd := ((euclideanGraph_contDiffAt (hsm z₀ hz₀U)).differentiableAt (by simp)).hasFDerivAt.comp ζ
          (hΨs.differentiableAt (by simp)).hasFDerivAt |>.fderiv
        rw [hfd]
        exact (euclideanGraph_immersion ((hsm z₀ hz₀U).differentiableAt (by simp))).comp hΨbij.1
      have hY_conf_min : coordinateMeanCurvature Y_conf ζ = 0 :=
        minimal_surface_reparametrization
          ((euclideanGraph_contDiffAt (hsm z₀ hz₀U)).of_le (by norm_num))
          (hΨs.of_le (by norm_num))
          ((euclideanGraph_zero_mean_curvature_iff ((hsm z₀ hz₀U).of_le (by norm_num))).mpr
            (hmin z₀ hz₀U))
      -- Conformal metric identity for `Y_conf` via `graph_horizontal_metric_identity`.
      have hY_conf_conf : ConformalCoordinateDerivatives Y_conf ζ := by
        rw [conformalCoordinateDerivatives_iff_dot (hY_conf_sm.differentiableAt (by simp))]
        set c₀ := (graphAreaWeight (p z₀) (q z₀)) ^ 2 / (1 + (q z₀) ^ 2)
        have hnorm_sq : ∀ v : ℂ, fderiv ℝ Y_conf ζ v ⬝ᵥ fderiv ℝ Y_conf ζ v = c₀ * normSq v := by
          intro v
          set w := fderiv ℝ Ψ ζ v
          have hfd_Y : fderiv ℝ Y_conf ζ v = fderiv ℝ (euclideanGraph u) z₀ w := by
            have hfd := ((euclideanGraph_contDiffAt (hsm z₀ hz₀U)).differentiableAt (by simp)).hasFDerivAt.comp ζ
              (hΨs.differentiableAt (by simp)).hasFDerivAt |>.fderiv
            rw [hfd]; rfl
          have hgr_fd : fderiv ℝ (euclideanGraph u) z₀ w = ![w.re, w.im, fderiv ℝ u z₀ w] := by
            have h0 : HasFDerivAt (fun x : ℂ => x.re) reCLM z₀ := reCLM.hasFDerivAt
            have h1 : HasFDerivAt (fun x : ℂ => x.im) imCLM z₀ := imCLM.hasFDerivAt
            have h2 : HasFDerivAt u (fderiv ℝ u z₀) z₀ := ((hsm z₀ hz₀U).differentiableAt (by simp)).hasFDerivAt
            have hpi : HasFDerivAt (euclideanGraph u)
                (ContinuousLinearMap.pi ![reCLM, imCLM, fderiv ℝ u z₀]) z₀ := by
              apply hasFDerivAt_pi.mpr
              intro i; fin_cases i
              · exact h0
              · exact h1
              · exact h2
            rw [hpi.fderiv]; ext i; fin_cases i <;> rfl
          have hΦw : fderiv ℝ Φ z₀ w = v := by
            have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp
            simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
          have hv_eq : v = ⟨w.re, graphConjugateA (p z₀) (q z₀) * w.re +
              graphConjugateB (p z₀) (q z₀) * w.im⟩ := by
            rw [← hΦw, (hΦ_fderiv z₀ hz₀U).fderiv, graphHorizontalDerivative_apply]
          rw [hfd_Y, hgr_fd, dotProduct, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [real_linear_complex_expansion (fderiv ℝ u z₀) w]
          have hmet := graph_horizontal_metric_identity (p z₀) (q z₀) w.re w.im
          have hnsq : normSq v = w.re ^ 2 +
              (graphConjugateA (p z₀) (q z₀) * w.re + graphConjugateB (p z₀) (q z₀) * w.im) ^ 2 := by
            rw [hv_eq, normSq_apply]; ring
          rw [hnsq]
          dsimp only [c₀]
          have hlhs : w.re * w.re + w.im * w.im +
              (w.re • (fderiv ℝ u z₀) 1 + w.im • (fderiv ℝ u z₀) I) *
                (w.re • (fderiv ℝ u z₀) 1 + w.im • (fderiv ℝ u z₀) I) =
              w.re ^ 2 + w.im ^ 2 + (p z₀ * w.re + q z₀ * w.im) ^ 2 := by
            simp only [smul_eq_mul, p, q, graphSlope]; ring
          rw [hlhs]; exact hmet
        have h1 := hnorm_sq 1
        have hI := hnorm_sq I
        have h1I := hnorm_sq (1 + I)
        simp only [normSq_one, normSq_I, mul_one] at h1 hI
        have hnsq_1I : normSq (1 + I) = 2 := by
          rw [normSq_apply]; simp; norm_num
        rw [hnsq_1I] at h1I
        have hadd : fderiv ℝ Y_conf ζ (1 + I) = fderiv ℝ Y_conf ζ 1 + fderiv ℝ Y_conf ζ I := map_add _ _ _
        rw [hadd, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (fderiv ℝ Y_conf ζ I)] at h1I
        exact ⟨h1.trans hI.symm, by linarith⟩
      exact ⟨hY_conf_sm.of_le (by norm_num), hY_conf_conf, hY_conf_inj, hY_conf_min⟩
    have hV₀_open : IsOpen V₀ := isOpen_ball.sdiff isClosed_singleton
    intro j ζ hζ
    have hnb : ∀ᶠ w in 𝓝 ζ, w ∈ V₀ := hV₀_open.mem_nhds hζ
    have hcx := minimal_chart_actual_complex_data (hY_conf_data ζ hζ).1
      (hnb.mono fun w hw => (hY_conf_data w hw).2.1)
      (hnb.mono fun w hw => (hY_conf_data w hw).2.2.1)
      (hnb.mono fun w hw => (hY_conf_data w hw).2.2.2)
    exact (hcx.1 j).differentiableAt.differentiableWithinAt
  -- Norm bound `‖immersionComplexCoefficient Y_conf ζ j‖ ≤ 16` on `V₀`.
  have hY_conf_bdd : ∀ j : Fin 3,
      BddAbove (norm ∘ (fun ζ => immersionComplexCoefficient Y_conf ζ j) '' V₀) := by
    intro j
    refine ⟨16, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    set z₀ := Ψ ζ
    have hz₀U : z₀ ∈ U₀ := hΨ_in_U₀ ζ hζ
    obtain ⟨hΨs, _, hcomp⟩ := hΨ_sm ζ hζ
    have hp : |p z₀| ≤ 1 / 16 := by
      calc |p z₀| = ‖fderiv ℝ u z₀ 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u z₀‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 / 16 := by rw [norm_one, mul_one]; exact hgrad z₀ hz₀U
    have hq : |q z₀| ≤ 1 / 16 := by
      calc |q z₀| = ‖fderiv ℝ u z₀ I‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u z₀‖ * ‖(I : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 / 16 := by rw [norm_I, mul_one]; exact hgrad z₀ hz₀U
    obtain ⟨_, _, hA, hB⟩ := conj_coeff_bounds hp hq
    have hB_lo : 63 / 64 ≤ graphConjugateB (p z₀) (q z₀) := by linarith [(abs_le.mp hB).1]
    have hΨ_norm_v : ∀ v : ℂ, ‖fderiv ℝ Ψ ζ v‖ ≤ 4 * ‖v‖ := fun v => by
      set w := fderiv ℝ Ψ ζ v
      have hΦw : fderiv ℝ Φ z₀ w = v := by
        have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
      rw [(hΦ_fderiv z₀ hz₀U).fderiv, graphHorizontalDerivative_apply] at hΦw
      have hw_re : w.re = v.re := by simpa using congrArg Complex.re hΦw
      have hw_im_eq : graphConjugateA (p z₀) (q z₀) * w.re +
          graphConjugateB (p z₀) (q z₀) * w.im = v.im := by simpa using congrArg Complex.im hΦw
      have hre_le : |w.re| ≤ ‖v‖ := by rw [hw_re]; exact Complex.abs_re_le_norm v
      have him_le : |w.im| ≤ 2 * ‖v‖ := by
        have h1 : |graphConjugateB (p z₀) (q z₀) * w.im| =
            |v.im - graphConjugateA (p z₀) (q z₀) * w.re| := by
          congr 1; linarith
        rw [abs_mul, abs_of_pos (graphConjugateB_pos _ _)] at h1
        have h2 : |v.im - graphConjugateA (p z₀) (q z₀) * w.re| ≤ |v.im| + |graphConjugateA (p z₀) (q z₀)| * |w.re| := by
          calc |v.im - graphConjugateA (p z₀) (q z₀) * w.re|
              ≤ |v.im| + |graphConjugateA (p z₀) (q z₀) * w.re| := abs_sub _ _
            _ = |v.im| + |graphConjugateA (p z₀) (q z₀)| * |w.re| := by rw [abs_mul]
        have h3 : |graphConjugateA (p z₀) (q z₀)| * |w.re| ≤ (1 / 256) * ‖v‖ := by gcongr
        have h4 : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
        nlinarith [h1, h2, h3, h4, hB_lo, abs_nonneg w.im, norm_nonneg v]
      have htri := Complex.norm_le_abs_re_add_abs_im w
      linarith [htri, hre_le, him_le, norm_nonneg v]
    have hcoord_le : ∀ v : ℂ, |fderiv ℝ (fun x => Y_conf x j) ζ v| ≤ 4 * ‖v‖ := fun v => by
      have hY_conf_sm : ContDiffAt ℝ ∞ Y_conf ζ :=
        (euclideanGraph_contDiffAt (hsm z₀ hz₀U)).comp ζ hΨs
      rw [fderiv_real_coordinate (hY_conf_sm.differentiableAt (by simp)) j v]
      have hfd := ((euclideanGraph_contDiffAt (hsm z₀ hz₀U)).differentiableAt (by simp)).hasFDerivAt.comp ζ
        (hΨs.differentiableAt (by simp)).hasFDerivAt |>.fderiv
      rw [hfd, ContinuousLinearMap.comp_apply]
      set w := fderiv ℝ Ψ ζ v
      have hgr_fd : fderiv ℝ (euclideanGraph u) z₀ w = ![w.re, w.im, fderiv ℝ u z₀ w] := by
        have hpi : HasFDerivAt (euclideanGraph u)
            (ContinuousLinearMap.pi ![reCLM, imCLM, fderiv ℝ u z₀]) z₀ := by
          apply hasFDerivAt_pi.mpr
          intro i; fin_cases i
          · exact reCLM.hasFDerivAt
          · exact imCLM.hasFDerivAt
          · exact ((hsm z₀ hz₀U).differentiableAt (by simp)).hasFDerivAt
        rw [hpi.fderiv]; ext i; fin_cases i <;> rfl
      rw [hgr_fd]
      have hw_n : ‖w‖ ≤ 4 * ‖v‖ := hΨ_norm_v v
      fin_cases j
      · exact (Complex.abs_re_le_norm w).trans hw_n
      · exact (Complex.abs_im_le_norm w).trans hw_n
      · calc |fderiv ℝ u z₀ w| = ‖fderiv ℝ u z₀ w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ u z₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 16) * (4 * ‖v‖) := by gcongr; exact hgrad z₀ hz₀U
          _ ≤ 4 * ‖v‖ := by nlinarith [norm_nonneg v]
    change ‖(fderiv ℝ (fun x => Y_conf x j) ζ 1 : ℂ) - I * (fderiv ℝ (fun x => Y_conf x j) ζ I : ℂ)‖ ≤ 16
    calc ‖(fderiv ℝ (fun x => Y_conf x j) ζ 1 : ℂ) - I * (fderiv ℝ (fun x => Y_conf x j) ζ I : ℂ)‖
        ≤ ‖(fderiv ℝ (fun x => Y_conf x j) ζ 1 : ℂ)‖ + ‖I * (fderiv ℝ (fun x => Y_conf x j) ζ I : ℂ)‖ :=
          norm_sub_le _ _
      _ = |fderiv ℝ (fun x => Y_conf x j) ζ 1| + |fderiv ℝ (fun x => Y_conf x j) ζ I| := by
          rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 4 * ‖(1 : ℂ)‖ + 4 * ‖(I : ℂ)‖ := add_le_add (hcoord_le 1) (hcoord_le I)
      _ ≤ 16 := by rw [norm_one, norm_I]; norm_num
  -- Step 5: Removable singularity at `0` ⟹ `Y_conf` equals `Re H` on `ball 0 (r₀/4)`, hence `ContDiffAt ℝ ∞` at `0`.
  have hY_conf_sm0 : ContDiffAt ℝ ∞ Y_conf 0 := by
    apply contDiffAt_pi.mpr
    intro j
    let f : ℂ → ℂ := fun ζ => immersionComplexCoefficient Y_conf ζ j
    let g : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] 0) f)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (r₀ / 4)) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 (by positivity))
        (hY_conf_holo j) (hY_conf_bdd j)
    obtain ⟨H, hH0, hH_deriv⟩ := hg_diff.isExactOn_ball.with_val_at 0 0
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (r₀ / 4)) :=
      fun ζ hζ => (hH_deriv ζ hζ).differentiableAt.differentiableWithinAt
    have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) (r₀ / 4)) := hH_diff.analyticOnNhd isOpen_ball
    have hReH_sm : ContDiffAt ℝ ∞ (fun ζ => (H ζ).re) 0 :=
      reCLM.contDiff.contDiffAt.comp 0
        ((hH_an 0 (mem_ball_self (by positivity))).restrictScalars (𝕜 := ℝ)).contDiffAt
    -- On `V₀`, `fun ζ => Y_conf ζ j` and `fun ζ => (H ζ).re` have identical real derivative!
    have hdiff_zero : EqOn (fderiv ℝ (fun ζ => Y_conf ζ j - (H ζ).re)) 0 V₀ := by
      intro ζ hζ
      have hY_conf_j_diff : DifferentiableAt ℝ (fun x => Y_conf x j) ζ := by
        have hY_conf_sm : ContDiffAt ℝ ∞ Y_conf ζ :=
          (euclideanGraph_contDiffAt (hsm (Ψ ζ) (hΨ_in_U₀ ζ hζ))).comp ζ (hΨ_sm ζ hζ).1
        exact ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.comp ζ
          (hY_conf_sm.differentiableAt (by simp)))
      have h1 : HasFDerivAt (fun x => Y_conf x j) (realCoefficientDerivative (f ζ)) ζ :=
        scalarComplexCoefficient_hasFDerivAt hY_conf_j_diff
      have hg_eq : g ζ = f ζ := Function.update_of_ne hζ.2 _ _
      have h2 : HasFDerivAt (fun x => (H x).re) (realCoefficientDerivative (f ζ)) ζ := by
        have hd := reCLM.hasFDerivAt.comp ζ ((hH_deriv ζ hζ.1).hasFDerivAt.restrictScalars ℝ)
        rw [hg_eq] at hd
        change HasFDerivAt (fun x => (H x).re) _ ζ at hd
        convert hd using 1
        ext v
        simp [realCoefficientDerivative]
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      exact hsub.fderiv
    have hV₀_open : IsOpen V₀ := isOpen_ball.sdiff isClosed_singleton
    have hV₀_conn : IsPreconnected V₀ := isPreconnected_ball_diff_zero (by positivity)
    -- Any two points of `V₀` have the same value of `Y_conf · j - (H ·).re`.
    have hconst : ∀ ζ₁ ∈ V₀, ∀ ζ₂ ∈ V₀,
        Y_conf ζ₁ j - (H ζ₁).re = Y_conf ζ₂ j - (H ζ₂).re := fun ζ₁ h₁ ζ₂ h₂ =>
      hV₀_open.is_const_of_fderiv_eq_zero hV₀_conn
        (fun ζ hζ => by
          have hY_conf_sm : ContDiffAt ℝ ∞ Y_conf ζ :=
            (euclideanGraph_contDiffAt (hsm (Ψ ζ) (hΨ_in_U₀ ζ hζ))).comp ζ (hΨ_sm ζ hζ).1
          exact (((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.comp ζ
            (hY_conf_sm.differentiableAt (by simp))).sub
            (reCLM.differentiableAt.comp ζ
              ((hH_deriv ζ hζ.1).differentiableAt.restrictScalars ℝ))).differentiableWithinAt)
        hdiff_zero h₁ h₂
    -- Continuity at `0`: `Y_conf ζ j - (H ζ).re → 0` as `ζ → 0`.
    have hY_conf_cont0 : ContinuousAt (fun ζ => Y_conf ζ j) 0 := by
      have hgr0 : ContinuousAt (euclideanGraph u) 0 := by
        apply continuousAt_pi.mpr
        intro i; fin_cases i
        · exact Complex.continuous_re.continuousAt
        · exact Complex.continuous_im.continuousAt
        · exact hcont0
      have hY0 : ContinuousAt Y_conf 0 := by
        have h1 : ContinuousAt (euclideanGraph u) (Ψ 0) := by rwa [hΨ0]
        exact h1.comp hΨ_cont0
      exact (continuous_apply j).continuousAt.comp hY0
    have hY_conf0_j : Y_conf 0 j = 0 := by
      change euclideanGraph u (Ψ 0) j = 0
      rw [hΨ0]; fin_cases j <;> simp [euclideanGraph, hu0]
    have hdiff_cont0 : ContinuousAt (fun ζ => Y_conf ζ j - (H ζ).re) 0 :=
      hY_conf_cont0.sub hReH_sm.continuousAt
    have hdiff_val0 : Y_conf 0 j - (H 0).re = 0 := by simp [hY_conf0_j, hH0]
    have hagree : ∀ ζ ∈ ball (0 : ℂ) (r₀ / 4), Y_conf ζ j = (H ζ).re := by
      intro ζ hζ
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp [hY_conf0_j, hH0]
      · have hζV : ζ ∈ V₀ := ⟨hζ, hζ0⟩
        suffices h0 : Y_conf ζ j - (H ζ).re = 0 by linarith
        -- Approach `0` along `t_n := (r₀ / 8) / (n + 1)` inside `V₀`.
        have hseq : Tendsto (fun n : ℕ => (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have hreal : Tendsto (fun n : ℕ => (r₀ / 8) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            have h1 := (tendsto_const_div_atTop_nhds_zero_nat (r₀ / 8)).comp (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
          have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
          simpa [Function.comp_def] using h2
        have hlim : Tendsto (fun n : ℕ => Y_conf (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ) j -
            (H (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ)).re) atTop (𝓝 0) := by
          have h1 := hdiff_cont0.tendsto.comp hseq
          simpa [Function.comp_def, hdiff_val0] using h1
        have hconst_n : ∀ n : ℕ, Y_conf (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ) j -
            (H (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ)).re = Y_conf ζ j - (H ζ).re := fun n => by
          apply hconst _ _ ζ hζV
          have hpos : 0 < (r₀ / 8) / (n + 1 : ℝ) := by positivity
          have hlt : (r₀ / 8) / (n + 1 : ℝ) < r₀ / 4 := by
            have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
            have h2 : (r₀ / 8) / (n + 1 : ℝ) ≤ r₀ / 8 := div_le_self (by positivity) h1
            linarith
          refine ⟨?_, ?_⟩
          · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
            exact hlt
          · exact Complex.ofReal_ne_zero.mpr hpos.ne'
        have hconst_lim : Tendsto (fun n : ℕ => Y_conf (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ) j -
            (H (((r₀ / 8) / (n + 1 : ℝ) : ℝ) : ℂ)).re) atTop (𝓝 (Y_conf ζ j - (H ζ).re)) :=
          tendsto_const_nhds.congr fun n => (hconst_n n).symm
        exact tendsto_nhds_unique hconst_lim hlim
    refine hReH_sm.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds 0 (by positivity : 0 < r₀ / 4)] with ζ hζ
    exact hagree ζ hζ
  -- Step 6: `Ψ` is `C^∞` at `0` with bijective derivative, so `u = Y_conf ∘ Φ_inv` is `C^∞` at `0`.
  let proj : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))
  have hΨ_eq_proj : Ψ = proj ∘ Y_conf := by
    funext ζ; apply Complex.ext <;> rfl
  have hΨ_sm0 : ContDiffAt ℝ ∞ Ψ 0 := by
    rw [hΨ_eq_proj]; exact proj.contDiff.contDiffAt.comp 0 hY_conf_sm0
  have hΨ_re0 : ∀ v : ℂ, (fderiv ℝ Ψ 0 v).re = v.re := by
    have hre_eq : (fun ζ => (Ψ ζ).re) =ᶠ[𝓝 0] (fun ζ => ζ.re) := by
      filter_upwards [ball_mem_nhds 0 (by positivity : 0 < r₀ / 4)] with ζ hζ
      exact (hΨ_spec ζ hζ).1
    have hd1 : HasFDerivAt (fun ζ => (Ψ ζ).re) (reCLM.comp (fderiv ℝ Ψ 0)) 0 :=
      reCLM.hasFDerivAt.comp 0 (hΨ_sm0.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun ζ => ζ.re) reCLM 0 := reCLM.hasFDerivAt
    have heq := (hd1.congr_of_eventuallyEq hre_eq.symm).unique hd2
    intro v; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) heq
  have hΨ_imI : 32 / 33 ≤ (fderiv ℝ Ψ 0 I).im := by
    -- Evaluate along `t ↦ t • I = ⟨0, t⟩` for `t ∈ (0, r₀/4)`.
    have hd_line : HasDerivAt (fun t : ℝ => (Ψ (t • I)).im) (fderiv ℝ Ψ 0 I).im 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • I) I 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const I
      have h0_eq : (0 : ℝ) • I = 0 := zero_smul ℝ I
      have hfd0 : HasFDerivAt (fun ζ => (Ψ ζ).im) (imCLM.comp (fderiv ℝ Ψ 0)) ((0 : ℝ) • I) := by
        rw [h0_eq]; exact imCLM.hasFDerivAt.comp 0 (hΨ_sm0.differentiableAt (by simp)).hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 h1
    have hslope := hd_line.tendsto_slope_zero_right
    have hge_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (32 / 33 : ℝ) ≤ t⁻¹ • ((Ψ (t • I)).im - (Ψ ((0 : ℝ) • I)).im) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r₀ / 4)] with t ht
      have ht_ball : t • I ∈ ball (0 : ℂ) (r₀ / 4) := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_I, mul_one]
        exact ht.2
      obtain ⟨hre, himIcc, hΦ⟩ := hΨ_spec (t • I) ht_ball
      have hre0 : (Ψ (t • I)).re = 0 := by simpa [Complex.real_smul] using hre
      have hη_t : η ⟨0, (Ψ (t • I)).im⟩ = t := by
        have hz : Ψ (t • I) = ⟨0, (Ψ (t • I)).im⟩ := Complex.ext hre0 rfl
        have h1 : η (Ψ (t • I)) = (t • I).im := by
          simpa [Φ, graphHorizontalChart] using congrArg Complex.im hΦ
        rw [hz] at h1
        simpa [Complex.real_smul] using h1
      have hmono0 := (hslice_mono 0 (by simp; positivity)).1
      have hy_pos : 0 < (Ψ (t • I)).im := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hη_t
          have : (⟨0, 0⟩ : ℂ) = 0 := rfl
          rw [this, hη0] at hη_t; linarith [ht.1]
        · have hlt_η := hmono0 himIcc ⟨by linarith, by linarith⟩ hlt
          change η ⟨0, (Ψ (t • I)).im⟩ < η 0 at hlt_η
          rw [hη_t, hη0] at hlt_η; linarith [ht.1]
      have hball : (⟨0, (Ψ (t • I)).im⟩ : ℂ) ∈ ball (0 : ℂ) r₀ :=
        hslice_ball 0 (Ψ (t • I)).im (by simp; positivity) himIcc
      have hc := hη_close ⟨0, (Ψ (t • I)).im⟩ hball
      have hnorm : ‖(⟨0, (Ψ (t • I)).im⟩ : ℂ)‖ = (Ψ (t • I)).im := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hy_pos.le, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]; ring
      rw [hη_t, hnorm] at hc
      have hbound : t ≤ (33 / 32) * (Ψ (t • I)).im := by linarith [(abs_le.mp hc).2]
      rw [zero_smul, hΨ0, Complex.zero_im, sub_zero, smul_eq_mul, inv_mul_eq_div,
        le_div_iff₀ ht.1]
      linarith
    exact ge_of_tendsto hslope (hge_ev.mono fun t ht => by simpa only [zero_add] using ht)
  have hΨ_inj0 : Injective (fderiv ℝ Ψ 0) := by
    intro v₁ v₂ hv
    have hsub : fderiv ℝ Ψ 0 (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hre : (v₁ - v₂).re = 0 := by rw [← hΨ_re0, hsub, Complex.zero_re]
    have hv_eq : v₁ - v₂ = (v₁ - v₂).im • I := Complex.ext (by simp [hre]) (by simp)
    have him0 : (v₁ - v₂).im * (fderiv ℝ Ψ 0 I).im = 0 := by
      have h0 : fderiv ℝ Ψ 0 ((v₁ - v₂).im • I) = 0 := by rw [← hv_eq]; exact hsub
      rw [map_smul] at h0
      have h1 := congrArg Complex.im h0
      simpa [Complex.smul_im] using h1
    have him : (v₁ - v₂).im = 0 := (mul_eq_zero.mp him0).resolve_right (by linarith)
    exact sub_eq_zero.mp (Complex.ext hre him)
  let D₀ : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ 0).toLinearMap
      ⟨hΨ_inj0, LinearMap.surjective_of_injective (f := (fderiv ℝ Ψ 0).toLinearMap) hΨ_inj0⟩).toContinuousLinearEquiv
  have hD₀ : HasFDerivAt Ψ (D₀ : ℂ →L[ℝ] ℂ) 0 := (hΨ_sm0.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hΨ_sm0.toOpenPartialHomeomorph Ψ hD₀ (by simp)
  have h0_src : (0 : ℂ) ∈ e₀.source := hΨ_sm0.mem_toOpenPartialHomeomorph_source hD₀ (by simp)
  have h0_tgt : (0 : ℂ) ∈ e₀.target := by
    have : e₀ 0 = 0 := hΨ0
    rw [← this]; exact e₀.map_source h0_src
  have he₀_symm_0 : e₀.symm 0 = 0 := by
    have h0 : e₀ 0 = 0 := hΨ0
    conv_lhs => rw [← h0]
    exact e₀.left_inv h0_src
  have he₀_symm_sm : ContDiffAt ℝ ∞ e₀.symm 0 := by
    have h := hΨ_sm0.to_localInverse hD₀ (by simp)
    change ContDiffAt ℝ ∞ e₀.symm (Ψ 0) at h
    rwa [hΨ0] at h
  have hu_eq_ev : u =ᶠ[𝓝 0] fun z => Y_conf (e₀.symm z) 2 := by
    filter_upwards [e₀.open_target.mem_nhds h0_tgt] with z hz
    change u z = u (Ψ (e₀.symm z))
    have hinv : Ψ (e₀.symm z) = z := e₀.right_inv hz
    rw [hinv]
  have hu_sm0 : ContDiffAt ℝ ∞ u 0 := by
    have hY_at : ContDiffAt ℝ ∞ Y_conf (e₀.symm 0) := by rwa [he₀_symm_0]
    have hcomp : ContDiffAt ℝ ∞ (fun z => Y_conf (e₀.symm z) 2) 0 :=
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp _
        (hY_at.comp 0 he₀_symm_sm)
    exact hcomp.congr_of_eventuallyEq hu_eq_ev
  -- Step 7: `MinimalGraphEquation u 0` follows by continuity from `U₀`.
  have hmin0 : MinimalGraphEquation u 0 := by
    let F : ℂ → ℝ := fun z =>
      (1 + (p z) ^ 2) * fderiv ℝ q z I - 2 * p z * q z * fderiv ℝ q z 1 +
      (1 + (q z) ^ 2) * fderiv ℝ p z 1
    have hp_sm0 : ContDiffAt ℝ 1 p 0 := graphSlope_smooth (hu_sm0.of_le (by norm_num)) 1
    have hq_sm0 : ContDiffAt ℝ 1 q 0 := graphSlope_smooth (hu_sm0.of_le (by norm_num)) I
    have hu3 : ContDiffAt ℝ 3 u 0 := hu_sm0.of_le (by norm_num)
    have hDp_cont : ContinuousAt (fun z => fderiv ℝ p z 1) 0 :=
      ((((hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).fderiv_right
        (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
    have hDq1_cont : ContinuousAt (fun z => fderiv ℝ q z 1) 0 :=
      ((((hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).fderiv_right
        (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
    have hDqI_cont : ContinuousAt (fun z => fderiv ℝ q z I) 0 :=
      ((((hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).fderiv_right
        (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
    have hF_cont : ContinuousAt F 0 := by
      have hp0 := hp_sm0.continuousAt
      have hq0 := hq_sm0.continuousAt
      exact (((continuousAt_const.add (hp0.pow 2)).mul hDqI_cont).sub
        (((continuousAt_const.mul hp0).mul hq0).mul hDq1_cont)).add
        ((continuousAt_const.add (hq0.pow 2)).mul hDp_cont)
    have hseq : Tendsto (fun n : ℕ => (((r₀ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ => (r₀ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 := (tendsto_const_div_atTop_nhds_zero_nat (r₀ / 2)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa [Function.comp_def] using h2
    have hF_zero_n : ∀ n : ℕ, F (((r₀ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := fun n => by
      have hpos : 0 < (r₀ / 2) / ((n : ℝ) + 1) := by positivity
      have hlt : (r₀ / 2) / ((n : ℝ) + 1) < r₀ := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h2 : (r₀ / 2) / ((n : ℝ) + 1) ≤ r₀ / 2 := div_le_self (by positivity) h1
        linarith
      have hmem : ((((r₀ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)) ∈ U₀ :=
        ⟨by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; exact hlt,
         Complex.ofReal_ne_zero.mpr hpos.ne'⟩
      have hm := hmin _ hmem
      unfold MinimalGraphEquation at hm
      dsimp only [F, p, q]
      linarith
    have hF_lim : Tendsto (fun n : ℕ => F (((r₀ / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (F 0)) := by
      simpa [Function.comp_def] using hF_cont.tendsto.comp hseq
    have hF0 : F 0 = 0 :=
      tendsto_nhds_unique hF_lim (tendsto_const_nhds.congr fun n => (hF_zero_n n).symm)
    unfold MinimalGraphEquation
    dsimp only [F, p, q] at hF0
    linarith
  exact ⟨hu_sm0, hmin0⟩

end TwoAxisHelicoid.Paper
