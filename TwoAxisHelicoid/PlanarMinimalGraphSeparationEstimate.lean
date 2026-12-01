import TwoAxisHelicoid.MinimalGraphDivergenceDifference

/-!
# CM II Lemma 2.11 in planar coordinates

Two disjoint minimal graphs `u₁ < u₂` over a disk `D_R(c)` with small slopes
(`|∇uᵢ|² ≤ 1/4`) whose separation at the center is at most `ρ` stay `C ρ`-close
on `D_{R/2}(c)` (Harnack for the separation, which solves a divergence-form
equation without lower-order terms, `minimal_graph_separation_harnack`).

If moreover the second directional derivatives of the graphs are bounded by
`H` (as they are, at the curvature scale, for graphs with bounded second
fundamental form), the derivative of the separation is bounded on
`D_{R/4}(c)` by interpolation:
`|∂_d (u₂ - u₁)| ≤ 2 C ρ / t + 2 H t` for every `0 < t ≤ R/4`; with
`t = √(ρ / H)` this is `O(√(ρ H))`, the `√ρ₁` form of CM II Lemma 2.11 that the
½-stability step (CM II Lemma 2.6) needs.

`planar_directional_derivative_interpolation` is the elementary interpolation
inequality `|f'(0)| ≤ 2M/t + H t` along a segment.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology

theorem planarLine_hasDerivAt {f : ℂ → ℝ} {z d : ℂ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (z + s • d)) :
    HasDerivAt (fun s : ℝ => f (z + s • d)) (fderiv ℝ f (z + s • d) d) s := by
  have hl : HasDerivAt (fun s : ℝ => z + s • d) d s := by
    have h := ((hasDerivAt_id s).smul_const d).const_add z
    simpa using h
  exact hf.hasFDerivAt.comp_hasDerivAt s hl

/-- **Interpolation along a segment.** If `|f| ≤ M` on the segment
`z + [0, t] d` and the second derivative along `d` is bounded by `H` there, then
`|∂_d f (z)| ≤ 2M/t + H t`. -/
theorem planar_directional_derivative_interpolation {f : ℂ → ℝ} {U : Set ℂ}
    (smooth : ∀ y ∈ U, ContDiffAt ℝ 2 f y) {z d : ℂ} {t M H : ℝ} (ht : 0 < t)
    (segment : ∀ s ∈ Icc (0 : ℝ) t, z + s • d ∈ U)
    (bound : ∀ s ∈ Icc (0 : ℝ) t, |f (z + s • d)| ≤ M)
    (second : ∀ s ∈ Icc (0 : ℝ) t,
      |fderiv ℝ (fun y => fderiv ℝ f y d) (z + s • d) d| ≤ H) :
    |fderiv ℝ f z d| ≤ 2 * M / t + H * t := by
  have left : (0 : ℝ) ∈ Icc (0 : ℝ) t := left_mem_Icc.mpr ht.le
  have right : t ∈ Icc (0 : ℝ) t := right_mem_Icc.mpr ht.le
  have hH : 0 ≤ H := (abs_nonneg _).trans (second 0 left)
  have hk : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (fun s : ℝ => fderiv ℝ f (z + s • d) d)
      (fderiv ℝ (fun y => fderiv ℝ f y d) (z + s • d) d) s := by
    intro s hs
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y d) (z + s • d) :=
      (((smooth _ (segment s hs)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    exact planarLine_hasDerivAt hd
  have hg : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => f (z + s • d)) (fderiv ℝ f (z + s • d) d) s :=
    fun s hs => planarLine_hasDerivAt ((smooth _ (segment s hs)).differentiableAt two_ne_zero)
  have step₁ := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => fderiv ℝ f (z + s • d) d)
    (fun s hs => (hk s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact second s (Ico_subset_Icc_self hs))
  simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] at step₁
  have step₂ := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => f (z + s • d) - s * fderiv ℝ f z d)
    (f' := fun s => fderiv ℝ f (z + s • d) d - fderiv ℝ f z d) (C := H * t)
    (fun s hs => by
      have h := (hg s hs).sub (hasDerivAt_mul_const (fderiv ℝ f z d))
      exact h.hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      have h := step₁ s (Ico_subset_Icc_self hs)
      exact h.trans (mul_le_mul_of_nonneg_left hs.2.le hH))
    t right
  simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at step₂
  have hb₀ := bound 0 left
  simp only [zero_smul, add_zero] at hb₀
  have hbt := bound t right
  have hprod : |t * fderiv ℝ f z d| ≤ 2 * M + H * t * t := by
    rw [abs_le] at step₂ hb₀ hbt ⊢
    constructor <;> nlinarith [step₂.1, step₂.2, hb₀.1, hb₀.2, hbt.1, hbt.2]
  rw [abs_mul, abs_of_pos ht] at hprod
  have hdiv : |fderiv ℝ f z d| ≤ (2 * M + H * t * t) / t := by
    rw [le_div_iff₀ ht]
    linarith
  calc |fderiv ℝ f z d| ≤ (2 * M + H * t * t) / t := hdiv
    _ = 2 * M / t + H * t := by rw [add_div, mul_div_cancel_right₀ (H * t) ht.ne']

/-- **CM II Lemma 2.11 in planar coordinates.** Two disjoint ordered minimal
graphs with small slopes and separation at most `ρ` at the center stay
`C ρ`-close on `D_{R/2}(c)`; with second directional derivatives bounded by
`H`, the derivative of the separation along any `d` with `‖d‖ ≤ 1` is at most
`2 C ρ / t + 2 H t` on `D_{R/4}(c)`, for every `0 < t ≤ R/4`. -/
theorem planar_minimal_graph_separation_estimate {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} {c : ℂ}
    {R ρ H : ℝ} (openU : IsOpen U) (radius : 0 < R) (inside : closedBall c R ⊆ U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z Complex.I ^ 2 ≤ 1 / 4)
    (ordered : ∀ z ∈ ball c R, u₁ z < u₂ z) (close : u₂ c - u₁ c ≤ ρ)
    {d : ℂ} (hd : ‖d‖ ≤ 1)
    (hessian₁ : ∀ y ∈ ball c R, |fderiv ℝ (fun x => fderiv ℝ u₁ x d) y d| ≤ H)
    (hessian₂ : ∀ y ∈ ball c R, |fderiv ℝ (fun x => fderiv ℝ u₂ x d) y d| ≤ H)
    {z : ℂ} (hz : z ∈ ball c (R / 4)) {t : ℝ} (ht : 0 < t) (htR : t ≤ R / 4) :
    u₂ z - u₁ z ≤ minimalGraphSeparationHarnackConstant * ρ ∧
      |fderiv ℝ (fun x => u₂ x - u₁ x) z d| ≤
        2 * (minimalGraphSeparationHarnackConstant * ρ) / t + 2 * H * t := by
  have ballU : ball c R ⊆ U := ball_subset_closedBall.trans inside
  have halfR : ball c (R / 2) ⊆ ball c R := ball_subset_ball (by linarith)
  have upper : ∀ y ∈ ball c (R / 2),
      u₂ y - u₁ y ≤ minimalGraphSeparationHarnackConstant * ρ := by
    intro y hy
    have h := minimal_graph_separation_harnack openU radius inside smooth₁ smooth₂ minimal₁
      minimal₂ gradient₁ gradient₂ ordered hy (mem_ball_self (by linarith))
    exact h.trans (mul_le_mul_of_nonneg_left close (planarHarnackConstant_pos _ _).le)
  have segment : ∀ s ∈ Icc (0 : ℝ) t, z + s • d ∈ ball c (R / 2) := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 : ‖z + s • d - c‖ ≤ ‖z - c‖ + ‖s • d‖ := by
      rw [add_sub_right_comm]
      exact norm_add_le _ _
    have h2 : ‖s • d‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖d‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hd hs.1
        _ ≤ t := by linarith [hs.2]
    linarith
  have second : ∀ p ∈ ball c R,
      |fderiv ℝ (fun y => fderiv ℝ (fun x => u₂ x - u₁ x) y d) p d| ≤ 2 * H := by
    intro p hp
    have hpU := ballU hp
    have germ : (fun y => fderiv ℝ (fun x => u₂ x - u₁ x) y d) =ᶠ[𝓝 p]
        fun y => fderiv ℝ u₂ y d - fderiv ℝ u₁ y d := by
      filter_upwards [openU.mem_nhds hpU] with y hy
      rw [fderiv_fun_sub ((smooth₂ y hy).differentiableAt two_ne_zero)
        ((smooth₁ y hy).differentiableAt two_ne_zero), sub_apply]
    have hd₁ : DifferentiableAt ℝ (fun y => fderiv ℝ u₁ y d) p :=
      (((smooth₁ p hpU).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ (fun y => fderiv ℝ u₂ y d) p :=
      (((smooth₂ p hpU).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    rw [germ.fderiv_eq (𝕜 := ℝ), fderiv_fun_sub hd₂ hd₁, sub_apply]
    have a := hessian₁ p hp
    have b := hessian₂ p hp
    have h := abs_add_le (fderiv ℝ (fun y => fderiv ℝ u₂ y d) p d)
      (-(fderiv ℝ (fun y => fderiv ℝ u₁ y d) p d))
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith
  refine ⟨upper z (ball_subset_ball (by linarith) hz), ?_⟩
  exact planar_directional_derivative_interpolation
    (U := U) (fun y hy => (smooth₂ y hy).sub (smooth₁ y hy)) ht
    (fun s hs => ballU (halfR (segment s hs)))
    (fun s hs => by
      have hpos := ordered _ (halfR (segment s hs))
      rw [abs_of_pos (sub_pos.mpr hpos)]
      exact upper _ (segment s hs))
    (fun s hs => second _ (halfR (segment s hs)))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_directional_derivative_interpolation
#print axioms TwoAxisHelicoid.planar_minimal_graph_separation_estimate
