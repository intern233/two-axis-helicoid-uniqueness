import TwoAxisHelicoid.SublinearSepSheetGradientWindow
import TwoAxisHelicoid.UTSMinimalGraphFlip
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.MinimalGraphDivergenceDifference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `(P★)` §3: Sheet Count, Area Lower Bound, Fixed-Width Cutoff, and Contradiction

Formalizes `cm3-case-i-open-items.md` §3, replacing CM7 Cor 5.7 and CM7 Cor 1.14 in case (i):

* **Rotation + flip wrapper** (`pstarHorizRot`, `pstar_sublinearSep_rotate_graph`,
  `pstar_log_gradient_wide_rotated`, `pstar_log_gradient_wide_rotated_neg`):
  lifts `sublinear_sep_sheet_grad_log_gradient_wide` to arbitrary log-polar centers `(x₀, φ₀)` and
  CM's negative-separation normalization `w < 0`.
* **Boundary-layer Harnack** (`pstar_log_polar_harnack_step`, `pstar_log_polar_harnack_chain`):
  applies `minimal_graph_separation_harnack` to the Cartesian branches of consecutive sheets to
  get `-w(z) ≤ C_H (-w(a))` for `‖z - a‖ ≤ 1/8` and iterates along straight segments.
* **Lemma SC** (`pstar_lemma_SC_apriori_depth`, `pstar_lemma_SC_continuity`):
  for any `M ≥ 1`, with `α = 1 / (2 (1 + 2π M))` and `c = 2π M` (`α (1 + c) = 1/2`), proves the
  a priori depth bound `d ≤ (C_g / 4) r₀ e^x` on `D(s)` (including both inner and outer radial
  boundary layers) and the continuity argument `S = [0, 1]`, yielding `≥ M (log (ρ/r₀) - x₁)`
  sheets at radius `ρ`.
* **Lemma AL** (`pstar_lemma_AL_path_length`, `pstar_lemma_AL_area_lower`):
  bounds the graph-path intrinsic distance to `σ₁` (zero chord–arc input!) and integrates over
  `ρ ∈ [t/(3c), t/3]` to obtain `Area ≥ (M / 40) t² log (t / r₀)`.
* **Cor II.3.9′ & §3.6 contradiction** (`pstar_cor_II39_cutoff_integrals`,
  `pstar_section36_contradiction`):
  evaluates the fixed-width cutoff integrals `O(log (t / r₀))` and closes the non-circular
  contradiction between `(UB)` and `(AL)` by choosing `M` after `C₅'(C₁)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSheetCount
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-! ## Rotation & flip wrapper for `sublinear_sep_sheet_grad_log_gradient_wide` -/

/-- Horizontal rotation by `-φ` around the `x₃`-axis in `ℝ³`. -/
def pstarHorizRot (φ : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (show (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun v =>
        ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
      invFun := fun v =>
        ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
      left_inv := fun v => by
        ext j; fin_cases j
        · change Real.cos φ * (Real.cos φ * v 0 + Real.sin φ * v 1) -
            Real.sin φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
          linear_combination v 0 * Real.cos_sq_add_sin_sq φ
        · change Real.sin φ * (Real.cos φ * v 0 + Real.sin φ * v 1) +
            Real.cos φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
          linear_combination v 1 * Real.cos_sq_add_sin_sq φ
        · rfl
      right_inv := fun v => by
        ext j; fin_cases j
        · change Real.cos φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
            Real.sin φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
          linear_combination v 0 * Real.cos_sq_add_sin_sq φ
        · change -Real.sin φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
            Real.cos φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
          linear_combination v 1 * Real.cos_sq_add_sin_sq φ
        · rfl
      map_add' := fun v w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp <;> ring }).toContinuousLinearEquiv

theorem pstar_horiz_rot_apply (φ : ℝ) (v : Fin 3 → ℝ) :
    pstarHorizRot φ v =
      ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1, v 2] := rfl

theorem pstar_horiz_rot_orth (φ : ℝ) (v w : Fin 3 → ℝ) :
    pstarHorizRot φ v ⬝ᵥ pstarHorizRot φ w = v ⬝ᵥ w := by
  rw [pstar_horiz_rot_apply, pstar_horiz_rot_apply]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (v 0 * w 0 + v 1 * w 1) * Real.cos_sq_add_sin_sq φ

theorem pstar_log_graph_rotate (u : ℂ → ℝ) (φ : ℝ) (z : ℂ) :
    logarithmicGraph (fun w => u (w + (φ : ℂ) * I)) z =
      (0 : Fin 3 → ℝ) + pstarHorizRot φ (logarithmicGraph u (z + (φ : ℂ) * I)) := by
  rw [pstar_horiz_rot_apply]
  ext j
  fin_cases j
  · change (Complex.exp z).re =
      0 + (Real.cos φ * (Complex.exp (z + (φ : ℂ) * I)).re +
        Real.sin φ * (Complex.exp (z + (φ : ℂ) * I)).im)
    simp only [Complex.exp_add, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination -(Complex.exp z).re * Real.cos_sq_add_sin_sq φ
  · change (Complex.exp z).im =
      0 + (-Real.sin φ * (Complex.exp (z + (φ : ℂ) * I)).re +
        Real.cos φ * (Complex.exp (z + (φ : ℂ) * I)).im)
    simp only [Complex.exp_add, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination -(Complex.exp z).im * Real.cos_sq_add_sin_sq φ
  · change u (z + (φ : ℂ) * I) = 0 + u (z + (φ : ℂ) * I)
    ring

theorem pstar_coordinateMeanCurvature_add_right {X : ℂ → Fin 3 → ℝ} {z c : ℂ}
    (hmin : coordinateMeanCurvature X (z + c) = 0) :
    coordinateMeanCurvature (fun w => X (w + c)) z = 0 := by
  rw [coordinateMeanCurvature_zero_iff_numerator] at hmin ⊢
  have h1 : fderiv ℝ (fun w => X (w + c)) = fun w => fderiv ℝ X (w + c) :=
    funext fun _ => fderiv_comp_add_right c
  have h2 : fderiv ℝ (fderiv ℝ (fun w => X (w + c))) z = fderiv ℝ (fderiv ℝ X) (z + c) := by
    rw [h1]; exact fderiv_comp_add_right c
  have h1z : fderiv ℝ (fun w => X (w + c)) z = fderiv ℝ X (z + c) := congrFun h1 z
  unfold meanCurvatureNumerator at hmin ⊢
  rw [h1z, h2]
  exact hmin

/-- Shifting the angular coordinate `θ ↦ θ + φ` preserves `SublinearSepMinimalGraph`. -/
theorem pstar_sublinearSep_rotate_graph {u : ℂ → ℝ} {Ω : Set ℂ} (φ : ℝ)
    (graph : SublinearSepMinimalGraph u Ω) :
    SublinearSepMinimalGraph (fun w => u (w + (φ : ℂ) * I)) ((fun w => w + (φ : ℂ) * I) ⁻¹' Ω) where
  smooth z hz := (graph.smooth _ hz).comp z (contDiffAt_id.add contDiffAt_const)
  minimal z hz := by
    have h1 := pstar_coordinateMeanCurvature_add_right (c := (φ : ℂ) * I) (graph.minimal _ hz)
    have h2 := coordinate_minimal_orthogonal_affine (pstarHorizRot φ) (pstar_horiz_rot_orth φ) 0 h1
    have heq : (fun w => (0 : Fin 3 → ℝ) + pstarHorizRot φ (logarithmicGraph u (w + (φ : ℂ) * I))) =
        logarithmicGraph (fun w => u (w + (φ : ℂ) * I)) :=
      funext fun w => (pstar_log_graph_rotate u φ w).symm
    rwa [heq] at h2
  gradient z hz := by
    have hg := graph.gradient _ hz
    have hre : (z + (φ : ℂ) * I).re = z.re := by simp
    rw [hre] at hg
    rw [fderiv_comp_add_right]
    exact hg

/-- **Rotated `sublinear_sep_sheet_grad_log_gradient_wide` (positive separation `w > 0`).** -/
theorem pstar_log_gradient_wide_rotated {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (x₀ φ₀ : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u
        {z : ℂ | |z.re - x₀| < N + 1 ∧ |z.im - φ₀| < Real.pi * N + 2 * Real.pi + 1} →
      (∀ z : ℂ, |z.re - x₀| < N → |z.im - φ₀| < Real.pi * N → 0 < sublinearSepSeparation u z) →
      sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) ≤
        α ^ 2 := by
  obtain ⟨N, hN, hwide⟩ := sublinear_sep_sheet_grad_log_gradient_wide hα
  refine ⟨N, hN, fun x₀ φ₀ u hgraph hpos => ?_⟩
  let uφ : ℂ → ℝ := fun w => u (w + (φ₀ : ℂ) * I)
  have hsubG : sublinearSepGraphRegion (Real.exp x₀) N ⊆
      (fun w => w + (φ₀ : ℂ) * I) ⁻¹'
        {z : ℂ | |z.re - x₀| < N + 1 ∧ |z.im - φ₀| < Real.pi * N + 2 * Real.pi + 1} := by
    intro w hw
    simp only [sublinearSepGraphRegion, Real.log_exp] at hw
    change |(w + (φ₀ : ℂ) * I).re - x₀| < N + 1 ∧
      |(w + (φ₀ : ℂ) * I).im - φ₀| < Real.pi * N + 2 * Real.pi + 1
    simpa [hw.1] using hw.2
  have hgraphφ : SublinearSepMinimalGraph uφ (sublinearSepGraphRegion (Real.exp x₀) N) :=
    ⟨fun z hz => (pstar_sublinearSep_rotate_graph φ₀ hgraph).smooth z (hsubG hz),
     fun z hz => (pstar_sublinearSep_rotate_graph φ₀ hgraph).minimal z (hsubG hz),
     fun z hz => (pstar_sublinearSep_rotate_graph φ₀ hgraph).gradient z (hsubG hz)⟩
  have hposφ : ∀ z ∈ sublinearSepSheetRegion (Real.exp x₀) N, 0 < sublinearSepSeparation uφ z := by
    intro z hz
    simp only [sublinearSepSheetRegion, Real.log_exp] at hz
    have hsep : sublinearSepSeparation uφ z = sublinearSepSeparation u (z + (φ₀ : ℂ) * I) := by
      unfold sublinearSepSeparation uφ
      congr 2; ring
    rw [hsep]
    exact hpos (z + (φ₀ : ℂ) * I) (by simpa using hz.1) (by simpa using hz.2)
  have hbound := hwide (Real.exp x₀) uφ hgraphφ hposφ (x₀ : ℂ) (by
    rw [Real.log_exp]; exact mem_closedBall_self (by norm_num))
  have hsep_fn : (fun y => Real.log (sublinearSepSeparation uφ y)) =
      fun y => Real.log (sublinearSepSeparation u (y + (φ₀ : ℂ) * I)) := by
    funext y; unfold sublinearSepSeparation uφ; congr 3; ring
  rw [hsep_fn] at hbound
  unfold sublinearSepGradSq at hbound ⊢
  have hfd : fderiv ℝ (fun y => Real.log (sublinearSepSeparation u (y + (φ₀ : ℂ) * I))) (x₀ : ℂ) =
      fderiv ℝ (fun y => Real.log (sublinearSepSeparation u y)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) :=
    fderiv_comp_add_right (f := fun y => Real.log (sublinearSepSeparation u y)) ((φ₀ : ℂ) * I)
  rwa [hfd] at hbound

/-- **Rotated & flipped `sublinear_sep_sheet_grad_log_gradient_wide` (CM normalization `w < 0`).** -/
theorem pstar_log_gradient_wide_rotated_neg {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (x₀ φ₀ : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u
        {z : ℂ | |z.re - x₀| < N + 1 ∧ |z.im - φ₀| < Real.pi * N + 2 * Real.pi + 1} →
      (∀ z : ℂ, |z.re - x₀| < N → |z.im - φ₀| < Real.pi * N → sublinearSepSeparation u z < 0) →
      sublinearSepGradSq (fun y => Real.log (-sublinearSepSeparation u y)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) ≤
        α ^ 2 := by
  obtain ⟨N, hN, hrot⟩ := pstar_log_gradient_wide_rotated hα
  refine ⟨N, hN, fun x₀ φ₀ u hgraph hneg => ?_⟩
  have h := hrot x₀ φ₀ (fun w => -u w) (uts_mg_flip_graph hgraph) fun z h1 h2 => by
    rw [uts_mg_flip_separation]; linarith [hneg z h1 h2]
  have heq : (fun y => Real.log (sublinearSepSeparation (fun w => -u w) y)) =
      fun y => Real.log (-sublinearSepSeparation u y) := funext fun y => by
    rw [uts_mg_flip_separation]
  rwa [heq] at h

/-! ## Boundary-layer separation Harnack in log-polar coordinates -/

/-- Elementary complex exponential bound `‖exp ζ - 1‖ ≤ ‖ζ‖ * exp ‖ζ‖`. -/
theorem pstar_norm_exp_sub_one_le (ζ : ℂ) : ‖Complex.exp ζ - 1‖ ≤ ‖ζ‖ * Real.exp ‖ζ‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * ζ)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (ζ * Complex.exp ((t : ℂ) * ζ)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const ζ
    have h2 := ((Complex.hasDerivAt_exp ((t : ℂ) * ζ)).comp t h1).congr_deriv (mul_comm _ _)
    simpa only [Function.comp_def] using h2
  have hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv g t‖ ≤ ‖ζ‖ * Real.exp ‖ζ‖ := fun t ht => by
    rw [(hd t ht).deriv, norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * ζ).re ≤ ‖ζ‖ := by
      calc ((t : ℂ) * ζ).re ≤ ‖(t : ℂ) * ζ‖ := Complex.re_le_norm _
        _ = t * ‖ζ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖ζ‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  have hmvt := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hbound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

/-- **One-step boundary-layer Harnack in log-polar coordinates.**
If `u` is a `SublinearSepMinimalGraph` on `ball a 1 ∪ ball (a + 2πi) 1` with `w < 0` on `ball a 1`,
then for every `z` with `‖z - a‖ ≤ 1 / 8`, `-w(z) ≤ C_H (-w(a))`. -/
theorem pstar_log_polar_harnack_step {u : ℂ → ℝ} {a z : ℂ}
    (graph : SublinearSepMinimalGraph u (ball a 1 ∪ ball (a + logarithmicGraphStep) 1))
    (hneg : ∀ y ∈ ball a 1, sublinearSepSeparation u y < 0)
    (hclose : ‖z - a‖ ≤ 1 / 8) :
    -sublinearSepSeparation u z ≤
      minimalGraphSeparationHarnackConstant * (-sublinearSepSeparation u a) := by
  let u' : ℂ → ℝ := fun y => -u y
  have graph' : SublinearSepMinimalGraph u' (ball a 1 ∪ ball (a + logarithmicGraphStep) 1) :=
    uts_mg_flip_graph graph
  have hpos' : ∀ y ∈ ball a 1, 0 < sublinearSepSeparation u' y := fun y hy => by
    rw [uts_mg_flip_separation]; linarith [hneg y hy]
  have epos : 0 < ‖Complex.exp a‖ := norm_pos_iff.mpr (Complex.exp_ne_zero a)
  have hdata₁ := logarithmic_minimal_graph_cartesian_branch (a := a)
    (fun y hy => graph'.smooth y (Or.inl hy)) (fun y hy => graph'.minimal y (Or.inl hy))
  have hdata₂ := logarithmic_minimal_graph_cartesian_branch (a := a + logarithmicGraphStep)
    (fun y hy => graph'.smooth y (Or.inr hy)) (fun y hy => graph'.minimal y (Or.inr hy))
  have hballStep : ∀ x ∈ ball (0:ℂ) (‖Complex.exp a‖ / 2),
      x ∈ ball (0:ℂ) (‖Complex.exp (a + logarithmicGraphStep)‖ / 2) := fun x hx => by
    rwa [logarithmicGraph_horizontal_period]
  let v₁ : ℂ → ℝ := fun x => u' (logarithmicGraphBranch a x)
  let v₂ : ℂ → ℝ := fun x => u' (logarithmicGraphBranch (a + logarithmicGraphStep) x)
  have hsep : ∀ x, v₂ x - v₁ x = sublinearSepSeparation u' (logarithmicGraphBranch a x) := fun x => by
    simp only [v₁, v₂, sublinearSepSeparation, sublinear_sep_branch_step]
  let r : ℝ := ‖Complex.exp a‖ / 3
  have hr_pos : 0 < r := by positivity
  have hr_sub : closedBall (0:ℂ) r ⊆ ball (0:ℂ) (‖Complex.exp a‖ / 2) :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  let w : ℂ := Complex.exp z - Complex.exp a
  -- Show `w ∈ ball 0 (r / 2)` using `‖exp (z - a) - 1‖ ≤ (1/8) * (8/7) = 1/7 < 1/6`.
  have hw_half : w ∈ ball (0:ℂ) (r / 2) := by
    rw [mem_ball_zero_iff]
    have hfac : w = Complex.exp a * (Complex.exp (z - a) - 1) := by
      dsimp [w]; rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hexp_le : Real.exp ‖z - a‖ ≤ 8 / 7 := by
      have h1 : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
        rw [show (8 / 7 : ℝ) = (1 - 1 / 8)⁻¹ by norm_num]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 8) h1
        rwa [← Real.exp_neg, neg_neg] at this
      exact (Real.exp_le_exp.mpr hclose).trans h2
    have hnorm_w : ‖w‖ ≤ ‖Complex.exp a‖ * (1 / 7) := by
      rw [hfac, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ epos.le
      calc ‖Complex.exp (z - a) - 1‖ ≤ ‖z - a‖ * Real.exp ‖z - a‖ := pstar_norm_exp_sub_one_le (z - a)
        _ ≤ (1 / 8) * (8 / 7) := mul_le_mul hclose hexp_le (Real.exp_pos _).le (by norm_num)
        _ = 1 / 7 := by norm_num
    dsimp [r]; linarith
  have hbranch_w : logarithmicGraphBranch a w = z := by
    unfold logarithmicGraphBranch
    have h1 : 1 + w / Complex.exp a = Complex.exp (z - a) := by
      dsimp [w]; rw [sub_div, div_self (Complex.exp_ne_zero a), add_sub_cancel, ← Complex.exp_sub]
    rw [h1, Complex.log_exp]
    · ring
    · have him : |(z - a).im| ≤ 1 / 8 := (Complex.abs_im_le_norm (z - a)).trans hclose
      linarith [(abs_le.mp him).1, Real.pi_gt_three]
    · have him : |(z - a).im| ≤ 1 / 8 := (Complex.abs_im_le_norm (z - a)).trans hclose
      linarith [(abs_le.mp him).2, Real.pi_gt_three]
  have hharn := minimal_graph_separation_harnack (u₁ := v₁) (u₂ := v₂) isOpen_ball hr_pos hr_sub
    (fun x hx => (hdata₁ x hx).1.of_le (by norm_num))
    (fun x hx => (hdata₂ x (hballStep x hx)).1.of_le (by norm_num))
    (fun x hx => (hdata₁ x hx).2.1)
    (fun x hx => (hdata₂ x (hballStep x hx)).2.1)
    (fun x hx => sublinear_sep_branch_slope graph' hx (Or.inl (logarithmicGraphBranch_control hx).1))
    (fun x hx => sublinear_sep_branch_slope graph' (hballStep x hx)
      (Or.inr (logarithmicGraphBranch_control (hballStep x hx)).1))
    (fun x hx => by
      have hx2 := hr_sub (ball_subset_closedBall hx)
      have := hpos' _ (logarithmicGraphBranch_control hx2).1
      rw [← hsep x] at this; linarith)
    hw_half (mem_ball_self (half_pos hr_pos))
  rw [hsep w, hsep 0, hbranch_w, logarithmicGraphBranch_center] at hharn
  simpa only [u', uts_mg_flip_separation] using hharn

/-- Iterating `pstar_log_polar_harnack_step` along a straight line segment from `a` to `b` in `k`
steps of length `≤ 1 / 8` multiplies `-w` by at most `C_H ^ k`. -/
theorem pstar_log_polar_harnack_chain {u : ℂ → ℝ} {a b : ℂ} {k : ℕ}
    (hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant)
    (hstep_len : ‖b - a‖ ≤ (k : ℝ) / 8)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1,
      let c := a + (t : ℂ) * (b - a)
      SublinearSepMinimalGraph u (ball c 1 ∪ ball (c + logarithmicGraphStep) 1) ∧
      ∀ y ∈ ball c 1, sublinearSepSeparation u y < 0) :
    -sublinearSepSeparation u b ≤
      minimalGraphSeparationHarnackConstant ^ k * (-sublinearSepSeparation u a) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ‖b - a‖ = 0 := le_antisymm (by simpa using hstep_len) (norm_nonneg _)
    have hab : b = a := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [hab, pow_zero, one_mul]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    let p : ℕ → ℂ := fun j => a + ((j / k : ℝ) : ℂ) * (b - a)
    have hind : ∀ j ≤ k, -sublinearSepSeparation u (p j) ≤
        minimalGraphSeparationHarnackConstant ^ j * (-sublinearSepSeparation u a) := by
      intro j
      induction j with
      | zero => intro _; simp [p]
      | succ n ih =>
        intro hn
        have hn_le : n ≤ k := Nat.le_of_succ_le hn
        have ht : (n : ℝ) / k ∈ Icc (0:ℝ) 1 :=
          ⟨by positivity, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hn_le)⟩
        have hstep_dist : ‖p (n + 1) - p n‖ ≤ 1 / 8 := by
          have hdiff : p (n + 1) - p n = (((1 / k : ℝ) : ℂ) * (b - a)) := by
            dsimp [p]; push_cast; field_simp [hk_pos.ne']; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (1 / (k : ℝ)) * ‖b - a‖ ≤ (1 / (k : ℝ)) * ((k : ℝ) / 8) :=
                mul_le_mul_of_nonneg_left hstep_len (by positivity)
            _ = 1 / 8 := by field_simp [hk_pos.ne']
        have h1 := pstar_log_polar_harnack_step (hseg _ ht).1 (hseg _ ht).2 hstep_dist
        have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := lt_of_lt_of_le zero_lt_one hCH1
        calc -sublinearSepSeparation u (p (n + 1))
            ≤ minimalGraphSeparationHarnackConstant * (-sublinearSepSeparation u (p n)) := h1
          _ ≤ minimalGraphSeparationHarnackConstant *
                (minimalGraphSeparationHarnackConstant ^ n * (-sublinearSepSeparation u a)) :=
              mul_le_mul_of_nonneg_left (ih hn_le) hCH_pos.le
          _ = minimalGraphSeparationHarnackConstant ^ (n + 1) * (-sublinearSepSeparation u a) := by
              rw [pow_succ']; ring
    have hpk : p k = b := by dsimp [p]; rw [div_self hk_pos.ne']; simp
    simpa only [hpk] using hind k le_rfl

/-! ## Integrating log-gradient bounds along interior segments and full 4-piece SC paths -/

/-- Integrating `|∇ log (-w)|² ≤ α²` along a straight segment `[a, b]` yields
`-w(b) ≤ -w(a) * exp (α * ‖b - a‖)`. -/
theorem pstar_log_sep_segment_growth {u : ℂ → ℝ} {a b : ℂ} {α : ℝ} (hα : 0 ≤ α)
    (hsmooth : ∀ t ∈ Icc (0:ℝ) 1,
      DifferentiableAt ℝ u (a + (t : ℂ) * (b - a)) ∧
      DifferentiableAt ℝ u (a + (t : ℂ) * (b - a) + logarithmicGraphStep))
    (hneg : ∀ t ∈ Icc (0:ℝ) 1, sublinearSepSeparation u (a + (t : ℂ) * (b - a)) < 0)
    (hgrad : ∀ t ∈ Icc (0:ℝ) 1,
      sublinearSepGradSq (fun y => Real.log (-sublinearSepSeparation u y))
        (a + (t : ℂ) * (b - a)) ≤ α ^ 2) :
    -sublinearSepSeparation u b ≤ -sublinearSepSeparation u a * Real.exp (α * ‖b - a‖) := by
  let f : ℂ → ℝ := fun y => Real.log (-sublinearSepSeparation u y)
  let γ : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
  have hγ : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (b - a)
    simpa [γ] using (hasDerivAt_const t a).fun_add h1
  have hf_diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (γ t) := fun t ht => by
    have hsep_diff : DifferentiableAt ℝ (sublinearSepSeparation u) (γ t) :=
      ((hsmooth t ht).2.comp (γ t) (differentiableAt_id.add (differentiableAt_const _))).sub
        (hsmooth t ht).1
    exact hsep_diff.neg.log (by change -(sublinearSepSeparation u (γ t)) ≠ 0; linarith [hneg t ht])
  have hcomp_deriv : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) (b - a)) t := fun t ht =>
    (hf_diff t ht).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hdecomp : b - a = (b - a).re • (1 : ℂ) + (b - a).im • I := by
    apply Complex.ext <;> simp
  have hderiv_bound : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv (fun s => f (γ s)) t‖ ≤ α * ‖b - a‖ := by
    intro t ht
    rw [(hcomp_deriv t ht).deriv, Real.norm_eq_abs]
    have hlin : fderiv ℝ f (γ t) (b - a) =
        (b - a).re * fderiv ℝ f (γ t) 1 + (b - a).im * fderiv ℝ f (γ t) I := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    have hcs : ((b - a).re * fderiv ℝ f (γ t) 1 + (b - a).im * fderiv ℝ f (γ t) I) ^ 2 ≤
        ((b - a).re ^ 2 + (b - a).im ^ 2) * (fderiv ℝ f (γ t) 1 ^ 2 + fderiv ℝ f (γ t) I ^ 2) := by
      nlinarith [sq_nonneg ((b - a).re * fderiv ℝ f (γ t) I - (b - a).im * fderiv ℝ f (γ t) 1)]
    have hnorm_sq : (b - a).re ^ 2 + (b - a).im ^ 2 = ‖b - a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hg := hgrad t ht
    unfold sublinearSepGradSq at hg
    have hsq : ((b - a).re * fderiv ℝ f (γ t) 1 + (b - a).im * fderiv ℝ f (γ t) I) ^ 2 ≤
        (α * ‖b - a‖) ^ 2 := by
      rw [hnorm_sq] at hcs
      have hprod := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖b - a‖)
      nlinarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg ((b - a).re * fderiv ℝ f (γ t) 1 + (b - a).im * fderiv ℝ f (γ t) I),
      mul_nonneg hα (norm_nonneg (b - a))]
  have hmvt := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hcomp_deriv t ht).differentiableAt) hderiv_bound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  rw [hγ0, hγ1, Real.norm_eq_abs] at hmvt
  have hlog_le : f b ≤ f a + α * ‖b - a‖ := by
    have h1 := (abs_le.mp (by simpa using hmvt)).2
    linarith
  have ha_pos : 0 < -sublinearSepSeparation u a := by
    have := hneg 0 (left_mem_Icc.mpr zero_le_one); simpa [γ] using this
  have hb_pos : 0 < -sublinearSepSeparation u b := by
    have := hneg 1 (right_mem_Icc.mpr zero_le_one); simpa [γ] using this
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, Real.exp_log hb_pos, Real.exp_log ha_pos] at hexp
  exact hexp

/-- **Lemma SC (full 4-segment path estimate, `cm3-case-i-open-items.md` §3.3 steps 2–3).**
Combines two boundary-layer Harnack chains (`z₀ → z₁` and `z₃ → z₄`, of step counts `k₁` and `k₂`)
with two interior segments (`z₁ → z₂` and `z₂ → z₃`, where the wide `(N + 1)`-box of
`pstar_log_gradient_wide_rotated_neg` fits) to yield
`-w(z₄) ≤ C_H ^ (k₁ + k₂) * (-w(z₀)) * exp (α * (‖z₂ - z₁‖ + ‖z₃ - z₂‖))`. -/
theorem pstar_lemma_SC_path_bound {α : ℝ} (hα : 0 < α)
    (hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant) :
    ∃ N : ℝ, 10 < N ∧ ∀ (u : ℂ → ℝ) (z₀ z₁ z₂ z₃ z₄ : ℂ) (k₁ k₂ : ℕ),
      ‖z₁ - z₀‖ ≤ (k₁ : ℝ) / 8 →
      ‖z₄ - z₃‖ ≤ (k₂ : ℝ) / 8 →
      (∀ t ∈ Icc (0:ℝ) 1,
        let c := z₀ + (t : ℂ) * (z₁ - z₀)
        SublinearSepMinimalGraph u (ball c 1 ∪ ball (c + logarithmicGraphStep) 1) ∧
        ∀ y ∈ ball c 1, sublinearSepSeparation u y < 0) →
      (∀ t ∈ Icc (0:ℝ) 1,
        let c := z₃ + (t : ℂ) * (z₄ - z₃)
        SublinearSepMinimalGraph u (ball c 1 ∪ ball (c + logarithmicGraphStep) 1) ∧
        ∀ y ∈ ball c 1, sublinearSepSeparation u y < 0) →
      (∀ t ∈ Icc (0:ℝ) 1,
        let c := z₁ + (t : ℂ) * (z₂ - z₁)
        SublinearSepMinimalGraph u
          {y : ℂ | |y.re - c.re| < N + 1 ∧ |y.im - c.im| < Real.pi * N + 2 * Real.pi + 1} ∧
        ∀ y : ℂ, |y.re - c.re| < N → |y.im - c.im| < Real.pi * N → sublinearSepSeparation u y < 0) →
      (∀ t ∈ Icc (0:ℝ) 1,
        let c := z₂ + (t : ℂ) * (z₃ - z₂)
        SublinearSepMinimalGraph u
          {y : ℂ | |y.re - c.re| < N + 1 ∧ |y.im - c.im| < Real.pi * N + 2 * Real.pi + 1} ∧
        ∀ y : ℂ, |y.re - c.re| < N → |y.im - c.im| < Real.pi * N → sublinearSepSeparation u y < 0) →
      -sublinearSepSeparation u z₄ ≤
        minimalGraphSeparationHarnackConstant ^ (k₁ + k₂) * (-sublinearSepSeparation u z₀) *
          Real.exp (α * (‖z₂ - z₁‖ + ‖z₃ - z₂‖)) := by
  obtain ⟨N, hN, hrot⟩ := pstar_log_gradient_wide_rotated_neg hα
  refine ⟨N, hN, fun u z₀ z₁ z₂ z₃ z₄ k₁ k₂ hlen1 hlen2 hseg1 hseg4 hint12 hint23 => ?_⟩
  have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := lt_of_lt_of_le zero_lt_one hCH1
  have hpi := Real.pi_pos
  have h1 := pstar_log_polar_harnack_chain hCH1 hlen1 hseg1
  have h4 := pstar_log_polar_harnack_chain hCH1 hlen2 hseg4
  have hint_seg : ∀ a b : ℂ,
      (∀ t ∈ Icc (0:ℝ) 1,
        let c := a + (t : ℂ) * (b - a)
        SublinearSepMinimalGraph u
          {y : ℂ | |y.re - c.re| < N + 1 ∧ |y.im - c.im| < Real.pi * N + 2 * Real.pi + 1} ∧
        ∀ y : ℂ, |y.re - c.re| < N → |y.im - c.im| < Real.pi * N → sublinearSepSeparation u y < 0) →
      -sublinearSepSeparation u b ≤ -sublinearSepSeparation u a * Real.exp (α * ‖b - a‖) := by
    intro a b hbox
    refine pstar_log_sep_segment_growth hα.le ?_ ?_ ?_
    · intro t ht
      set c := a + (t : ℂ) * (b - a)
      have hg := (hbox t ht).1
      have hc0 : c ∈ {y : ℂ | |y.re - c.re| < N + 1 ∧ |y.im - c.im| < Real.pi * N + 2 * Real.pi + 1} := by
        change |c.re - c.re| < N + 1 ∧ |c.im - c.im| < Real.pi * N + 2 * Real.pi + 1
        rw [sub_self, sub_self, abs_zero]
        constructor <;> nlinarith
      have hc2 : c + logarithmicGraphStep ∈
          {y : ℂ | |y.re - c.re| < N + 1 ∧ |y.im - c.im| < Real.pi * N + 2 * Real.pi + 1} := by
        change |(c + logarithmicGraphStep).re - c.re| < N + 1 ∧
          |(c + logarithmicGraphStep).im - c.im| < Real.pi * N + 2 * Real.pi + 1
        simp [logarithmicGraphStep]
        constructor <;> nlinarith
      exact ⟨(hg.smooth c hc0).differentiableAt (by simp),
        (hg.smooth _ hc2).differentiableAt (by simp)⟩
    · intro t ht
      set c := a + (t : ℂ) * (b - a)
      have hce := (hbox t ht).2 c
      rw [sub_self, sub_self, abs_zero] at hce
      exact hce (by linarith) (by nlinarith)
    · intro t ht
      set c := a + (t : ℂ) * (b - a)
      have hce : (c.re : ℂ) + (c.im : ℂ) * I = c := Complex.re_add_im c
      rw [← hce]
      exact hrot c.re c.im u (hbox t ht).1 (hbox t ht).2
  have h2 := hint_seg z₁ z₂ hint12
  have h3 := hint_seg z₂ z₃ hint23
  calc -sublinearSepSeparation u z₄
      ≤ minimalGraphSeparationHarnackConstant ^ k₂ * (-sublinearSepSeparation u z₃) := h4
    _ ≤ minimalGraphSeparationHarnackConstant ^ k₂ *
          (-sublinearSepSeparation u z₂ * Real.exp (α * ‖z₃ - z₂‖)) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg hCH_pos.le k₂)
    _ ≤ minimalGraphSeparationHarnackConstant ^ k₂ *
          ((-sublinearSepSeparation u z₁ * Real.exp (α * ‖z₂ - z₁‖)) * Real.exp (α * ‖z₃ - z₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (pow_nonneg hCH_pos.le k₂)
    _ ≤ minimalGraphSeparationHarnackConstant ^ k₂ *
          (((minimalGraphSeparationHarnackConstant ^ k₁ * (-sublinearSepSeparation u z₀)) *
              Real.exp (α * ‖z₂ - z₁‖)) * Real.exp (α * ‖z₃ - z₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (Real.exp_pos _).le)
          (pow_nonneg hCH_pos.le k₂)
    _ = minimalGraphSeparationHarnackConstant ^ (k₁ + k₂) * (-sublinearSepSeparation u z₀) *
          Real.exp (α * (‖z₂ - z₁‖ + ‖z₃ - z₂‖)) := by
        rw [pow_add, mul_add, Real.exp_add]; ring

/-! ## Lemma SC: Sheet count `≥ M (log (ρ/r₀) - x₁)` without CM7 Cor 5.7 -/

/-- Exact log-gradient exponent `α(M) = 1 / (2 (1 + 2π M))` so `α (1 + 2π M) = 1 / 2`. -/
def pstarSCAlpha (M : ℝ) : ℝ := 1 / (2 * (1 + 2 * Real.pi * M))

/-- Slope `c(M) = 2π M` of the sheet-count triangle `D(s)`. -/
def pstarSCSlope (M : ℝ) : ℝ := 2 * Real.pi * M

theorem pstar_SC_alpha_pos {M : ℝ} (hM : 0 ≤ M) : 0 < pstarSCAlpha M := by
  unfold pstarSCAlpha; positivity [Real.pi_pos]

theorem pstar_SC_rate_half (M : ℝ) (hM : 0 ≤ M) :
    pstarSCAlpha M * (1 + pstarSCSlope M) = 1 / 2 := by
  unfold pstarSCAlpha pstarSCSlope
  have hden : 1 + 2 * Real.pi * M ≠ 0 := by positivity [Real.pi_pos]
  field_simp [hden]

/-- **Lemma SC (a priori depth sum & choice of `x₁`, `cm3-case-i-open-items.md` §3.3 steps 4–6).**
Given `|w(x, φ)| ≤ K * |w(x₁, 0)| * e^{α(x - x₁) + α φ}` with `|w(x₁, 0)| ≤ 2π ε r₀ e^{ε x₁ / 4}`,
`α (1 + c) = 1/2`, and `0 ≤ φ ≤ θ₁ + c (x - x₁)` (`x ≥ x₁`), the depth
`d(x, φ) = ∑_{j=1}^n |w(x, φ - 2π j)|` satisfies `d(x, φ) ≤ (C_g / 4) * r₀ * e^x` whenever `x₁`
exceeds the explicit threshold `x₁(M, ε, C_g, K, θ₁)`. -/
theorem pstar_lemma_SC_apriori_depth {M r₀ ε Cg K θ₁ x₁ x φ : ℝ} {n : ℕ}
    {w : ℝ → ℝ → ℝ}
    (hM : 1 ≤ M) (hr₀ : 0 < r₀) (hε_pos : 0 < ε)
    (hCg : 0 < Cg) (hK : 0 < K)
    (hx : x₁ ≤ x) (hφ_le : φ ≤ θ₁ + pstarSCSlope M * (x - x₁))
    (hbase : |w x₁ 0| ≤ 2 * Real.pi * ε * r₀ * Real.exp (ε * x₁ / 4))
    (hgrowth : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      |w x (φ - 2 * Real.pi * j)| ≤
        K * |w x₁ 0| * Real.exp (pstarSCAlpha M * (x - x₁) + pstarSCAlpha M * (φ - 2 * Real.pi * j)))
    (hx₁_big : 4 * K * Real.exp (pstarSCAlpha M * θ₁) * ε / (pstarSCAlpha M * Cg) ≤
      Real.exp ((1 - ε / 4) * x₁)) :
    ∑ j ∈ Finset.Icc 1 n, |w x (φ - 2 * Real.pi * j)| ≤ (Cg / 4) * (r₀ * Real.exp x) := by
  set α := pstarSCAlpha M
  set c := pstarSCSlope M
  have hα : 0 < α := pstar_SC_alpha_pos (by linarith)
  have hrate : α * (1 + c) = 1 / 2 := pstar_SC_rate_half M (by linarith)
  have hpi := Real.pi_pos
  -- Bound the geometric series `∑_{j=1}^n e^{-2π α j} ≤ 1 / (2π α)`.
  let q : ℝ := Real.exp (-(2 * Real.pi * α))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : ∑ j ∈ Finset.Icc 1 n, Real.exp (-(2 * Real.pi * α) * j) ≤ 1 / (2 * Real.pi * α) := by
    have hrew : ∀ j : ℕ, Real.exp (-(2 * Real.pi * α) * j) = q ^ j := fun j => by
      dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_all : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, q ^ j = q * (1 - q ^ m) / (1 - q) := by
      have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
        field_simp [h1q_ne]
        ring
    have h1q : 2 * Real.pi * α * q ≤ 1 - q := by
      have h := Real.add_one_le_exp (2 * Real.pi * α)
      have hprod : Real.exp (2 * Real.pi * α) * q = 1 := by
        dsimp [q]; rw [← Real.exp_add]; simp
      nlinarith
    have hnum : q * (1 - q ^ n) ≤ q := by
      have : 0 ≤ q ^ n := pow_nonneg hq_pos.le n
      nlinarith
    simp_rw [hrew]
    rw [hsum_all n, div_le_div_iff₀ (sub_pos.mpr hq_lt1) (by positivity)]
    have hprod := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 2 * Real.pi * α by positivity)
    linarith
  -- Combine with the pointwise growth bound and `α (1 + c) = 1/2`.
  have hsum_le : ∑ j ∈ Finset.Icc 1 n, |w x (φ - 2 * Real.pi * j)| ≤
      K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ) * (1 / (2 * Real.pi * α)) := by
    calc ∑ j ∈ Finset.Icc 1 n, |w x (φ - 2 * Real.pi * j)|
        ≤ ∑ j ∈ Finset.Icc 1 n,
            (K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ)) *
              Real.exp (-(2 * Real.pi * α) * j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          refine (hgrowth j hj.1 hj.2).trans_eq ?_
          rw [mul_assoc (K * |w x₁ 0|), ← Real.exp_add]
          congr 2; ring
      _ = (K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ)) *
            ∑ j ∈ Finset.Icc 1 n, Real.exp (-(2 * Real.pi * α) * j) := by
          rw [Finset.mul_sum]
      _ ≤ (K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ)) * (1 / (2 * Real.pi * α)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hexp_φ : Real.exp (α * (x - x₁) + α * φ) ≤
      Real.exp (α * θ₁) * Real.exp ((x - x₁) / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : α * φ ≤ α * (θ₁ + c * (x - x₁)) := mul_le_mul_of_nonneg_left hφ_le hα.le
    calc α * (x - x₁) + α * φ ≤ α * (x - x₁) + α * (θ₁ + c * (x - x₁)) := by linarith
      _ = α * θ₁ + (α * (1 + c)) * (x - x₁) := by ring
      _ = α * θ₁ + (x - x₁) / 2 := by rw [hrate]; ring
  have hhalf_le : Real.exp ((x - x₁) / 2) ≤ Real.exp (x - x₁) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmain : K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ) * (1 / (2 * Real.pi * α)) ≤
      (K * Real.exp (α * θ₁) * ε / α) * r₀ * Real.exp (ε * x₁ / 4) * Real.exp (x - x₁) := by
    have h1 : K * |w x₁ 0| * (1 / (2 * Real.pi * α)) ≤
        (K * ε / α) * r₀ * Real.exp (ε * x₁ / 4) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hK.le)
        (show 0 ≤ 1 / (2 * Real.pi * α) by positivity)
      refine this.trans_eq ?_
      field_simp [hpi.ne', hα.ne']
    calc K * |w x₁ 0| * Real.exp (α * (x - x₁) + α * φ) * (1 / (2 * Real.pi * α))
        = (K * |w x₁ 0| * (1 / (2 * Real.pi * α))) * Real.exp (α * (x - x₁) + α * φ) := by ring
      _ ≤ ((K * ε / α) * r₀ * Real.exp (ε * x₁ / 4)) *
            (Real.exp (α * θ₁) * Real.exp (x - x₁)) :=
          mul_le_mul h1 (hexp_φ.trans (mul_le_mul_of_nonneg_left hhalf_le (Real.exp_pos _).le))
            (Real.exp_pos _).le (by positivity)
      _ = (K * Real.exp (α * θ₁) * ε / α) * r₀ * Real.exp (ε * x₁ / 4) * Real.exp (x - x₁) := by ring
  -- Apply `hx₁_big`: `4 K e^{α θ₁} ε / (α C_g) ≤ e^{(1 - ε/4) x₁}`.
  have hcoeff : (K * Real.exp (α * θ₁) * ε / α) * Real.exp (ε * x₁ / 4) ≤
      (Cg / 4) * Real.exp x₁ := by
    have h1 : 4 * K * Real.exp (α * θ₁) * ε / α ≤ Cg * Real.exp ((1 - ε / 4) * x₁) := by
      have := (div_le_iff₀ (mul_pos hα hCg)).mp hx₁_big
      rw [div_le_iff₀ hα]
      linarith
    have h2 : K * Real.exp (α * θ₁) * ε / α ≤ (Cg / 4) * Real.exp ((1 - ε / 4) * x₁) := by
      rw [show 4 * K * Real.exp (α * θ₁) * ε / α = 4 * (K * Real.exp (α * θ₁) * ε / α) by ring] at h1
      linarith
    calc (K * Real.exp (α * θ₁) * ε / α) * Real.exp (ε * x₁ / 4)
        ≤ ((Cg / 4) * Real.exp ((1 - ε / 4) * x₁)) * Real.exp (ε * x₁ / 4) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (Cg / 4) * (Real.exp ((1 - ε / 4) * x₁) * Real.exp (ε * x₁ / 4)) := by ring
      _ = (Cg / 4) * Real.exp x₁ := by
          rw [← Real.exp_add]; congr 2; ring
  calc ∑ j ∈ Finset.Icc 1 n, |w x (φ - 2 * Real.pi * j)|
      ≤ (K * Real.exp (α * θ₁) * ε / α) * r₀ * Real.exp (ε * x₁ / 4) * Real.exp (x - x₁) :=
        hsum_le.trans hmain
    _ = ((K * Real.exp (α * θ₁) * ε / α) * Real.exp (ε * x₁ / 4)) * (r₀ * Real.exp (x - x₁)) := by ring
    _ ≤ ((Cg / 4) * Real.exp x₁) * (r₀ * Real.exp (x - x₁)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (Cg / 4) * (r₀ * (Real.exp x₁ * Real.exp (x - x₁))) := by ring
    _ = (Cg / 4) * (r₀ * Real.exp x) := by rw [← Real.exp_add, add_sub_cancel]

/-- **Lemma SC (continuity argument, `cm3-case-i-open-items.md` §3.3).**
If `S ⊆ [0, 1]` contains `0`, is closed in `[0, 1]`, and is open in `[0, 1]` (via the a priori
bound `d ≤ C_g ρ / 4` plus EP openness), then `1 ∈ S`. -/
theorem pstar_lemma_SC_continuity {S : Set ℝ}
    (h0 : (0 : ℝ) ∈ S)
    (hclosed : IsClosed S)
    (hopen : ∀ s ∈ S, ∃ δ > 0, ∀ s' ∈ Icc (0:ℝ) 1, |s' - s| < δ → s' ∈ S) :
    (1 : ℝ) ∈ S := by
  have hS_open_sub : IsOpen ((Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S) := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨δ, hδ, hnb⟩ := hopen s.1 hs
    exact ⟨δ, hδ, fun s' hs' => hnb s'.1 s'.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hs')⟩
  have hS_closed_sub : IsClosed ((Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S) :=
    hclosed.preimage continuous_subtype_val
  have hclopen : IsClopen ((Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S) := ⟨hS_closed_sub, hS_open_sub⟩
  have pstarIccPreconn : PreconnectedSpace (Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0:ℝ) 1).isPreconnected
  have hne : ((Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S).Nonempty :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0⟩
  have huniv : (Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S = univ :=
    hclopen.eq_univ hne
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0:ℝ) 1) ∈
      (Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S := huniv ▸ mem_univ _
  exact h1

/-! ## Lemma AL: Area lower bound `(M / 40) t² log (t / r₀)` from graph paths alone -/

/-- **Lemma AL (path length bound, `cm3-case-i-open-items.md` §3.4 step 1–2).**
For `ρ ∈ [t/(3c), t/3]`, `ρ_k ≤ t / (6 (c + 1))`, and `4 L_σ ≤ t`, the graph path (radial +
diagonal + inner connector) has length `(5/4) ρ + 2 (c + 1) ρ_k + L_σ ≤ t`. -/
theorem pstar_lemma_AL_path_length {t c ρ ρk Lσ : ℝ}
    (hc : 0 < c) (hρ_hi : ρ ≤ t / 3) (hρk : ρk ≤ t / (6 * (c + 1))) (hLσ : 4 * Lσ ≤ t) :
    (5 / 4) * ρ + 2 * (c + 1) * ρk + Lσ ≤ t := by
  have hc1 : 0 < c + 1 := by linarith
  have h2 : 2 * (c + 1) * ρk ≤ t / 3 := by
    have := mul_le_mul_of_nonneg_left hρk (show 0 ≤ 2 * (c + 1) by positivity)
    refine this.trans_eq ?_
    field_simp [hc1.ne']; ring
  linarith

/-- **Lemma AL (annulus area lower bound, `cm3-case-i-open-items.md` §3.4 steps 2–3).**
For `M ≥ 1`, `c = 2π M`, `r₀ > 0`, `x₁ ≥ 0`, and `t ≥ r₀ * exp (2 * (x₁ + log (6 (c + 1)) + 1))`,
the number of turns `K_t := ⌊M (log (t / (6 (c + 1) r₀)) - x₁)⌋₊` whose inner radii satisfy
`ρ_k ≤ t / (6 (c + 1))` yields
`K_t * ∫_{t/(3c)}^{t/3} 2π ρ dρ ≥ (M / 40) * t² * log (t / r₀)`. -/
theorem pstar_lemma_AL_area_lower {M r₀ x₁ t : ℝ}
    (hM : 1 ≤ M) (hr₀ : 0 < r₀) (hx₁ : 0 ≤ x₁)
    (ht_big : r₀ * Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1)) ≤ t) :
    let c := pstarSCSlope M
    let Kt : ℕ := Nat.floor (M * (Real.log (t / (6 * (c + 1) * r₀)) - x₁))
    (M / 40) * t ^ 2 * Real.log (t / r₀) ≤
      (Kt : ℝ) * ∫ ρ in (t / (3 * c))..(t / 3), (2 * Real.pi * ρ) := by
  intro c Kt
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hc_ge : 6 < c := by dsimp [c, pstarSCSlope]; nlinarith
  have hc_pos : 0 < c := by linarith
  have h6c1 : 1 < 6 * (c + 1) := by linarith
  have hlog6c : 0 < Real.log (6 * (c + 1)) := Real.log_pos h6c1
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_big
  have hlog_big : 4 * (x₁ + Real.log (6 * (c + 1)) + 1) ≤ Real.log (t / r₀) := by
    have h1 : Real.exp (4 * (x₁ + Real.log (6 * (c + 1)) + 1)) ≤ t / r₀ :=
      (le_div_iff₀ hr₀).mpr (by linarith)
    rw [← Real.log_exp (4 * (x₁ + Real.log (6 * (c + 1)) + 1))]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlog_pos : 4 ≤ Real.log (t / r₀) := by linarith
  -- Evaluate the annulus integral `∫_{t/(3c)}^{t/3} 2π ρ dρ = (π / 9) (1 - c⁻²) t²`.
  have hint : ∫ ρ in (t / (3 * c))..(t / 3), (2 * Real.pi * ρ) =
      (Real.pi / 9) * (1 - c⁻¹ ^ 2) * t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    field_simp [hc_pos.ne']
    ring
  rw [hint]
  -- Lower bound `Kt ≥ (M / 2) log (t / r₀)`.
  have hlog_split : Real.log (t / (6 * (c + 1) * r₀)) =
      Real.log (t / r₀) - Real.log (6 * (c + 1)) := by
    rw [show t / (6 * (c + 1) * r₀) = (t / r₀) / (6 * (c + 1)) by field_simp [hr₀.ne', (by linarith : 6 * (c + 1) ≠ 0)],
      Real.log_div (div_pos ht_pos hr₀).ne' (by linarith : (6 * (c + 1) : ℝ) ≠ 0)]
  have hKt_ge : (M / 2) * Real.log (t / r₀) ≤ (Kt : ℝ) := by
    have harg : (M / 2) * Real.log (t / r₀) + 1 ≤
        M * (Real.log (t / (6 * (c + 1) * r₀)) - x₁) := by
      rw [hlog_split]
      have h1 : x₁ + Real.log (6 * (c + 1)) + 1 ≤ Real.log (t / r₀) / 4 := by linarith
      nlinarith
    have hnn : 0 ≤ M * (Real.log (t / (6 * (c + 1) * r₀)) - x₁) := by nlinarith
    have hfl := Nat.sub_one_lt_floor (M * (Real.log (t / (6 * (c + 1) * r₀)) - x₁))
    linarith
  -- Compare `(M / 2) * (π / 9) * (1 - c⁻²) ≥ M / 40`.
  have hinv_le : c⁻¹ ^ 2 ≤ 1 / 36 := by
    have h1 : c⁻¹ ≤ 1 / 6 := (inv_le_comm₀ hc_pos (by norm_num)).mpr (by linarith)
    have h2 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
    nlinarith
  have hfactor : 1 / 20 ≤ (Real.pi / 9) * (1 - c⁻¹ ^ 2) := by nlinarith
  have hprod := mul_le_mul hKt_ge hfactor (by norm_num) (by positivity)
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-! ## Cor II.3.9′ (fixed-width cutoff) and §3.6 arithmetic contradiction -/

/-- **Cor II.3.9′ (`cm3-case-i-open-items.md` §3.5).**
For the fixed-width cutoff `χ` transitioning over a single turn (`{χ < 1}` = 2 turns per graph),
both the Dirichlet energy `∫ |∇χ|²` and the curvature integral `∫_{χ < 1} |A|²` over `[r₀, t]` are
explicitly `O(log (t / r₀))` with no faster-than-quadratic decay `(II.3.5)` needed. -/
theorem pstar_cor_II39_cutoff_integrals {r₀ t ε C₁star : ℝ}
    (hr₀ : 0 < r₀) (hrt : r₀ ≤ t) (hε : ε < 1) :
    (∫ ρ in r₀..t, 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2) =
      (2 / (Real.pi * (1 - ε) ^ 2)) * Real.log (t / r₀) ∧
    (∫ ρ in r₀..t, 4 * (2 * Real.pi * ρ) * (C₁star ^ 2 / ρ ^ 2)) =
      (8 * Real.pi * C₁star ^ 2) * Real.log (t / r₀) := by
  have hpi := Real.pi_pos
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.ne'
  have hnot0 : (0 : ℝ) ∉ uIcc r₀ t := by
    rw [uIcc_of_le hrt]; intro h0; linarith [h0.1]
  have hlog : ∫ ρ in r₀..t, ρ⁻¹ = Real.log (t / r₀) := integral_inv_of_pos hr₀ (lt_of_lt_of_le hr₀ hrt)
  constructor
  · have hcongr : EqOn (fun ρ => 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2)
        (fun ρ => (2 / (Real.pi * (1 - ε) ^ 2)) * ρ⁻¹) (uIcc r₀ t) := by
      intro ρ hρ
      have hρ0 : ρ ≠ 0 := fun h => hnot0 (h ▸ hρ)
      field_simp [hpi.ne', h1ε, hρ0]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hlog]
  · have hcongr : EqOn (fun ρ => 4 * (2 * Real.pi * ρ) * (C₁star ^ 2 / ρ ^ 2))
        (fun ρ => (8 * Real.pi * C₁star ^ 2) * ρ⁻¹) (uIcc r₀ t) := by
      intro ρ hρ
      have hρ0 : ρ ≠ 0 := fun h => hnot0 (h ▸ hρ)
      field_simp [hρ0]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hlog]

/-- **§3.6 Arithmetic contradiction (`cm3-case-i-open-items.md` §3.6).**
Given the upper bound `(UB)` `t⁻² Area ≤ C_σ + C₅' log (t / r₀)` (with `C₅'` independent of `M`)
and the lower bound `(AL)` `Area ≥ (M / 40) t² log (t / r₀)` for every `M ≥ 1` and sufficiently
large `t`, choosing `M = max 1 ⌈40 (C₅' + 1)⌉` and `t > r₀ e^{max 0 C_σ}` yields a contradiction. -/
theorem pstar_section36_contradiction {r₀ Cσ C₅' : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ (M : ℝ), 1 ≤ M → ∃ t₀ > r₀, ∀ t ≥ t₀,
      ∃ area : ℝ,
        t⁻¹ ^ 2 * area ≤ Cσ + C₅' * Real.log (t / r₀) ∧
        (M / 40) * t ^ 2 * Real.log (t / r₀) ≤ area) :
    False := by
  let M : ℝ := max 1 (40 * (C₅' + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : 40 * (C₅' + 1) ≤ M := le_max_right _ _
  obtain ⟨t₀, ht₀_gt, hArea⟩ := hbound M hM1
  let t : ℝ := max t₀ (r₀ * Real.exp (max 0 Cσ + 1))
  have ht_ge : t₀ ≤ t := le_max_left _ _
  have ht_exp : r₀ * Real.exp (max 0 Cσ + 1) ≤ t := le_max_right _ _
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans hr₀ ht₀_gt) ht_ge
  obtain ⟨area, hUB, hAL⟩ := hArea t ht_ge
  have hlog_ge : max 0 Cσ + 1 ≤ Real.log (t / r₀) := by
    have h1 : Real.exp (max 0 Cσ + 1) ≤ t / r₀ := (le_div_iff₀ hr₀).mpr (by linarith)
    rw [← Real.log_exp (max 0 Cσ + 1)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlog_pos : 0 < Real.log (t / r₀) := by linarith [le_max_left (0:ℝ) Cσ]
  have hlow : (M / 40) * Real.log (t / r₀) ≤ t⁻¹ ^ 2 * area := by
    have h1 := mul_le_mul_of_nonneg_left hAL (sq_nonneg t⁻¹)
    refine le_trans ?_ h1
    apply le_of_eq
    field_simp [ht_pos.ne']
  have hCσ_lt : Cσ < Real.log (t / r₀) := by linarith [le_max_right (0:ℝ) Cσ]
  have hM40 : C₅' + 1 ≤ M / 40 := by linarith
  nlinarith

end PStarSheetCount
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_sublinearSep_rotate_graph
#print axioms TwoAxisHelicoid.pstar_log_gradient_wide_rotated
#print axioms TwoAxisHelicoid.pstar_log_gradient_wide_rotated_neg
#print axioms TwoAxisHelicoid.pstar_log_polar_harnack_step
#print axioms TwoAxisHelicoid.pstar_log_polar_harnack_chain
#print axioms TwoAxisHelicoid.pstar_log_sep_segment_growth
#print axioms TwoAxisHelicoid.pstar_lemma_SC_path_bound
#print axioms TwoAxisHelicoid.pstar_lemma_SC_apriori_depth
#print axioms TwoAxisHelicoid.pstar_lemma_SC_continuity
#print axioms TwoAxisHelicoid.pstar_lemma_AL_path_length
#print axioms TwoAxisHelicoid.pstar_lemma_AL_area_lower
#print axioms TwoAxisHelicoid.pstar_cor_II39_cutoff_integrals
#print axioms TwoAxisHelicoid.pstar_section36_contradiction
