import TwoAxisHelicoid.PStarSheetCount
import TwoAxisHelicoid.PStarSurfaceInterleaved

/-!
# Surface Bridge Module 4B-2a: Small-Ball Log-Polar Harnack & Uniform SC A Priori Depth

Provides the purely planar/analytic building blocks for `PStarSurfaceSheetCount`:
1. `pstar_log_polar_harnack_step_small` & `pstar_log_polar_harnack_chain_small`:
   scale-invariant log-polar boundary-layer Harnack on balls of arbitrary radius `0 < δ ≤ 1`.
2. `pstarSCDepthFactor`, `pstarSCDepthFactor_pos`, and `pstar_sc_apriori_depth_step`:
   uniform a priori depth sum `∑_{j=1}^{k_φ} (-w(x, φ - 2π j)) ≤ C_sc * B_uts * e^x` on every
   height-capped convex trapezoid `T_k`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSCDepth

open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology

/-! ## 1. Scale-Invariant Small-Ball Log-Polar Harnack (`0 < δ ≤ 1`) -/

private theorem pstar_log_branch_small_ball {a w : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : w ∈ ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2)) :
    logarithmicGraphBranch a w ∈ ball a δ ∧
      AnalyticAt ℂ (logarithmicGraphBranch a) w ∧
      Complex.exp (logarithmicGraphBranch a w) = Complex.exp a + w := by
  have hepos : 0 < ‖Complex.exp a‖ := norm_pos_iff.mpr (Complex.exp_ne_zero a)
  have hsmall : ‖w / Complex.exp a‖ < δ / 2 := by
    rw [norm_div, div_lt_iff₀ hepos]
    have h := mem_ball_zero_iff.mp hw
    linarith only [h, show δ / 2 * ‖Complex.exp a‖ = δ * ‖Complex.exp a‖ / 2 by ring]
  have hhalf : ‖w / Complex.exp a‖ ≤ 1 / 2 := by linarith only [hsmall, hδ1]
  have hslit : 1 + w / Complex.exp a ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by linarith only [hhalf])
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    change ‖(a + Complex.log (1 + w / Complex.exp a)) - a‖ < δ
    rw [add_sub_cancel_left]
    exact (norm_log_one_add_half_le_self hhalf).trans_lt (by linarith only [hsmall, hδ0])
  · exact analyticAt_const.add ((analyticAt_const.add analyticAt_id.div_const).clog hslit)
  · rw [logarithmicGraphBranch, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
    field_simp [Complex.exp_ne_zero a]

private theorem pstar_cartesian_branch_small {u : ℂ → ℝ} {a : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (smooth : ∀ z ∈ ball a δ, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a δ, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    let s := logarithmicGraphBranch a
    let v := u ∘ s
    let c : Fin 3 → ℝ := ![(Complex.exp a).re, (Complex.exp a).im, 0]
    ∀ w ∈ ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2), ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
      logarithmicGraph u (s w) = c + euclideanGraph v w := by
  intro s v c w hw
  have branch := pstar_log_branch_small_ball hδ0 hδ1 hw
  have ss : ContDiffAt ℝ ∞ s w := branch.2.1.contDiffAt.restrict_scalars ℝ
  have sv : ContDiffAt ℝ ∞ v w := (smooth _ branch.1).comp w ss
  have equality (t : ℂ) (ht : t ∈ ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2)) :
      logarithmicGraph u (s t) = c + euclideanGraph v t := by
    have e := (pstar_log_branch_small_ball hδ0 hδ1 ht).2.2
    ext j; fin_cases j <;>
      simp [logarithmicGraph, euclideanGraph, c, v, Function.comp_apply, s, e, Complex.add_re, Complex.add_im]
  have germ : euclideanGraph v =ᶠ[𝓝 w] (fun t => logarithmicGraph u (s t) - c) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    rw [equality t ht]; abel
  have composed : coordinateMeanCurvature (logarithmicGraph u ∘ s) w = 0 :=
    minimal_surface_reparametrization ((logarithmicGraph_contDiffAt (smooth _ branch.1)).of_le (by norm_num))
      (ss.of_le (by norm_num)) (minimal _ branch.1)
  have translated : coordinateMeanCurvature (fun t => logarithmicGraph u (s t) - c) w = 0 := by
    simpa only [one_smul, Function.comp_apply] using
      coordinate_minimal_dilation_translation (a := 1) one_ne_zero c composed
  refine ⟨sv, (euclideanGraph_zero_mean_curvature_iff (sv.of_le (by norm_num))).mp ?_, equality w hw⟩
  rw [coordinateMeanCurvature_congr germ]; exact translated

/-- **Small-ball log-polar Harnack step (`0 < δ ≤ 1`):**
if `u` is a `SublinearSepMinimalGraph` on `ball a δ ∪ ball (a + 2πi) δ` with `w < 0` on `ball a δ`,
then for every `z` with `‖z - a‖ ≤ δ / 8`, `-w(z) ≤ C_H (-w(a))`. -/
theorem pstar_log_polar_harnack_step_small {u : ℂ → ℝ} {a z : ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (graph : SublinearSepMinimalGraph u (ball a δ ∪ ball (a + logarithmicGraphStep) δ))
    (hneg : ∀ y ∈ ball a δ, sublinearSepSeparation u y < 0)
    (hclose : ‖z - a‖ ≤ δ / 8) :
    -sublinearSepSeparation u z ≤
      minimalGraphSeparationHarnackConstant * (-sublinearSepSeparation u a) := by
  let u' : ℂ → ℝ := fun y => -u y
  have graph' : SublinearSepMinimalGraph u' (ball a δ ∪ ball (a + logarithmicGraphStep) δ) :=
    uts_mg_flip_graph graph
  have hpos' : ∀ y ∈ ball a δ, 0 < sublinearSepSeparation u' y := fun y hy => by
    rw [uts_mg_flip_separation]; linarith only [hneg y hy]
  have epos : 0 < ‖Complex.exp a‖ := norm_pos_iff.mpr (Complex.exp_ne_zero a)
  have hdata₁ := pstar_cartesian_branch_small (a := a) hδ0 hδ1
    (fun y hy => graph'.smooth y (Or.inl hy)) (fun y hy => graph'.minimal y (Or.inl hy))
  have hdata₂ := pstar_cartesian_branch_small (a := a + logarithmicGraphStep) hδ0 hδ1
    (fun y hy => graph'.smooth y (Or.inr hy)) (fun y hy => graph'.minimal y (Or.inr hy))
  have hballStep : ∀ x ∈ ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2),
      x ∈ ball (0 : ℂ) (δ * ‖Complex.exp (a + logarithmicGraphStep)‖ / 2) := fun x hx => by
    rwa [logarithmicGraph_horizontal_period]
  have hsubHalf : ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2) ⊆ ball (0 : ℂ) (‖Complex.exp a‖ / 2) :=
    ball_subset_ball (by nlinarith only [hδ1, epos])
  let v₁ : ℂ → ℝ := fun x => u' (logarithmicGraphBranch a x)
  let v₂ : ℂ → ℝ := fun x => u' (logarithmicGraphBranch (a + logarithmicGraphStep) x)
  have hsep : ∀ x, v₂ x - v₁ x = sublinearSepSeparation u' (logarithmicGraphBranch a x) := fun x => by
    simp only [v₁, v₂, sublinearSepSeparation, sublinear_sep_branch_step]
  let r : ℝ := δ * ‖Complex.exp a‖ / 3
  have hr_pos : 0 < r := by positivity
  have hr_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) (δ * ‖Complex.exp a‖ / 2) :=
    closedBall_subset_ball (by dsimp only [r]; nlinarith only [hδ0, epos])
  let w : ℂ := Complex.exp z - Complex.exp a
  have hw_half : w ∈ ball (0 : ℂ) (r / 2) := by
    rw [mem_ball_zero_iff]
    have hfac : w = Complex.exp a * (Complex.exp (z - a) - 1) := by
      dsimp only [w]; rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hle18 : ‖z - a‖ ≤ 1 / 8 := by linarith only [hclose, hδ1]
    have hexp_le : Real.exp ‖z - a‖ ≤ 8 / 7 := by
      have h1 : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
        rw [show (8 / 7 : ℝ) = (1 - 1 / 8)⁻¹ by norm_num]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 8) h1
        rwa [← Real.exp_neg, neg_neg] at this
      exact (Real.exp_le_exp.mpr hle18).trans h2
    have hnorm_w : ‖w‖ ≤ ‖Complex.exp a‖ * (δ / 7) := by
      rw [hfac, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ epos.le
      calc ‖Complex.exp (z - a) - 1‖ ≤ ‖z - a‖ * Real.exp ‖z - a‖ := pstar_norm_exp_sub_one_le (z - a)
        _ ≤ (δ / 8) * (8 / 7) := mul_le_mul hclose hexp_le (Real.exp_pos _).le (by positivity)
        _ = δ / 7 := by ring
    dsimp only [r]; nlinarith only [hnorm_w, hδ0, epos]
  have hbranch_w : logarithmicGraphBranch a w = z := by
    unfold logarithmicGraphBranch
    have h1 : 1 + w / Complex.exp a = Complex.exp (z - a) := by
      dsimp only [w]; rw [sub_div, div_self (Complex.exp_ne_zero a), add_sub_cancel, ← Complex.exp_sub]
    rw [h1, Complex.log_exp]
    · ring
    · have him : |(z - a).im| ≤ 1 / 8 := (Complex.abs_im_le_norm (z - a)).trans (by linarith only [hclose, hδ1])
      linarith only [(abs_le.mp him).1, Real.pi_gt_three]
    · have him : |(z - a).im| ≤ 1 / 8 := (Complex.abs_im_le_norm (z - a)).trans (by linarith only [hclose, hδ1])
      linarith only [(abs_le.mp him).2, Real.pi_gt_three]
  have hharn := minimal_graph_separation_harnack (u₁ := v₁) (u₂ := v₂) isOpen_ball hr_pos hr_sub
    (fun x hx => (hdata₁ x hx).1.of_le (by norm_num))
    (fun x hx => (hdata₂ x (hballStep x hx)).1.of_le (by norm_num))
    (fun x hx => (hdata₁ x hx).2.1)
    (fun x hx => (hdata₂ x (hballStep x hx)).2.1)
    (fun x hx => sublinear_sep_branch_slope graph' (hsubHalf hx)
      (Or.inl (pstar_log_branch_small_ball hδ0 hδ1 hx).1))
    (fun x hx => sublinear_sep_branch_slope graph'
      (ball_subset_ball (by rw [logarithmicGraph_horizontal_period]; nlinarith only [hδ1, epos]) (hballStep x hx))
      (Or.inr (pstar_log_branch_small_ball hδ0 hδ1 (hballStep x hx)).1))
    (fun x hx => by
      have hx2 := hr_sub (ball_subset_closedBall hx)
      have := hpos' _ (pstar_log_branch_small_ball hδ0 hδ1 hx2).1
      rw [← hsep x] at this; linarith only [this])
    hw_half (mem_ball_self (half_pos hr_pos))
  rw [hsep w, hsep 0, hbranch_w, logarithmicGraphBranch_center] at hharn
  simpa only [u', uts_mg_flip_separation] using hharn

/-- **Small-ball log-polar Harnack chain (`0 < δ ≤ 1`):**
iterates `pstar_log_polar_harnack_step_small` in `k` steps of length `≤ δ / 8`. -/
theorem pstar_log_polar_harnack_chain_small {u : ℂ → ℝ} {a b : ℂ} {δ : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant)
    (hstep_len : ‖b - a‖ ≤ (k : ℝ) * (δ / 8))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      let c := a + (t : ℂ) * (b - a)
      SublinearSepMinimalGraph u (ball c δ ∪ ball (c + logarithmicGraphStep) δ) ∧
      ∀ y ∈ ball c δ, sublinearSepSeparation u y < 0) :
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
        have ht : (n : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hn_le)⟩
        have hstep_dist : ‖p (n + 1) - p n‖ ≤ δ / 8 := by
          have hdiff : p (n + 1) - p n = (((1 / k : ℝ) : ℂ) * (b - a)) := by
            dsimp only [p]; push_cast; field_simp [hk_pos.ne']; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (1 / (k : ℝ)) * ‖b - a‖ ≤ (1 / (k : ℝ)) * ((k : ℝ) * (δ / 8)) :=
                mul_le_mul_of_nonneg_left hstep_len (by positivity)
            _ = δ / 8 := by field_simp [hk_pos.ne']
        have h1 := pstar_log_polar_harnack_step_small hδ0 hδ1 (hseg _ ht).1 (hseg _ ht).2 hstep_dist
        have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := lt_of_lt_of_le zero_lt_one hCH1
        calc -sublinearSepSeparation u (p (n + 1))
            ≤ minimalGraphSeparationHarnackConstant * (-sublinearSepSeparation u (p n)) := h1
          _ ≤ minimalGraphSeparationHarnackConstant *
                (minimalGraphSeparationHarnackConstant ^ n * (-sublinearSepSeparation u a)) :=
              mul_le_mul_of_nonneg_left (ih hn_le) hCH_pos.le
          _ = minimalGraphSeparationHarnackConstant ^ (n + 1) * (-sublinearSepSeparation u a) := by
              rw [pow_succ']; ring
    have hpk : p k = b := by dsimp only [p]; rw [div_self hk_pos.ne']; simp
    simpa only [hpk] using hind k le_rfl

/-! ## 2. Topological Seam-Ball Containment `ℬ̄_{ρ_b}(p) ⊆ oh.SigmaMinus ∪ oh.Ehat` -/

/-! ## 4. Uniform A Priori Depth Bound on Any Height-Capped Trapezoid `T_k` -/

/-- Explicit a priori depth factor `pstarSCDepthFactor M_sh N_α δ_h` depending ONLY on `(M_sh, N_α, δ_h)`
(completely independent of `h_cap`, `x_0`, `x_right`, `t`, `s`). -/
def pstarSCDepthFactor (M_sh N_α δ_h : ℝ) : ℝ :=
  let c := pstarSCSlope M_sh
  let α := pstarSCAlpha M_sh
  let φ_bot := Real.pi * N_α + 4 * Real.pi
  let Δ_top := c * (N_α + 1) + Real.pi * N_α + 4 * Real.pi
  let H_sm := 2 * φ_bot + Δ_top + c * (N_α + 2) + 8 * Real.pi
  let K_sm := Nat.ceil ((H_sm + 4 * Real.pi) / (δ_h / 8)) + 1
  let L_1 := (φ_bot + Δ_top) / c + (φ_bot + 3 * Real.pi)
  let L_2 := (N_α + 2) + (c * (N_α + 2) + Δ_top + Real.pi * N_α + 4 * Real.pi)
  let K_1 := Nat.ceil (L_1 / (δ_h / 8)) + 1
  let K_2 := Nat.ceil (L_2 / (δ_h / 8)) + 1
  (H_sm + 8) * minimalGraphSeparationHarnackConstant ^ K_sm +
    minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) / (2 * Real.pi * α)

theorem pstarSCDepthFactor_pos {M_sh N_α δ_h : ℝ} (hM : 1 ≤ M_sh) (hNα : 10 < N_α) :
    0 < pstarSCDepthFactor M_sh N_α δ_h := by
  unfold pstarSCDepthFactor
  have hα := pstar_SC_alpha_pos (by linarith only [hM])
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le
  have hc : 0 < pstarSCSlope M_sh := by unfold pstarSCSlope; positivity [Real.pi_pos]
  have hpi := Real.pi_pos
  have hH : 0 < 2 * (Real.pi * N_α + 4 * Real.pi) +
      (pstarSCSlope M_sh * (N_α + 1) + Real.pi * N_α + 4 * Real.pi) +
      pstarSCSlope M_sh * (N_α + 2) + 8 * Real.pi := by positivity
  positivity

/-- **Uniform A Priori Depth Bound on Any Height-Capped Trapezoid `T_next`:**
splits the telescoping sum `∑_{j=1}^{k_φ} (-w(x, φ - 2π j))` into:
- low sheets (`φ - 2π j ≤ H_sm`): bounded via pure vertical small-ball Harnack from `(x, -3π)`,
- high sheets (`φ - 2π j > H_sm`): bounded via 4-piece path from `(x_0, -3π)` using
  `pstar_log_gradient_wide_rotated_neg` + geometric series `∑ e^{-2π α j} ≤ 1 / (2π α)`. -/
theorem pstar_sc_apriori_depth_step
    {M_sh N_α δ_h x_0 x_right h_cap B_uts : ℝ} {N : ℕ} {u : ℂ → ℝ} {U : Set ℂ}
    (hM : 1 ≤ M_sh) (hNα : 10 < N_α) (hδ0 : 0 < δ_h) (hδ1 : δ_h ≤ 1)
    (hN_ge : 4 ≤ N) (hB_nn : 0 ≤ B_uts)
    (hrot : ∀ (x₀ φ₀ : ℝ),
      SublinearSepMinimalGraph u
        {z : ℂ | |z.re - x₀| < N_α + 1 ∧ |z.im - φ₀| < Real.pi * N_α + 2 * Real.pi + 1} →
      (∀ z : ℂ, |z.re - x₀| < N_α → |z.im - φ₀| < Real.pi * N_α → sublinearSepSeparation u z < 0) →
      sublinearSepGradSq (fun y => Real.log (-sublinearSepSeparation u y)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) ≤
        (pstarSCAlpha M_sh) ^ 2)
    (hmg : SublinearSepMinimalGraph u U)
    (hneg_all : ∀ z ∈ U, z + logarithmicGraphStep ∈ U → sublinearSepSeparation u z < 0)
    (hT_ball : ∀ z : ℂ, x_0 ≤ z.re → z.re ≤ x_right → -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im →
      z.im ≤ h_cap → z.im ≤ pstarSCSlope M_sh * (z.re - x_0) → ball z δ_h ⊆ U)
    (huts_base : ∀ x ∈ Icc x_0 x_right,
      -sublinearSepSeparation u ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤ B_uts * Real.exp x)
    {w : ℂ} (hw_re_lo : x_0 ≤ w.re) (hw_re_hi : w.re ≤ x_right)
    (hw_im_lo : -(Real.pi / 2) ≤ w.im) (hw_im_cap : w.im ≤ h_cap)
    (hw_im_sl : w.im ≤ pstarSCSlope M_sh * (w.re - x_0))
    {k_φ : ℕ} (hk_lo : -(4 * Real.pi) ≤ w.im - (k_φ : ℝ) * (2 * Real.pi)) :
    ∑ j ∈ Finset.Icc 1 k_φ,
        (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) ≤
      pstarSCDepthFactor M_sh N_α δ_h * B_uts * Real.exp w.re := by
  set c := pstarSCSlope M_sh
  set α := pstarSCAlpha M_sh
  set φ_bot := Real.pi * N_α + 4 * Real.pi
  set Δ_top := c * (N_α + 1) + Real.pi * N_α + 4 * Real.pi
  set H_sm := 2 * φ_bot + Δ_top + c * (N_α + 2) + 8 * Real.pi
  set K_sm := Nat.ceil ((H_sm + 4 * Real.pi) / (δ_h / 8)) + 1
  set L_1 := (φ_bot + Δ_top) / c + (φ_bot + 3 * Real.pi)
  set L_2 := (N_α + 2) + (c * (N_α + 2) + Δ_top + Real.pi * N_α + 4 * Real.pi)
  set K_1 := Nat.ceil (L_1 / (δ_h / 8)) + 1
  set K_2 := Nat.ceil (L_2 / (δ_h / 8)) + 1
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hα_pos : 0 < α := pstar_SC_alpha_pos (by linarith only [hM])
  have hc_ge6 : 6 < c := by dsimp only [c, pstarSCSlope]; nlinarith only [hM, hpi3]
  have hc_pos : 0 < c := by linarith only [hc_ge6]
  have hrate : α * (1 + c) = 1 / 2 := pstar_SC_rate_half M_sh (by linarith only [hM])
  have hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := lt_of_lt_of_le zero_lt_one hCH1
  have hN_low : -(2 * Real.pi * (N : ℝ) - 2) ≤ -(4 * Real.pi) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    nlinarith only [h4, hpi3]
  -- Helper: any point `z` in `T_next` with `z + 2πi ∈ T_next` satisfies small-ball Harnack hypotheses.
  have hT_harn : ∀ z : ℂ, x_0 ≤ z.re → z.re ≤ x_right → -(4 * Real.pi) ≤ z.im →
      z.im + 2 * Real.pi ≤ h_cap → z.im + 2 * Real.pi ≤ c * (z.re - x_0) →
      SublinearSepMinimalGraph u (ball z δ_h ∪ ball (z + logarithmicGraphStep) δ_h) ∧
      ∀ y ∈ ball z δ_h, sublinearSepSeparation u y < 0 := by
    intro z hzl hzr hzim hzc hzs
    have hb1 : ball z δ_h ⊆ U := hT_ball z hzl hzr (by linarith only [hN_low, hzim])
      (by linarith only [hzc, hpi]) (by linarith only [hzs, hpi])
    have hb2 : ball (z + logarithmicGraphStep) δ_h ⊆ U := hT_ball (z + logarithmicGraphStep)
      (by simp [logarithmicGraphStep]; exact hzl) (by simp [logarithmicGraphStep]; exact hzr)
      (by simp [logarithmicGraphStep]; linarith only [hN_low, hzim, hpi])
      (by simp [logarithmicGraphStep]; exact hzc) (by simp [logarithmicGraphStep]; exact hzs)
    refine ⟨⟨fun y hy => hmg.smooth y (union_subset hb1 hb2 hy),
             fun y hy => hmg.minimal y (union_subset hb1 hb2 hy),
             fun y hy => hmg.gradient y (union_subset hb1 hb2 hy)⟩, fun y hy => ?_⟩
    have hy2 : y + logarithmicGraphStep ∈ ball (z + logarithmicGraphStep) δ_h := by
      simpa [mem_ball, dist_eq_norm] using mem_ball.mp hy
    exact hneg_all y (hb1 hy) (hb2 hy2)
  -- Helper: convexity of the pair condition `(z ∈ T_next ∧ z + 2πi ∈ T_next)` along segments!
  have hseg_harn : ∀ (a b : ℂ),
      (x_0 ≤ a.re ∧ a.re ≤ x_right ∧ -(4 * Real.pi) ≤ a.im ∧ a.im + 2 * Real.pi ≤ h_cap ∧
        a.im + 2 * Real.pi ≤ c * (a.re - x_0)) →
      (x_0 ≤ b.re ∧ b.re ≤ x_right ∧ -(4 * Real.pi) ≤ b.im ∧ b.im + 2 * Real.pi ≤ h_cap ∧
        b.im + 2 * Real.pi ≤ c * (b.re - x_0)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let p := a + (t : ℂ) * (b - a)
        SublinearSepMinimalGraph u (ball p δ_h ∪ ball (p + logarithmicGraphStep) δ_h) ∧
        ∀ y ∈ ball p δ_h, sublinearSepSeparation u y < 0 := by
    intro a b ha hb t ht
    have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
    have hre : (a + (t : ℂ) * (b - a)).re = (1 - t) * a.re + t * b.re := by simp; ring
    have him : (a + (t : ℂ) * (b - a)).im = (1 - t) * a.im + t * b.im := by simp; ring
    refine hT_harn _ ?_ ?_ ?_ ?_ ?_
    · rw [hre]; nlinarith only [ha.1, hb.1, ht.1, h1t]
    · rw [hre]; nlinarith only [ha.2.1, hb.2.1, ht.1, h1t]
    · rw [him]; nlinarith only [ha.2.2.1, hb.2.2.1, ht.1, h1t]
    · rw [him]; nlinarith only [ha.2.2.2.1, hb.2.2.2.1, ht.1, h1t]
    · rw [hre, him]; nlinarith only [ha.2.2.2.2, hb.2.2.2.2, ht.1, h1t]
  -- Split `Finset.Icc 1 k_φ` into low sheets (`ψ ≤ H_sm`) and high sheets (`H_sm < ψ`)!
  let lowSet : Finset ℕ := (Finset.Icc 1 k_φ).filter (fun j => w.im - (j : ℝ) * (2 * Real.pi) ≤ H_sm)
  let highSet : Finset ℕ := (Finset.Icc 1 k_φ).filter (fun j => H_sm < w.im - (j : ℝ) * (2 * Real.pi))
  have hsplit : ∑ j ∈ Finset.Icc 1 k_φ,
        (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) =
      (∑ j ∈ lowSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))) +
      (∑ j ∈ highSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))) := by
    have hfilt := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k_φ)
      (fun j => w.im - (j : ℝ) * (2 * Real.pi) ≤ H_sm)
      (fun j => -sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))
    have hnot : (Finset.Icc 1 k_φ).filter (fun j : ℕ => ¬(w.im - (j : ℝ) * (2 * Real.pi) ≤ H_sm)) = highSet := by
      ext j; simp only [Finset.mem_filter, highSet, not_le]
    rw [hnot] at hfilt; exact hfilt.symm
  -- Part A: Low sheets (`ψ ≤ H_sm`) — vertical small-ball Harnack from `(w.re, -3π)`!
  have hlow_term : ∀ j ∈ lowSet,
      -sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep) ≤
        minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    set z_j : ℂ := w - ((j : ℝ) : ℂ) * logarithmicGraphStep
    set z_0 : ℂ := (w.re : ℂ) + (-(3 * Real.pi) : ℂ) * I
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1.1
    have hjk : (j : ℝ) ≤ (k_φ : ℝ) := by exact_mod_cast hj.1.2
    have hzj_re : z_j.re = w.re := by simp [z_j, logarithmicGraphStep]
    have hzj_im : z_j.im = w.im - (j : ℝ) * (2 * Real.pi) := by simp [z_j, logarithmicGraphStep]
    have hdist : ‖z_j - z_0‖ ≤ (K_sm : ℝ) * (δ_h / 8) := by
      have hdiff : z_j - z_0 = ((z_j.im + 3 * Real.pi : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [z_0, hzj_re]
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have habs : |z_j.im + 3 * Real.pi| ≤ H_sm + 4 * Real.pi := abs_le.mpr
        ⟨by nlinarith only [hzj_im, hk_lo, hjk, hpi, show (0 : ℝ) < H_sm by positivity],
         by linarith only [hzj_im, hj.2, hpi]⟩
      have hceil : (H_sm + 4 * Real.pi) / (δ_h / 8) ≤ (K_sm : ℝ) := by
        have h1 := Nat.le_ceil ((H_sm + 4 * Real.pi) / (δ_h / 8))
        dsimp only [K_sm]; push_cast; linarith only [h1]
      have h2 := (div_le_iff₀ (by positivity : 0 < δ_h / 8)).mp hceil
      linarith only [habs, h2]
    have hchain := pstar_log_polar_harnack_chain_small hδ0 hδ1 hCH1 hdist
      (hseg_harn z_0 z_j
        ⟨by simp [z_0]; exact hw_re_lo, by simp [z_0]; exact hw_re_hi,
         by simp [z_0]; linarith only [hpi],
         by simp [z_0]; linarith only [hw_im_lo, hw_im_cap, hpi],
         by simp [z_0]; have : 0 ≤ c * (w.re - x_0) := mul_nonneg hc_pos.le (by linarith only [hw_re_lo]); linarith only [this, hpi]⟩
        ⟨by rw [hzj_re]; exact hw_re_lo, by rw [hzj_re]; exact hw_re_hi,
         by nlinarith only [hzj_im, hk_lo, hjk, hpi],
         by nlinarith only [hzj_im, hj1, hw_im_cap, hpi],
         by rw [hzj_re]; nlinarith only [hzj_im, hj1, hw_im_sl, hpi]⟩)
    have hbase := huts_base w.re ⟨hw_re_lo, hw_re_hi⟩
    have hmul := mul_le_mul_of_nonneg_left hbase (pow_nonneg hCH_pos.le K_sm)
    linarith only [hchain, hmul, show minimalGraphSeparationHarnackConstant ^ K_sm * (B_uts * Real.exp w.re) =
      minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re by ring]
  have hlow_card : (lowSet.card : ℝ) ≤ H_sm + 8 := by
    by_cases hne : lowSet.Nonempty
    · obtain ⟨j_min, hj_min_mem, hj_min_le⟩ := lowSet.exists_min_image id hne
      obtain ⟨j_max, hj_max_mem, hj_max_ge⟩ := lowSet.exists_max_image id hne
      have hsub : lowSet ⊆ Finset.Icc j_min j_max := fun j hj =>
        Finset.mem_Icc.mpr ⟨hj_min_le j hj, hj_max_ge j hj⟩
      have hle_j : j_min ≤ j_max := hj_min_le j_max hj_max_mem
      have hcard_le : lowSet.card ≤ j_max - j_min + 1 :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hdiff_nat : ((j_max - j_min : ℕ) : ℝ) = (j_max : ℝ) - (j_min : ℝ) := Nat.cast_sub hle_j
      have hmin_hi : w.im - (j_min : ℝ) * (2 * Real.pi) ≤ H_sm := (Finset.mem_filter.mp hj_min_mem).2
      have hmax_k : (j_max : ℝ) ≤ (k_φ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_max_mem).1).2
      have hmax_lo : -(4 * Real.pi) ≤ w.im - (j_max : ℝ) * (2 * Real.pi) := by nlinarith only [hk_lo, hmax_k, hpi]
      have hgap : ((j_max : ℝ) - (j_min : ℝ)) * (2 * Real.pi) ≤ H_sm + 4 * Real.pi := by
        nlinarith only [hmin_hi, hmax_lo]
      have hcard_r : (lowSet.card : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      rw [hdiff_nat] at hcard_r
      nlinarith only [hcard_r, hgap, hpi3, show (0 : ℝ) < H_sm by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  have hlow_sum : ∑ j ∈ lowSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) ≤
      (H_sm + 8) * minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re := by
    calc ∑ j ∈ lowSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))
        ≤ ∑ _j ∈ lowSet, (minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re) :=
          Finset.sum_le_sum hlow_term
      _ = (lowSet.card : ℝ) * (minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H_sm + 8) * (minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re) :=
          mul_le_mul_of_nonneg_right hlow_card (by positivity)
      _ = (H_sm + 8) * minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re := by ring
  -- Part B: High sheets (`H_sm < ψ`) — 4-piece path from `(x_0, -3π)` + geometric series!
  have hhigh_term : ∀ j ∈ highSet,
      -sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep) ≤
        minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
          Real.exp (α * (w.re - x_0) + α * (w.im - (j : ℝ) * (2 * Real.pi))) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    set ψ : ℝ := w.im - (j : ℝ) * (2 * Real.pi)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1.1
    have hψ_hi : H_sm < ψ := hj.2
    have hψ_cap : ψ + 2 * Real.pi ≤ h_cap := by dsimp only [ψ]; nlinarith only [hj1, hw_im_cap, hpi]
    have hψ_sl : ψ + 2 * Real.pi ≤ c * (w.re - x_0) := by dsimp only [ψ]; nlinarith only [hj1, hw_im_sl, hpi]
    -- Construct the 4-piece path `z₀ → z₁ → z₂ → z₃ → z₄ = (w.re, ψ)`!
    set z₀ : ℂ := (x_0 : ℂ) + (-(3 * Real.pi) : ℂ) * I
    set x_1_in : ℝ := x_0 + (φ_bot + Δ_top) / c
    set z₁ : ℂ := (x_1_in : ℂ) + (φ_bot : ℂ) * I
    set x_2 : ℝ := min w.re (x_right - (N_α + 2))
    set z₂ : ℂ := (x_2 : ℂ) + (φ_bot : ℂ) * I
    set ψ_in : ℝ := min (ψ - (Real.pi * N_α + 4 * Real.pi)) (c * (x_2 - x_0) - Δ_top)
    set z₃ : ℂ := (x_2 : ℂ) + (ψ_in : ℂ) * I
    set z₄ : ℂ := w - ((j : ℝ) : ℂ) * logarithmicGraphStep
    have hz₄_eq : z₄ = (w.re : ℂ) + (ψ : ℂ) * I := by apply Complex.ext <;> simp [z₄, ψ, logarithmicGraphStep]
    have hx1_sub_x0 : x_1_in - x_0 = (φ_bot + Δ_top) / c := by dsimp only [x_1_in]; ring
    have hc_x1 : c * (x_1_in - x_0) = φ_bot + Δ_top := by rw [hx1_sub_x0]; field_simp [hc_pos.ne']
    have hx1_ge_N : x_0 + (N_α + 1) < x_1_in := by
      have h1 : c * (N_α + 1) < φ_bot + Δ_top := by
        dsimp only [φ_bot, Δ_top]; nlinarith only [hNα, hpi]
      nlinarith only [hc_x1, h1, hc_pos]
    have hx1_room_w : x_1_in + (N_α + 2) < w.re := by
      have h1 : φ_bot + Δ_top + c * (N_α + 2) < c * (w.re - x_0) := by
        dsimp only [H_sm] at hψ_hi
        have hφ_pos : 0 < φ_bot := by dsimp only [φ_bot]; positivity
        linarith only [hψ_hi, hψ_sl, hφ_pos, hpi]
      have h2 : c * (x_1_in + (N_α + 2) - x_0) = φ_bot + Δ_top + c * (N_α + 2) := by
        linarith only [hc_x1, show c * (x_1_in + (N_α + 2) - x_0) = c * (x_1_in - x_0) + c * (N_α + 2) by ring]
      nlinarith only [h1, h2, hc_pos]
    have hx1_lt_x2 : x_1_in < x_2 := lt_min (by linarith only [hx1_room_w, hNα]) (by linarith only [hx1_room_w, hw_re_hi])
    have hx2_le_w : x_2 ≤ w.re := min_le_left _ _
    have hx2_gap : w.re - x_2 ≤ N_α + 2 := by
      rcases le_total w.re (x_right - (N_α + 2)) with h | h
      · rw [show x_2 = w.re from min_eq_left h]; linarith only [hNα]
      · rw [show x_2 = x_right - (N_α + 2) from min_eq_right h]; linarith only [hw_re_hi]
    have hφ_le_ψin : φ_bot ≤ ψ_in := le_min
      (by dsimp only [H_sm, φ_bot, Δ_top] at hψ_hi ⊢; nlinarith only [hψ_hi, hNα, hpi, hc_pos])
      (by have : c * (x_1_in - x_0) ≤ c * (x_2 - x_0) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hx1_lt_x2.le x_0) hc_pos.le
          linarith only [hc_x1, this])
    have hψin_le_ψ : ψ_in ≤ ψ - (Real.pi * N_α + 4 * Real.pi) := min_le_left _ _
    have hψin_le_sl : ψ_in ≤ c * (x_2 - x_0) - Δ_top := min_le_right _ _
    -- Piece 1: small-ball Harnack chain `z₀ → z₁`!
    have hdist1 : ‖z₁ - z₀‖ ≤ (K_1 : ℝ) * (δ_h / 8) := by
      have htri := Complex.norm_le_abs_re_add_abs_im (z₁ - z₀)
      have hre : |(z₁ - z₀).re| = (φ_bot + Δ_top) / c := by
        have h1 : (z₁ - z₀).re = (φ_bot + Δ_top) / c := by simp [z₁, z₀, hx1_sub_x0]
        rw [h1]; exact abs_of_nonneg (div_nonneg (by dsimp only [φ_bot, Δ_top]; positivity) hc_pos.le)
      have him : |(z₁ - z₀).im| = φ_bot + 3 * Real.pi := by
        have h1 : (z₁ - z₀).im = φ_bot + 3 * Real.pi := by simp [z₁, z₀]
        rw [h1]; exact abs_of_nonneg (by dsimp only [φ_bot]; positivity)
      have hceil : L_1 / (δ_h / 8) ≤ (K_1 : ℝ) := by
        have h1 := Nat.le_ceil (L_1 / (δ_h / 8)); dsimp only [K_1]; push_cast; linarith only [h1]
      have h2 := (div_le_iff₀ (by positivity : 0 < δ_h / 8)).mp hceil
      rw [hre, him] at htri; dsimp only [L_1] at h2; linarith only [htri, h2]
    have hP1 : -sublinearSepSeparation u z₁ ≤
        minimalGraphSeparationHarnackConstant ^ K_1 * (-sublinearSepSeparation u z₀) :=
      pstar_log_polar_harnack_chain_small hδ0 hδ1 hCH1 hdist1
        (hseg_harn z₀ z₁
          ⟨by simp [z₀], by simp [z₀]; linarith only [hw_re_lo, hw_re_hi],
           by simp [z₀]; linarith only [hpi],
           by simp [z₀]; linarith only [hw_im_lo, hw_im_cap, hpi],
           by simp [z₀]; linarith only [hpi]⟩
          ⟨by simp [z₁]; linarith only [hx1_ge_N, hNα],
           by simp [z₁]; linarith only [hx1_room_w, hw_re_hi, hNα],
           by simp [z₁]; have hφp : 0 < φ_bot := by dsimp only [φ_bot]; positivity
              linarith only [hφp, hpi],
           by simp [z₁]; dsimp only [H_sm] at hψ_hi; have hΔ : 0 < Δ_top := by dsimp only [Δ_top]; positivity
              linarith only [hψ_hi, hψ_cap, hΔ, hNα, hc_pos, hpi],
           by simp [z₁]; have hΔ : 2 * Real.pi ≤ Δ_top := by dsimp only [Δ_top]; nlinarith only [hNα, hpi, hc_pos]
              linarith only [hc_x1, hΔ]⟩)
    -- Helper: any interior point `p` with `x_1_in ≤ p.re ≤ x_2` and `φ_bot ≤ p.im ≤ min (ψ - (π N_α + 4π)) (c(p.re - x_0) - Δ_top)`
    -- has its full `(N_α + 1) × (π N_α + 2π + 1)` box inside `U` and `w < 0` on the `N_α`-box!
    have hbox_ok : ∀ p : ℂ, x_1_in ≤ p.re → p.re ≤ x_2 → φ_bot ≤ p.im →
        p.im ≤ ψ - (Real.pi * N_α + 4 * Real.pi) → p.im ≤ c * (p.re - x_0) - Δ_top →
        SublinearSepMinimalGraph u
          {y : ℂ | |y.re - p.re| < N_α + 1 ∧ |y.im - p.im| < Real.pi * N_α + 2 * Real.pi + 1} ∧
        ∀ y : ℂ, |y.re - p.re| < N_α → |y.im - p.im| < Real.pi * N_α → sublinearSepSeparation u y < 0 := by
      intro p hpl hpr hpb hpt hps
      have hbox_sub : {y : ℂ | |y.re - p.re| < N_α + 1 ∧ |y.im - p.im| < Real.pi * N_α + 2 * Real.pi + 1} ⊆ U := by
        intro y hy
        have hre := abs_lt.mp hy.1
        have him := abs_lt.mp hy.2
        refine hT_ball y ?_ ?_ ?_ ?_ ?_ (mem_ball_self hδ0)
        · linarith only [hre.1, hpl, hx1_ge_N]
        · have hx2_r : x_2 ≤ x_right - (N_α + 2) := min_le_right _ _
          linarith only [hre.2, hpr, hx2_r]
        · have h1 : 0 < y.im := by dsimp only [φ_bot] at hpb; linarith only [him.1, hpb, hpi3]
          linarith only [h1, hN_low, hpi]
        · linarith only [him.2, hpt, hψ_cap, hpi3]
        · dsimp only [Δ_top] at hps
          have h1 : c * (p.re - x_0) - c * (N_α + 1) < c * (y.re - x_0) := by nlinarith only [hre.1, hc_pos]
          linarith only [him.2, hps, h1, hpi3]
      refine ⟨⟨fun y hy => hmg.smooth y (hbox_sub hy),
               fun y hy => hmg.minimal y (hbox_sub hy),
               fun y hy => hmg.gradient y (hbox_sub hy)⟩, fun y hy1 hy2 => ?_⟩
      have hyU : y ∈ U := hbox_sub ⟨hy1.trans (by linarith only), hy2.trans (by linarith only [hpi])⟩
      have hy2U : y + logarithmicGraphStep ∈ U := hbox_sub
        ⟨by simp [logarithmicGraphStep]; linarith only [hy1],
         by simp [logarithmicGraphStep]
            have h1 := abs_lt.mp hy2
            exact abs_lt.mpr ⟨by linarith only [h1.1, hpi], by linarith only [h1.2, hpi]⟩⟩
      exact hneg_all y hyU hy2U
    -- Helper: integrate `hrot` along an interior segment `[a, b]`!
    have hint_seg : ∀ a b : ℂ,
        (∀ t ∈ Icc (0 : ℝ) 1,
          let p := a + (t : ℂ) * (b - a)
          x_1_in ≤ p.re ∧ p.re ≤ x_2 ∧ φ_bot ≤ p.im ∧
          p.im ≤ ψ - (Real.pi * N_α + 4 * Real.pi) ∧ p.im ≤ c * (p.re - x_0) - Δ_top) →
        -sublinearSepSeparation u b ≤ -sublinearSepSeparation u a * Real.exp (α * ‖b - a‖) := by
      intro a b hseg
      refine pstar_log_sep_segment_growth hα_pos.le ?_ ?_ ?_
      · intro t ht
        have hp := hseg t ht
        have hb := (hbox_ok _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).1
        refine ⟨(hb.smooth _ ⟨by simp; linarith only [hNα], by simp; positivity⟩).differentiableAt (by simp),
          (hb.smooth _ ⟨by simp [logarithmicGraphStep]; linarith only [hNα],
            by simp [logarithmicGraphStep]
               have h2pi : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
               nlinarith only [h2pi, hNα, hpi]⟩).differentiableAt (by simp)⟩
      · intro t ht
        have hp := hseg t ht
        exact (hbox_ok _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).2 _
          (by simp; linarith only [hNα]) (by simp; positivity)
      · intro t ht
        have hp := hseg t ht
        have hb := hbox_ok _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        have heq : (((a + (t : ℂ) * (b - a)).re : ℂ) + ((a + (t : ℂ) * (b - a)).im : ℂ) * I) =
            a + (t : ℂ) * (b - a) := Complex.re_add_im _
        rw [← heq]; exact hrot _ _ hb.1 hb.2
    -- Piece 2: horizontal interior segment `z₁ → z₂`!
    have hP2 : -sublinearSepSeparation u z₂ ≤ -sublinearSepSeparation u z₁ * Real.exp (α * ‖z₂ - z₁‖) :=
      hint_seg z₁ z₂ fun t ht => by
        have hre : (z₁ + (t : ℂ) * (z₂ - z₁)).re = (1 - t) * x_1_in + t * x_2 := by simp [z₁, z₂]; ring
        have him : (z₁ + (t : ℂ) * (z₂ - z₁)).im = φ_bot := by simp [z₁, z₂]
        have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
        dsimp only; rw [hre, him]
        refine ⟨by nlinarith only [hx1_lt_x2, ht.1, h1t], by nlinarith only [hx1_lt_x2, ht.1, h1t],
          le_rfl, hφ_le_ψin.trans hψin_le_ψ, ?_⟩
        have hxge : x_1_in ≤ (1 - t) * x_1_in + t * x_2 := by nlinarith only [hx1_lt_x2, ht.1, h1t]
        have := mul_le_mul_of_nonneg_left (show x_1_in - x_0 ≤ (1 - t) * x_1_in + t * x_2 - x_0 by linarith only [hxge]) hc_pos.le
        linarith only [hc_x1, this]
    -- Piece 3: vertical interior segment `z₂ → z₃`!
    have hP3 : -sublinearSepSeparation u z₃ ≤ -sublinearSepSeparation u z₂ * Real.exp (α * ‖z₃ - z₂‖) :=
      hint_seg z₂ z₃ fun t ht => by
        have hre : (z₂ + (t : ℂ) * (z₃ - z₂)).re = x_2 := by simp [z₂, z₃]
        have him : (z₂ + (t : ℂ) * (z₃ - z₂)).im = (1 - t) * φ_bot + t * ψ_in := by simp [z₂, z₃]; ring
        have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
        dsimp only; rw [hre, him]
        refine ⟨hx1_lt_x2.le, le_rfl, by nlinarith only [hφ_le_ψin, ht.1, h1t],
          by nlinarith only [hφ_le_ψin, hψin_le_ψ, ht.1, h1t],
          by nlinarith only [hφ_le_ψin, hψin_le_sl, ht.1, h1t]⟩
    -- Piece 4: boundary small-ball Harnack chain `z₃ → z₄`!
    have hdist2 : ‖z₄ - z₃‖ ≤ (K_2 : ℝ) * (δ_h / 8) := by
      have htri := Complex.norm_le_abs_re_add_abs_im (z₄ - z₃)
      have hre : |(z₄ - z₃).re| = w.re - x_2 := by
        have h1 : (z₄ - z₃).re = w.re - x_2 := by rw [hz₄_eq]; simp [z₃]
        rw [h1]; exact abs_of_nonneg (sub_nonneg.mpr hx2_le_w)
      have hψ_diff_nn : 0 ≤ ψ - ψ_in := by nlinarith only [hψin_le_ψ, hNα, hpi]
      have hψ_diff_le : ψ - ψ_in ≤ c * (N_α + 2) + Δ_top + Real.pi * N_α + 4 * Real.pi := by
        rcases le_total (ψ - (Real.pi * N_α + 4 * Real.pi)) (c * (x_2 - x_0) - Δ_top) with h | h
        · rw [show ψ_in = ψ - (Real.pi * N_α + 4 * Real.pi) from min_eq_left h]
          have h1 : 0 ≤ c * (N_α + 2) + Δ_top := by dsimp only [Δ_top]; positivity
          linarith only [h1]
        · rw [show ψ_in = c * (x_2 - x_0) - Δ_top from min_eq_right h]
          have h1 : c * (w.re - x_2) ≤ c * (N_α + 2) := mul_le_mul_of_nonneg_left hx2_gap hc_pos.le
          have h2 : 0 ≤ Real.pi * N_α + 4 * Real.pi := by positivity
          linarith only [hψ_sl, h1, h2, hpi, show c * (w.re - x_0) - c * (x_2 - x_0) = c * (w.re - x_2) by ring]
      have him : |(z₄ - z₃).im| = ψ - ψ_in := by
        have h1 : (z₄ - z₃).im = ψ - ψ_in := by rw [hz₄_eq]; simp [z₃]
        rw [h1]; exact abs_of_nonneg hψ_diff_nn
      have hceil : L_2 / (δ_h / 8) ≤ (K_2 : ℝ) := by
        have h1 := Nat.le_ceil (L_2 / (δ_h / 8)); dsimp only [K_2]; push_cast; linarith only [h1]
      have h2 := (div_le_iff₀ (by positivity : 0 < δ_h / 8)).mp hceil
      rw [hre, him] at htri; dsimp only [L_2] at h2; linarith only [htri, hx2_gap, hψ_diff_le, h2]
    have hP4 : -sublinearSepSeparation u z₄ ≤
        minimalGraphSeparationHarnackConstant ^ K_2 * (-sublinearSepSeparation u z₃) :=
      pstar_log_polar_harnack_chain_small hδ0 hδ1 hCH1 hdist2
        (hseg_harn z₃ z₄
          ⟨by simp [z₃]; linarith only [hx1_lt_x2, hx1_ge_N, hNα],
           by simp [z₃]; exact hx2_le_w.trans hw_re_hi,
           by simp [z₃]; linarith only [hφ_le_ψin, show (0 : ℝ) < φ_bot by dsimp only [φ_bot]; positivity, hpi],
           by simp [z₃]; nlinarith only [hψin_le_ψ, hψ_cap, hNα, hpi],
           by simp [z₃]; have hΔ : 2 * Real.pi ≤ Δ_top := by dsimp only [Δ_top]; nlinarith only [hNα, hpi, hc_pos]
              linarith only [hψin_le_sl, hΔ]⟩
          ⟨by rw [hz₄_eq]; simp; exact hw_re_lo, by rw [hz₄_eq]; simp; exact hw_re_hi,
           by rw [hz₄_eq]; simp; linarith only [hψ_hi, show (0 : ℝ) < H_sm by positivity, hpi],
           by rw [hz₄_eq]; simp; exact hψ_cap,
           by rw [hz₄_eq]; simp; exact hψ_sl⟩)
    -- Combine Pieces 1–4 with `‖z₂ - z₁‖ ≤ w.re - x_0`, `‖z₃ - z₂‖ ≤ ψ`, and `huts_base x_0`!
    have hn21 : ‖z₂ - z₁‖ ≤ w.re - x_0 := by
      have h1 : z₂ - z₁ = ((x_2 - x_1_in : ℝ) : ℂ) := by apply Complex.ext <;> simp [z₁, z₂]
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx1_lt_x2.le)]
      linarith only [hx2_le_w, hx1_ge_N, hNα]
    have hn32 : ‖z₃ - z₂‖ ≤ ψ := by
      have h1 : z₃ - z₂ = ((ψ_in - φ_bot : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [z₂, z₃]
      rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hφ_le_ψin)]
      have hφ_pos : 0 < φ_bot := by dsimp only [φ_bot]; positivity
      nlinarith only [hψin_le_ψ, hφ_pos, hNα, hpi]
    have hexp_mon : Real.exp (α * ‖z₂ - z₁‖) * Real.exp (α * ‖z₃ - z₂‖) ≤
        Real.exp (α * (w.re - x_0) + α * ψ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [hn21, hn32, hα_pos])
    have hbase0 : -sublinearSepSeparation u z₀ ≤ B_uts * Real.exp x_0 :=
      huts_base x_0 ⟨le_rfl, hw_re_lo.trans hw_re_hi⟩
    have h0_nn : 0 ≤ -sublinearSepSeparation u z₀ := by
      have := hT_harn z₀ (by simp [z₀]) (by simp [z₀]; exact hw_re_lo.trans hw_re_hi) (by simp [z₀]; linarith only [hpi])
        (by simp [z₀]; linarith only [hw_im_lo, hw_im_cap, hpi])
        (by simp [z₀]; linarith only [hpi])
      have hlt := this.2 z₀ (mem_ball_self hδ0); linarith only [hlt]
    calc -sublinearSepSeparation u z₄
        ≤ minimalGraphSeparationHarnackConstant ^ K_2 * (-sublinearSepSeparation u z₃) := hP4
      _ ≤ minimalGraphSeparationHarnackConstant ^ K_2 *
            (-sublinearSepSeparation u z₂ * Real.exp (α * ‖z₃ - z₂‖)) :=
          mul_le_mul_of_nonneg_left hP3 (pow_nonneg hCH_pos.le K_2)
      _ ≤ minimalGraphSeparationHarnackConstant ^ K_2 *
            ((-sublinearSepSeparation u z₁ * Real.exp (α * ‖z₂ - z₁‖)) * Real.exp (α * ‖z₃ - z₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP2 (Real.exp_pos _).le)
            (pow_nonneg hCH_pos.le K_2)
      _ ≤ minimalGraphSeparationHarnackConstant ^ K_2 *
            (((minimalGraphSeparationHarnackConstant ^ K_1 * (-sublinearSepSeparation u z₀)) *
              Real.exp (α * ‖z₂ - z₁‖)) * Real.exp (α * ‖z₃ - z₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP1 (Real.exp_pos _).le)
              (Real.exp_pos _).le) (pow_nonneg hCH_pos.le K_2)
      _ = minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (-sublinearSepSeparation u z₀) *
            (Real.exp (α * ‖z₂ - z₁‖) * Real.exp (α * ‖z₃ - z₂‖)) := by rw [pow_add]; ring
      _ ≤ minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
            Real.exp (α * (w.re - x_0) + α * ψ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase0 (pow_nonneg hCH_pos.le _)) hexp_mon
            (by positivity) (by positivity)
  -- Sum the high terms via the geometric series `∑_{j=1}^{k_φ} exp(-2π α j) ≤ 1 / (2π α)`!
  have hgeom : ∑ j ∈ Finset.Icc 1 k_φ, Real.exp (-(2 * Real.pi * α) * (j : ℝ)) ≤ 1 / (2 * Real.pi * α) := by
    let q : ℝ := Real.exp (-(2 * Real.pi * α))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [hpi, hα_pos])
    have hrew : ∀ j : ℕ, Real.exp (-(2 * Real.pi * α) * (j : ℝ)) = q ^ j := fun j => by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_all : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, q ^ j = q * (1 - q ^ m) / (1 - q) := by
      have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; field_simp [h1q_ne]; ring
    have h1q : 2 * Real.pi * α * q ≤ 1 - q := by
      have h := Real.add_one_le_exp (2 * Real.pi * α)
      have hprod : Real.exp (2 * Real.pi * α) * q = 1 := by dsimp only [q]; rw [← Real.exp_add]; simp
      nlinarith only [h, hprod, hq_pos]
    have hnum : q * (1 - q ^ k_φ) ≤ q := by nlinarith only [pow_nonneg hq_pos.le k_φ, hq_pos]
    simp_rw [hrew]; rw [hsum_all k_φ, div_le_div_iff₀ (sub_pos.mpr hq_lt1) (by positivity)]
    have hprod := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 2 * Real.pi * α by positivity)
    linarith only [hprod, h1q]
  have hhigh_sum : ∑ j ∈ highSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) ≤
      (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) / (2 * Real.pi * α)) * B_uts * Real.exp w.re := by
    have hfac_nn : 0 ≤ minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
        Real.exp (α * (w.re - x_0) + α * w.im) := by positivity
    have h1 : ∑ j ∈ highSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) ≤
        (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
          Real.exp (α * (w.re - x_0) + α * w.im)) *
          ∑ j ∈ Finset.Icc 1 k_φ, Real.exp (-(2 * Real.pi * α) * (j : ℝ)) := by
      calc ∑ j ∈ highSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))
          ≤ ∑ j ∈ highSet, (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
              Real.exp (α * (w.re - x_0) + α * w.im)) * Real.exp (-(2 * Real.pi * α) * (j : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => (hhigh_term j hj).trans_eq ?_
            rw [mul_assoc (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0)),
              ← Real.exp_add]; congr 2; ring
        _ = (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
              Real.exp (α * (w.re - x_0) + α * w.im)) *
              ∑ j ∈ highSet, Real.exp (-(2 * Real.pi * α) * (j : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
            hfac_nn
    have hexp_w : Real.exp x_0 * Real.exp (α * (w.re - x_0) + α * w.im) ≤ Real.exp w.re := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hαw : α * w.im ≤ α * (c * (w.re - x_0)) := mul_le_mul_of_nonneg_left hw_im_sl hα_pos.le
      have hhalf : α * (w.re - x_0) + α * w.im ≤ (1 / 2 : ℝ) * (w.re - x_0) := by
        have : α * (w.re - x_0) + α * (c * (w.re - x_0)) = (α * (1 + c)) * (w.re - x_0) := by ring
        rw [hrate] at this; linarith only [hαw, this]
      linarith only [hhalf, hw_re_lo]
    calc ∑ j ∈ highSet, (-sublinearSepSeparation u (w - ((j : ℝ) : ℂ) * logarithmicGraphStep))
        ≤ (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) * (B_uts * Real.exp x_0) *
            Real.exp (α * (w.re - x_0) + α * w.im)) * (1 / (2 * Real.pi * α)) :=
          h1.trans (mul_le_mul_of_nonneg_left hgeom hfac_nn)
      _ = (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) / (2 * Real.pi * α)) * B_uts *
            (Real.exp x_0 * Real.exp (α * (w.re - x_0) + α * w.im)) := by ring
      _ ≤ (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) / (2 * Real.pi * α)) * B_uts * Real.exp w.re :=
          mul_le_mul_of_nonneg_left hexp_w (by positivity)
  rw [hsplit]
  have hsum_eq : pstarSCDepthFactor M_sh N_α δ_h * B_uts * Real.exp w.re =
      (H_sm + 8) * minimalGraphSeparationHarnackConstant ^ K_sm * B_uts * Real.exp w.re +
      (minimalGraphSeparationHarnackConstant ^ (K_1 + K_2) / (2 * Real.pi * α)) * B_uts * Real.exp w.re := by
    unfold pstarSCDepthFactor
    dsimp only [H_sm, K_sm, K_1, K_2, L_1, L_2, Δ_top, φ_bot, α, c]; ring
  linarith only [hlow_sum, hhigh_sum, hsum_eq]

end PStarSurfaceSCDepth
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_log_polar_harnack_step_small
#print axioms TwoAxisHelicoid.pstar_log_polar_harnack_chain_small
#print axioms TwoAxisHelicoid.pstarSCDepthFactor_pos
#print axioms TwoAxisHelicoid.pstar_sc_apriori_depth_step
