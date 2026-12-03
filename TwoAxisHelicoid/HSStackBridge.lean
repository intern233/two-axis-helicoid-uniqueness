import TwoAxisHelicoid.HSStackAux

/-!
# Wide-band to exact-sheet ordering bridge (Node C2 bridge)

Proves `thin_slab_sheet_lt_exact_of_wide`: if `h_top` lies strictly below every wide-band
horizontal sheet `θ₀ ∈ [hg₀.α_h + 3π/2, hg₀.α_h + 2π(part3N - 3) - 3π/2]` of `hg₀` at `p`,
then `h_top < Y (g₀.Ψ w_exact) 2` for any central point `w_exact ∈ Ω₀` with
`spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p`.

Factored into three fast sub-lemmas:
* `complex_log_re_im_small`: `‖ζ - 1‖ < 1 / 1000 → |(log ζ).re| < 1 / 500 ∧ |(log ζ).im| < 1 / 500`;
* `bridge_fiber_decomp`: algebraic decomposition and sheet-index quantization over `p`;
* `bridge_fiber_monotone`: strict monotonicity of `m ↦ Y (g₀.Ψ w) 2` on the fiber over `p`;
* `thin_slab_sheet_lt_exact_of_wide`: `Finset.card_le_card` pigeonhole on `part3N - 5` sheets.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- For `‖ζ - 1‖ < 1 / 1000`, `|(Complex.log ζ).re| < 1 / 500` and `|(Complex.log ζ).im| < 1 / 500`. -/
private theorem complex_log_re_im_small {ζ : ℂ} (hζ : ‖ζ - 1‖ < 1 / 1000) :
    |(Complex.log ζ).re| < 1 / 500 ∧ |(Complex.log ζ).im| < 1 / 500 := by
  have hnorm_lo : 999 / 1000 < ‖ζ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h1; linarith only [h1, hζ]
  have hnorm_hi : ‖ζ‖ < 1001 / 1000 := by
    have h1 := norm_add_le (1 : ℂ) (ζ - 1)
    rw [add_sub_cancel, norm_one] at h1; linarith only [h1, hζ]
  have hnorm_pos : 0 < ‖ζ‖ := by linarith only [hnorm_lo]
  have hre_bd : |(Complex.log ζ).re| < 1 / 500 := by
    rw [Complex.log_re, abs_lt]
    have h1 : Real.log ‖ζ‖ ≤ ‖ζ‖ - 1 := Real.log_le_sub_one_of_pos hnorm_pos
    have h2 : Real.log ‖ζ‖⁻¹ ≤ ‖ζ‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hnorm_pos)
    rw [Real.log_inv] at h2
    have hinv : ‖ζ‖⁻¹ < 1000 / 999 := by
      rw [inv_lt_comm₀ hnorm_pos (by norm_num)]; linarith only [hnorm_lo]
    constructor <;> linarith only [h1, h2, hnorm_hi, hinv]
  have hζ_re : 999 / 1000 < ζ.re := by
    have h1 := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (ζ - 1)) hζ)).1
    rw [sub_re, one_re] at h1; linarith only [h1]
  have harg_lt : |Complex.arg ζ| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hζ_re]))
  have hsin_abs : Real.sin |Complex.arg ζ| = |Real.sin (Complex.arg ζ)| := by
    rcases le_or_gt 0 (Complex.arg ζ) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith only [(abs_lt.mp harg_lt).2, Real.pi_pos]))]
    · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h
        (by linarith only [(abs_lt.mp harg_lt).1, Real.pi_pos]))]
  have hsin_bd : Real.sin |Complex.arg ζ| < 1 / 999 := by
    rw [hsin_abs, Complex.sin_arg, abs_div, abs_of_pos hnorm_pos]
    have him : |ζ.im| < 1 / 1000 := by
      have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm (ζ - 1)) hζ
      simpa only [sub_im, one_im, sub_zero] using h1
    rw [div_lt_iff₀ hnorm_pos]
    nlinarith only [him, hnorm_lo]
  have hsin_lb : (1 / 999 : ℝ) < Real.sin (1 / 500) := by
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 500)
    linarith only [h1]
  have him_bd : |(Complex.log ζ).im| < 1 / 500 := by
    rw [Complex.log_im]
    by_contra hnot
    push Not at hnot
    have hmono : Real.sin (1 / 500) ≤ Real.sin |Complex.arg ζ| :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_gt_three]⟩
        ⟨by linarith only [abs_nonneg (Complex.arg ζ), Real.pi_pos], harg_lt.le⟩ hnot
    linarith only [hmono, hsin_bd, hsin_lb]
  exact ⟨hre_bd, him_bd⟩

/-- Fiber decomposition over `p`: any `w ∈ Ω₀` with `Π(Y (g₀.Ψ w)) = p` satisfies
`exp w = v_p + Δz * a_h`, `g₀.u w = vp_vec 2 + Δz * a 2`, and sheet-index quantization near `log v_p + 2π i m`. -/
private theorem bridge_fiber_decomp {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ : M} {s₀ R_loc : ℝ}
    (hs₀ : 0 < s₀) (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    {g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃}
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    {p : ℂ} (hρ'_lo : 28 * s₀ < ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N)
    (hproj : spatialGraphProjection 0 1 (Y (g₀.Ψ w)) = p) :
    let y₀' := spatialGraphProjection 0 1 (Y y₀)
    let a := g₀.T ![0, 0, 1]
    let a_h : ℂ := ⟨a 0, a 1⟩
    let vp_vec := g₀.T ![(p - y₀').re, (p - y₀').im, 0]
    let v_p : ℂ := ⟨vp_vec 0, vp_vec 1⟩
    exp w = v_p + ((Y (g₀.Ψ w) 2 - Y y₀ 2 : ℝ) : ℂ) * a_h ∧
    g₀.u w = vp_vec 2 + (Y (g₀.Ψ w) 2 - Y y₀ 2) * a 2 ∧
    Real.exp w.re ≤ (11 / 10) * ‖p - y₀'‖ ∧
    ∃ m : ℤ, |w.re - (Complex.log v_p).re| < 1 / 500 ∧
      |w.im - ((Complex.log v_p).im + (m : ℝ) * (2 * Real.pi))| < 1 / 500 := by
  intro y₀' a a_h vp_vec v_p
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hN30 : 30 ≤ part3N := part3N_ge_30
  set ρ' : ℝ := ‖p - y₀'‖
  have hρ'_pos : 0 < ρ' := lt_trans (by positivity) hρ'_lo
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 at h1; nlinarith only [h1]
  have ha_h_le : ‖a_h‖ ≤ 1 / 1000 := by
    have h1 : ‖a_h‖ = Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [a_h, sq]
    rw [h1]; exact hg₀.htilt_g
  have hvp_norm_sq : vp_vec 0 ^ 2 + vp_vec 1 ^ 2 + vp_vec 2 ^ 2 = ρ' ^ 2 := by
    have h1 := g₀.mg.orthogonal ![(p - y₀').re, (p - y₀').im, 0] ![(p - y₀').re, (p - y₀').im, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
    have h2 : (p - y₀').re ^ 2 + (p - y₀').im ^ 2 = ρ' ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change vp_vec 0 * vp_vec 0 + vp_vec 1 * vp_vec 1 + vp_vec 2 * vp_vec 2 =
      (p - y₀').re * (p - y₀').re + (p - y₀').im * (p - y₀').im at h1
    nlinarith only [h1, h2]
  have hvp2_le : |vp_vec 2| ≤ (1 / 1000) * ρ' := by
    set a_inv := g₀.T.symm ![0, 0, 1]
    have hainv2 : a_inv 2 = a 2 := by
      have h1 := orthogonal_symm_dot_right g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
        mul_one, zero_add] at h1; exact h1
    have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
      have h1 := orthogonal_symm g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 1 at h1; nlinarith only [h1]
    have hsin_inv : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₀.htilt_g 2
      rw [Real.sq_sqrt (by positivity)] at h
      rw [hainv2] at hainv_unit; linarith only [hainv_unit, ha_unit, h]
    have hvp2_eq : vp_vec 2 = (p - y₀').re * a_inv 0 + (p - y₀').im * a_inv 1 := by
      have hdot := g₀.mg.orthogonal ![(p - y₀').re, (p - y₀').im, 0] a_inv
      simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hdot
      exact hdot
    have h2 : (p - y₀').re ^ 2 + (p - y₀').im ^ 2 = ρ' ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcs : vp_vec 2 ^ 2 ≤ ((1 / 1000) * ρ') ^ 2 := by
      rw [hvp2_eq]
      have h1 : ((p - y₀').re * a_inv 0 + (p - y₀').im * a_inv 1) ^ 2 ≤
          ((p - y₀').re ^ 2 + (p - y₀').im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
        nlinarith only [sq_nonneg ((p - y₀').re * a_inv 1 - (p - y₀').im * a_inv 0)]
      have h3 := mul_le_mul_of_nonneg_left hsin_inv (sq_nonneg ρ')
      rw [h2] at h1
      linarith only [h1, h3, show ρ' ^ 2 * (1 / 1000 : ℝ) ^ 2 = ((1 / 1000) * ρ') ^ 2 by ring]
    exact abs_le_of_sq_le_sq hcs (by positivity)
  have hvp_ge : (999 / 1000) * ρ' ≤ ‖v_p‖ := by
    have h1 : ‖v_p‖ ^ 2 = vp_vec 0 ^ 2 + vp_vec 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [v_p]; ring
    have h2 : vp_vec 2 ^ 2 ≤ ((1 / 1000) * ρ') ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvp2_le 2
    nlinarith only [h1, h2, hvp_norm_sq, norm_nonneg v_p, hρ'_pos]
  have hvp_pos : 0 < ‖v_p‖ := by linarith only [hvp_ge, hρ'_pos]
  have hvp_ne : v_p ≠ 0 := norm_pos_iff.mp hvp_pos
  have hvec : Y (g₀.Ψ w) - Y y₀ =
      ![(p - y₀').re, (p - y₀').im, 0] + (Y (g₀.Ψ w) 2 - Y y₀ 2) • ![0, 0, 1] := by
    ext j; fin_cases j
    · have h := congrArg Complex.re hproj; simpa [spatialGraphProjection, y₀'] using congrArg (· - Y y₀ 0) h
    · have h := congrArg Complex.im hproj; simpa [spatialGraphProjection, y₀'] using congrArg (· - Y y₀ 1) h
    · simp
  have hT := congrArg g₀.T hvec
  rw [g₀.mg.graph w hw, map_add, map_smul] at hT
  have hexp_eq : exp w = v_p + ((Y (g₀.Ψ w) 2 - Y y₀ 2 : ℝ) : ℂ) * a_h := by
    apply Complex.ext
    · have h := congrFun hT 0; simpa [logarithmicGraph, v_p, vp_vec, a_h, a] using h
    · have h := congrFun hT 1; simpa [logarithmicGraph, v_p, vp_vec, a_h, a] using h
  have hu_eq : g₀.u w = vp_vec 2 + (Y (g₀.Ψ w) 2 - Y y₀ 2) * a 2 := by
    have h := congrFun hT 2; simpa [logarithmicGraph, vp_vec, a] using h
  have hre_le : Real.exp w.re ≤ (11 / 10) * ρ' := by
    have hdsq1 := ThinSlabPairGraph.dist_sq_eq g₀ hw
    have hdsq2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (g₀.Ψ w)) (Q := Y y₀)
    rw [hproj] at hdsq2
    have hv := ThinSlabPairGraph.vertical_coord_dev_le g₀ hg₀.htilt_g hw
    have hu_lin := g₀.height_linear_bound_all (le_trans (by norm_num) hN30) hs₀ (by linarith only [hC₂])
      hscale₀ c.hε_pos.le (c.hε_height_budget.trans (by norm_num)) w hw
    have hv_sq : (Y (g₀.Ψ w) 2 - Y y₀ 2) ^ 2 ≤ g₀.u w ^ 2 + (1 / 10) * Real.exp w.re ^ 2 := by
      have h1 : (Y (g₀.Ψ w) 2 - Y y₀ 2) ^ 2 ≤ (|g₀.u w| + (1 / 1000) * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      have h2 : |g₀.u w| ^ 2 = g₀.u w ^ 2 := sq_abs _
      exact h1.trans (by nlinarith only [h2, hu_lin, Real.exp_pos w.re])
    have hsq : Real.exp w.re ^ 2 ≤ ((11 / 10) * ρ') ^ 2 := by
      nlinarith only [hdsq1, hdsq2, hv_sq, Real.exp_pos w.re, hρ'_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hu_near := ThinSlabPairGraph.height_near_center_bound g₀ hs₀ (by linarith only [hC₂]) hscale₀
    c.hε_pos c.hε_le_part3Eps hw (by linarith only [hρ'_lo, hs₀]) hre_le
  have hv_dev := ThinSlabPairGraph.vertical_coord_dev_le g₀ hg₀.htilt_g hw
  have hdz_bd : |Y (g₀.Ψ w) 2 - Y y₀ 2| < (1 / 5) * ρ' := by
    linarith only [hv_dev, hu_near, hre_le, hρ'_lo, hs₀, hρ'_pos]
  set ζ : ℂ := exp w * v_p⁻¹
  have hζ_close : ‖ζ - 1‖ < 1 / 1000 := by
    have h1 : ζ - 1 = ((Y (g₀.Ψ w) 2 - Y y₀ 2 : ℝ) : ℂ) * a_h * v_p⁻¹ := by
      dsimp only [ζ]; rw [hexp_eq, add_mul, mul_inv_cancel₀ hvp_ne]; ring
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    rw [mul_inv_lt_iff₀ hvp_pos]
    have hmul : |Y (g₀.Ψ w) 2 - Y y₀ 2| * ‖a_h‖ ≤ ((1 / 5) * ρ') * (1 / 1000) :=
      mul_le_mul hdz_bd.le ha_h_le (norm_nonneg _) (by positivity)
    linarith only [hmul, hvp_ge, hρ'_pos]
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hζ_close; norm_num at hζ_close
  have hlog_ζ := complex_log_re_im_small hζ_close
  have hexp_log : exp (Complex.log v_p + Complex.log ζ) = exp w := by
    rw [exp_add, Complex.exp_log hvp_ne, Complex.exp_log hζ_ne]
    dsimp only [ζ]; field_simp [hvp_ne]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_log.symm
  have hre_eq : w.re - (Complex.log v_p).re = (Complex.log ζ).re := by
    have h := congrArg Complex.re hm
    simp only [add_re, mul_re, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at h
    linarith only [h]
  have him_eq : w.im - ((Complex.log v_p).im + (m : ℝ) * (2 * Real.pi)) = (Complex.log ζ).im := by
    have h := congrArg Complex.im hm
    simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat, ofReal_re,
      ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at h
    linarith only [h]
  exact ⟨hexp_eq, hu_eq, hre_le, m, by rw [hre_eq]; exact hlog_ζ.1, by rw [him_eq]; exact hlog_ζ.2⟩

/-- Strict monotonicity of sheet index `m ↦ Y (g₀.Ψ w) 2` on the fiber over `p`. -/
private theorem bridge_fiber_monotone {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ : M} {s₀ R_loc : ℝ}
    (hs₀ : 0 < s₀) (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    {g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃}
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    {p : ℂ} (hρ'_lo : 28 * s₀ < ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    {w₁ w₂ : ℂ} {m₁ m₂ : ℤ}
    (hw₁ : w₁ ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N)
    (hw₂ : w₂ ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N)
    (hw₂_lo : g₀.α + 1 / 2 < w₂.im) (hw₂_hi : w₂.im < g₀.α + 2 * Real.pi * (part3N : ℝ) - 1 / 2)
    (hp1 : spatialGraphProjection 0 1 (Y (g₀.Ψ w₁)) = p)
    (hp2 : spatialGraphProjection 0 1 (Y (g₀.Ψ w₂)) = p)
    (hr1 : |w₁.re - (Complex.log (⟨(g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 0,
      (g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 1⟩ : ℂ)).re| < 1 / 500)
    (hi1 : |w₁.im - ((Complex.log (⟨(g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 0,
      (g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 1⟩ : ℂ)).im + (m₁ : ℝ) * (2 * Real.pi))| < 1 / 500)
    (hr2 : |w₂.re - (Complex.log (⟨(g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 0,
      (g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 1⟩ : ℂ)).re| < 1 / 500)
    (hi2 : |w₂.im - ((Complex.log (⟨(g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 0,
      (g₀.T ![(p - spatialGraphProjection 0 1 (Y y₀)).re,
      (p - spatialGraphProjection 0 1 (Y y₀)).im, 0]) 1⟩ : ℂ)).im + (m₂ : ℝ) * (2 * Real.pi))| < 1 / 500) :
    (m₁ = m₂ → Y (g₀.Ψ w₁) 2 = Y (g₀.Ψ w₂) 2) ∧
    (m₁ < m₂ →
      ((∀ z ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
          z + logarithmicGraphStep ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N →
          0 < sublinearSepSeparation g₀.u z) → 0 < (Y (g₀.Ψ w₂) 2 - Y (g₀.Ψ w₁) 2) * (g₀.T ![0, 0, 1]) 2) ∧
      ((∀ z ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
          z + logarithmicGraphStep ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N →
          sublinearSepSeparation g₀.u z < 0) → (Y (g₀.Ψ w₂) 2 - Y (g₀.Ψ w₁) 2) * (g₀.T ![0, 0, 1]) 2 < 0)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set a := g₀.T ![0, 0, 1]
  set a_h : ℂ := ⟨a 0, a 1⟩
  set vp_vec := g₀.T ![(p - y₀').re, (p - y₀').im, 0]
  set v_p : ℂ := ⟨vp_vec 0, vp_vec 1⟩
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 at h1; nlinarith only [h1]
  have ha_h_le : ‖a_h‖ ≤ 1 / 1000 := by
    have h1 : ‖a_h‖ = Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [a_h, sq]
    rw [h1]; exact hg₀.htilt_g
  have ha2_ge : 999 / 1000 ≤ |a 2| := by
    have hsin : a 0 ^ 2 + a 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₀.htilt_g 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hsq : (999 / 1000 : ℝ) ^ 2 ≤ |a 2| ^ 2 := by rw [sq_abs]; linarith only [ha_unit, hsin]
    nlinarith only [hsq, abs_nonneg (a 2)]
  obtain ⟨he1, hu1, -, -⟩ := bridge_fiber_decomp hs₀ hscale₀ hg₀ hρ'_lo hw₁ hp1
  obtain ⟨he2, hu2, -, -⟩ := bridge_fiber_decomp hs₀ hscale₀ hg₀ hρ'_lo hw₂ hp2
  set Δz : ℝ := Y (g₀.Ψ w₂) 2 - Y (g₀.Ψ w₁) 2
  set w₁' : ℂ := w₁ + ((m₂ - m₁ : ℤ) : ℂ) * (2 * Real.pi * I)
  have hre' : w₁'.re = w₁.re := by
    simp only [w₁', add_re, mul_re, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat, ofReal_re,
      ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
  have hre_diff : |w₂.re - w₁'.re| < 1 / 250 := by
    rw [hre']
    have h1 := abs_sub_le w₂.re (Complex.log v_p).re w₁.re
    rw [abs_sub_comm (Complex.log v_p).re w₁.re] at h1; linarith only [h1, hr1, hr2]
  have him_diff : |w₂.im - w₁'.im| < 1 / 250 := by
    have him' : w₁'.im = w₁.im + ((m₂ - m₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [w₁', add_im, mul_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat,
        ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    rw [him']
    have h1 := abs_sub_le (w₂.im - ((Complex.log v_p).im + (m₂ : ℝ) * (2 * Real.pi))) 0
      (w₁.im - ((Complex.log v_p).im + (m₁ : ℝ) * (2 * Real.pi)))
    simp only [sub_zero, zero_sub, abs_neg] at h1
    have hrew : (w₂.im - ((Complex.log v_p).im + (m₂ : ℝ) * (2 * Real.pi))) -
        (w₁.im - ((Complex.log v_p).im + (m₁ : ℝ) * (2 * Real.pi))) =
        w₂.im - (w₁.im + ((m₂ - m₁ : ℤ) : ℝ) * (2 * Real.pi)) := by push_cast; ring
    rw [hrew] at h1; linarith only [h1, hi1, hi2]
  have hnorm_diff : ‖w₂ - w₁'‖ < 1 / 100 := by
    have h1 : ‖w₂ - w₁'‖ ≤ |(w₂ - w₁').re| + |(w₂ - w₁').im| := Complex.norm_le_abs_re_add_abs_im _
    rw [sub_re, sub_im] at h1; linarith only [h1, hre_diff, him_diff]
  have hw₁'_mem : w₁' ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N :=
    ⟨by rw [hre']; exact hw₁.1, by rw [hre']; exact hw₁.2.1,
      by linarith only [(abs_lt.mp him_diff).2, hw₂_lo],
      by linarith only [(abs_lt.mp him_diff).1, hw₂_hi]⟩
  have hexp_eq' : exp w₁' = exp w₁ := by
    dsimp only [w₁']; rw [exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_diff : ‖exp w₂ - exp w₁'‖ ≤ (1 / 1000) * |Δz| := by
    rw [hexp_eq', he2, he1]
    have hsub : v_p + ((Y (g₀.Ψ w₂) 2 - Y y₀ 2 : ℝ) : ℂ) * a_h -
        (v_p + ((Y (g₀.Ψ w₁) 2 - Y y₀ 2 : ℝ) : ℂ) * a_h) = (Δz : ℂ) * a_h := by
      dsimp only [Δz]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [ha_h_le, abs_nonneg Δz]
  have hnorm_w_le : Real.exp w₁'.re * ‖w₂ - w₁'‖ ≤ (2 / 1000) * |Δz| := by
    have h1 : ‖exp w₂ - exp w₁'‖ = Real.exp w₁'.re * ‖exp (w₂ - w₁') - 1‖ := by
      rw [← Complex.norm_exp w₁', ← norm_mul, mul_sub, mul_one, ← exp_add, add_sub_cancel]
    have hhalf := norm_exp_sub_one_ge_half (δ := w₂ - w₁') (by linarith only [hnorm_diff])
    rw [h1] at hexp_diff
    nlinarith only [hexp_diff, hhalf, Real.exp_pos w₁'.re]
  have hu_close : |g₀.u w₂ - g₀.u w₁'| ≤ (1 / 10000) * |Δz| := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        w₁' + (t : ℂ) * (w₂ - w₁') ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N := by
      intro t ht
      have hconv := convex_almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N
        hw₁'_mem hw₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      convert hconv using 1; simp only [Complex.real_smul]; push_cast; ring
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ : ℝ => g₀.u (w₁' + (τ : ℂ) * (w₂ - w₁')))
          (fderiv ℝ g₀.u (w₁' + (t : ℂ) * (w₂ - w₁')) (w₂ - w₁')) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hdu := (g₀.mg.smooth _ (hseg t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun τ : ℝ => w₁' + (τ : ℂ) * (w₂ - w₁')) (w₂ - w₁') t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w₂ - w₁')).const_add w₁'
      exact (hdu.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt
    have hspeed : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ g₀.u (w₁' + (t : ℂ) * (w₂ - w₁')) (w₂ - w₁')‖ ≤
          (4 * c.ε) * (Real.exp w₁'.re * ‖w₂ - w₁'‖) := by
      intro t ht
      set zt := w₁' + (t : ℂ) * (w₂ - w₁')
      have hg := g₀.mg.gradient zt (hseg t (Ico_subset_Icc_self ht))
      have hre_zt : zt.re ≤ w₁'.re + 1 / 250 := by
        have h1 : zt.re = w₁'.re + t * (w₂.re - w₁'.re) := by
          simp [zt, add_re, mul_re, ofReal_re, ofReal_im, sub_re]
        rw [h1]; nlinarith only [(abs_lt.mp hre_diff).1, (abs_lt.mp hre_diff).2, ht.1, ht.2]
      have hexp_zt : Real.exp zt.re ≤ 2 * Real.exp w₁'.re := by
        calc Real.exp zt.re ≤ Real.exp (w₁'.re + 1 / 250) := Real.exp_le_exp.mpr hre_zt
          _ = Real.exp w₁'.re * Real.exp (1 / 250) := Real.exp_add _ _
          _ ≤ Real.exp w₁'.re * 2 := by
              have h2 : Real.exp (1 / 250 : ℝ) ≤ 2 := by
                have := Real.exp_le_exp.mpr (show (1 / 250 : ℝ) ≤ 1 / 2 by norm_num)
                have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
                    rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
                  exact le_of_sq_le_sq hsq (by norm_num)
                exact this.trans hlt
              exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = 2 * Real.exp w₁'.re := mul_comm _ _
      have hexp_sq : Real.exp (2 * zt.re) = Real.exp zt.re ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq] at hg
      have hlin := real_linear_complex_expansion (fderiv ℝ g₀.u zt) (w₂ - w₁')
      simp only [smul_eq_mul] at hlin
      rw [Real.norm_eq_abs, hlin]
      have hcs : ((w₂ - w₁').re * fderiv ℝ g₀.u zt 1 + (w₂ - w₁').im * fderiv ℝ g₀.u zt I) ^ 2 ≤
          ‖w₂ - w₁'‖ ^ 2 * (c.ε * Real.exp zt.re) ^ 2 := by
        have h1 : ((w₂ - w₁').re * fderiv ℝ g₀.u zt 1 + (w₂ - w₁').im * fderiv ℝ g₀.u zt I) ^ 2 ≤
            ((w₂ - w₁').re ^ 2 + (w₂ - w₁').im ^ 2) * (fderiv ℝ g₀.u zt 1 ^ 2 + fderiv ℝ g₀.u zt I ^ 2) := by
          nlinarith only [sq_nonneg ((w₂ - w₁').re * fderiv ℝ g₀.u zt I - (w₂ - w₁').im * fderiv ℝ g₀.u zt 1)]
        have h2 : (w₂ - w₁').re ^ 2 + (w₂ - w₁').im ^ 2 = ‖w₂ - w₁'‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖w₂ - w₁'‖)
        linarith only [h1, h3, show ‖w₂ - w₁'‖ ^ 2 * (c.ε ^ 2 * Real.exp zt.re ^ 2) =
          ‖w₂ - w₁'‖ ^ 2 * (c.ε * Real.exp zt.re) ^ 2 by ring]
      have habs : |(w₂ - w₁').re * fderiv ℝ g₀.u zt 1 + (w₂ - w₁').im * fderiv ℝ g₀.u zt I| ≤
          ‖w₂ - w₁'‖ * (c.ε * Real.exp zt.re) :=
        abs_le_of_sq_le_sq (by rwa [mul_pow]) (mul_nonneg (norm_nonneg _) (mul_nonneg c.hε_pos.le (Real.exp_pos _).le))
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_zt c.hε_pos.le) (norm_nonneg (w₂ - w₁'))
      linarith only [habs, hmul, show ‖w₂ - w₁'‖ * (c.ε * (2 * Real.exp w₁'.re)) =
        (2 * c.ε) * (Real.exp w₁'.re * ‖w₂ - w₁'‖) by ring,
        mul_nonneg c.hε_pos.le (mul_nonneg (Real.exp_pos w₁'.re).le (norm_nonneg (w₂ - w₁')))]
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hspeed 1 ⟨zero_le_one, le_rfl⟩
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel, sub_zero, mul_one, Real.norm_eq_abs] at hlip
    have hε := c.hε_le_1000
    have hmul1 : (4 * c.ε) * (Real.exp w₁'.re * ‖w₂ - w₁'‖) ≤ (4 * c.ε) * ((2 / 1000) * |Δz|) :=
      mul_le_mul_of_nonneg_left hnorm_w_le (by linarith only [c.hε_pos])
    exact hlip.trans (hmul1.trans (by nlinarith only [hε, abs_nonneg Δz]))
  have hu_diff : g₀.u w₂ - g₀.u w₁ = Δz * a 2 := by rw [hu1, hu2]; dsimp only [Δz]; ring
  constructor
  · intro hm_eq
    subst hm_eq
    have hw1'_eq : w₁' = w₁ := by simp [w₁']
    rw [hw1'_eq, hu_diff] at hu_close
    have h1 : (999 / 1000) * |Δz| ≤ |Δz * a 2| := by
      rw [abs_mul]; nlinarith only [ha2_ge, abs_nonneg Δz]
    have h0 : Δz = 0 := by
      by_contra hne; have hp : 0 < |Δz| := abs_pos.mpr hne; linarith only [h1, hu_close, hp]
    dsimp only [Δz] at h0; linarith only [h0]
  · intro hm_lt
    set n : ℕ := (m₂ - m₁).toNat
    have hn_pos : 1 ≤ n := by omega
    have hn_cast : (n : ℤ) = m₂ - m₁ := Int.toNat_of_nonneg (by omega)
    have hstep_mem : ∀ j : ℕ, j ≤ n →
        w₁ + ((j : ℤ) : ℂ) * (2 * Real.pi * I) ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N := by
      intro j hj
      have hre : (w₁ + ((j : ℤ) : ℂ) * (2 * Real.pi * I)).re = w₁.re := by
        simp only [add_re, mul_re, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat, ofReal_re,
          ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      have him : (w₁ + ((j : ℤ) : ℂ) * (2 * Real.pi * I)).im = w₁.im + (j : ℝ) * (2 * Real.pi) := by
        simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat,
          ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]; push_cast; ring
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      have hw1'_im : w₁'.im = w₁.im + (n : ℝ) * (2 * Real.pi) := by
        dsimp only [w₁']; rw [← hn_cast]
        simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, re_ofNat, im_ofNat,
          ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]; push_cast; ring
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      exact ⟨by rw [hre]; exact hw₁.1, by rw [hre]; exact hw₁.2.1,
        by rw [him]; nlinarith only [hw₁.2.2.1, hj_nn, hpi],
        by rw [him]; nlinarith only [hw₁'_mem.2.2.2, hw1'_im, hj_le, hpi]⟩
    constructor
    · intro hpos
      have hind : ∀ j : ℕ, 1 ≤ j → j ≤ n → g₀.u w₁ < g₀.u (w₁ + ((j : ℤ) : ℂ) * (2 * Real.pi * I)) := by
        intro j hj1
        induction j with
        | zero => omega
        | succ k ih =>
          intro hk
          have heq : w₁ + (((k + 1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) =
              (w₁ + ((k : ℤ) : ℂ) * (2 * Real.pi * I)) + logarithmicGraphStep := by
            unfold logarithmicGraphStep; push_cast; ring
          have hstep := hpos _ (hstep_mem k (by omega)) (by rw [← heq]; exact hstep_mem (k + 1) hk)
          unfold sublinearSepSeparation at hstep
          rw [heq]
          by_cases hk0 : k = 0
          · subst hk0; simp at hstep ⊢; linarith only [hstep]
          · linarith only [hstep, ih (by omega) (by omega)]
      have hgt0 : 0 < g₀.u w₁' - g₀.u w₁ := by
        have h := hind n hn_pos le_rfl
        have hw1'_eq : w₁' = w₁ + ((n : ℤ) : ℂ) * (2 * Real.pi * I) := by dsimp [w₁']; rw [hn_cast]
        rw [hw1'_eq]; linarith only [h]
      by_contra hle0; push Not at hle0
      have h1 : (999 / 1000) * |Δz| ≤ -(Δz * a 2) := by
        have ha : (999 / 1000) * |Δz| ≤ |Δz| * |a 2| := by nlinarith only [ha2_ge, abs_nonneg Δz]
        rw [← abs_mul, abs_of_nonpos hle0] at ha; exact ha
      have h2 : -(Δz * a 2) < (1 / 10000) * |Δz| := by
        have hsub : Δz * a 2 = (g₀.u w₁' - g₀.u w₁) + (g₀.u w₂ - g₀.u w₁') := by linarith only [hu_diff]
        linarith only [hsub, hgt0, (abs_le.mp hu_close).1]
      linarith only [h1, h2, abs_nonneg Δz]
    · intro hneg
      have hind : ∀ j : ℕ, 1 ≤ j → j ≤ n → g₀.u (w₁ + ((j : ℤ) : ℂ) * (2 * Real.pi * I)) < g₀.u w₁ := by
        intro j hj1
        induction j with
        | zero => omega
        | succ k ih =>
          intro hk
          have heq : w₁ + (((k + 1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) =
              (w₁ + ((k : ℤ) : ℂ) * (2 * Real.pi * I)) + logarithmicGraphStep := by
            unfold logarithmicGraphStep; push_cast; ring
          have hstep := hneg _ (hstep_mem k (by omega)) (by rw [← heq]; exact hstep_mem (k + 1) hk)
          unfold sublinearSepSeparation at hstep
          rw [heq]
          by_cases hk0 : k = 0
          · subst hk0; simp at hstep ⊢; linarith only [hstep]
          · linarith only [hstep, ih (by omega) (by omega)]
      have hlt0 : g₀.u w₁' - g₀.u w₁ < 0 := by
        have h := hind n hn_pos le_rfl
        have hw1'_eq : w₁' = w₁ + ((n : ℤ) : ℂ) * (2 * Real.pi * I) := by dsimp [w₁']; rw [hn_cast]
        rw [hw1'_eq]; linarith only [h]
      by_contra hge0; push Not at hge0
      have h1 : (999 / 1000) * |Δz| ≤ Δz * a 2 := by
        have ha : (999 / 1000) * |Δz| ≤ |Δz| * |a 2| := by nlinarith only [ha2_ge, abs_nonneg Δz]
        rw [← abs_mul, abs_of_nonneg hge0] at ha; exact ha
      have h2 : Δz * a 2 < (1 / 10000) * |Δz| := by
        have hsub : Δz * a 2 = (g₀.u w₁' - g₀.u w₁) + (g₀.u w₂ - g₀.u w₁') := by linarith only [hu_diff]
        linarith only [hsub, hlt0, (abs_le.mp hu_close).2]
      linarith only [h1, h2, abs_nonneg Δz]

/-- **Wide-band to exact-sheet ordering bridge**:
if `h_top` lies strictly below every wide-band horizontal sheet of `hg₀` at `p`, then `h_top` lies
strictly below `Y (g₀.Ψ w_exact) 2` for any central `w_exact ∈ Ω₀` with `Π(Y (g₀.Ψ w_exact)) = p`. -/
theorem thin_slab_sheet_lt_exact_of_wide {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ : M} {s₀ R_loc R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    {g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃}
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    (hRmin_lo : c.C * s₀ < R_min)
    (h2Rmin_lt : 2 * R_min < R_loc / (4 * c.C₂))
    {e_p p : ℂ} (he_p : ‖e_p‖ = 1)
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : p - spatialGraphProjection 0 1 (Y y₀) = (‖p - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    {w_exact : ℂ}
    (hw_ex : w_exact ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N)
    (hw_ex_proj : spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p)
    (hw_ex_lo : g₀.α + 14 * Real.pi ≤ w_exact.im)
    (hw_ex_hi : w_exact.im ≤ g₀.α + 2 * Real.pi * (part3N : ℝ) - 14 * Real.pi)
    {h_top : ℝ}
    (htop : ∀ θ₀ : ℝ,
      hg₀.α_h + 3 * Real.pi / 2 ≤ θ₀ →
      θ₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 →
      exp ((θ₀ : ℂ) * I) = e_p →
      h_top < Y y₀ 2 + hg₀.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) θ₀ p)) :
    h_top < Y (g₀.Ψ w_exact) 2 := by
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRmin : 0 < R_min := lt_trans (by nlinarith only [hC64, hs₀]) hRmin_lo
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set ρ' : ℝ := ‖p - y₀'‖
  have hρ'_lo : 28 * s₀ < ρ' := by
    have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
    linarith only [h1, hp_low]
  have hρ'_pos : 0 < ρ' := lt_trans (by positivity) hρ'_lo
  set a := g₀.T ![0, 0, 1]
  set vp_vec := g₀.T ![(p - y₀').re, (p - y₀').im, 0]
  set v_p : ℂ := ⟨vp_vec 0, vp_vec 1⟩
  have ha2_ne : a 2 ≠ 0 := by
    have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      have h1 := g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 at h1; nlinarith only [h1]
    have hsin : a 0 ^ 2 + a 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₀.htilt_g 2
      rwa [Real.sq_sqrt (by positivity)] at h
    intro h0; rw [h0] at ha_unit; nlinarith only [ha_unit, hsin]
  have hsign0 := g₀.sep_strict_sign (by omega) hs₀ (by linarith only [hC₂]) hscale₀
  -- Extract `part3N - 7` distinct sheets `w_k` of `hg₀` over `p`.
  obtain ⟨θ_base, hθb_lo, hθb_lt, hθb_exp⟩ := thin_slab_exists_angle_in_band (hg₀.α_h + 3 * Real.pi / 2) he_p
  let θ_k : Fin (part3N - 7) → ℝ := fun k => θ_base + (k.1 : ℝ) * (2 * Real.pi)
  have hθk_band : ∀ k : Fin (part3N - 7),
      hg₀.α_h + 3 * Real.pi / 2 ≤ θ_k k ∧
      θ_k k ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 ∧
      exp ((θ_k k : ℂ) * I) = e_p := by
    intro k
    have hk_le : (k.1 : ℝ) ≤ (part3N : ℝ) - 8 := by
      have h1 : k.1 + 8 ≤ part3N := by have := k.2; omega
      have h2 : ((k.1 + 8 : ℕ) : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith only [h2]
    have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
      simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    refine ⟨by dsimp [θ_k]; nlinarith only [hθb_lo, hk_nn, hpi],
      by dsimp [θ_k]; rw [hN3]; nlinarith only [hθb_lt, hk_le, hpi], ?_⟩
    dsimp [θ_k]
    rw [show ((θ_base + (k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
      (θ_base : ℂ) * I + ((k.1 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hθb_exp]
  have hp_ann : ∀ k : Fin (part3N - 7), p ∈ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc / (4 * c.C₂)) (θ_k k) := by
    intro k
    have hinv : exp (-((θ_k k : ℂ) * I)) = e_p⁻¹ := by rw [Complex.exp_neg, (hθk_band k).2.2]
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hmul : (p - y₀') * e_p⁻¹ = (ρ' : ℂ) := by
      calc (p - y₀') * e_p⁻¹ = ((ρ' : ℂ) * e_p) * e_p⁻¹ := congrArg (· * e_p⁻¹) hp_dir
        _ = (ρ' : ℂ) := by rw [mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
    exact ⟨by rw [hinv, hmul, ofReal_re]; exact hρ'_pos, by linarith only [hρ'_lo, hs₀],
      by linarith only [hp_high, h2Rmin_lt, hRmin]⟩
  let ξ_k : Fin (part3N - 7) → ℂ := fun k => thinSlabHalfLog y₀' (θ_k k) p
  let w_k : Fin (part3N - 7) → ℂ := fun k => hg₀.w_map (ξ_k k)
  have hwk_inner : ∀ k : Fin (part3N - 7),
      g₀.α + 4 * Real.pi < (w_k k).im ∧ (w_k k).im < g₀.α + 2 * Real.pi * (part3N : ℝ) - 4 * Real.pi := by
    intro k
    have hsh := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_k k) hg₀.mg_h (by positivity)
      (by linarith only [(hθk_band k).1, hpi]) (by linarith only [(hθk_band k).2.1, hpi])
    have hwin := hg₀.w_map_mem_inner hs₀ (hsh.1 p (hp_ann k))
    have hN4 : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
      simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
    have him2 : (w_k k).im < g₀.α + 4 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
      simpa [w_k, ξ_k, hN4] using hwin.2.2.2
    exact ⟨hwin.2.2.1, by linarith only [him2]⟩
  have hwk_props : ∀ k : Fin (part3N - 7),
      w_k k ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N ∧
      g₀.α + 1 / 2 < (w_k k).im ∧ (w_k k).im < g₀.α + 2 * Real.pi * (part3N : ℝ) - 1 / 2 ∧
      spatialGraphProjection 0 1 (Y (g₀.Ψ (w_k k))) = p ∧
      Y (g₀.Ψ (w_k k)) 2 = Y y₀ 2 + hg₀.u_h (ξ_k k) := by
    intro k
    have hsh := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_k k) hg₀.mg_h (by positivity)
      (by linarith only [(hθk_band k).1, hpi]) (by linarith only [(hθk_band k).2.1, hpi])
    have hξ := hsh.1 p (hp_ann k)
    have hwfull := hg₀.w_map_mem_full hs₀ hξ
    have hgr := hsh.2.2.2.2 p (hp_ann k)
    refine ⟨hwfull, by linarith only [(hwk_inner k).1, hpi3], by linarith only [(hwk_inner k).2, hpi3], ?_, ?_⟩
    · change spatialGraphProjection 0 1 (Y ((g₀.Ψ ∘ hg₀.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) (θ_k k) p))) = p
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    · simpa [w_k, ξ_k, euclideanGraph] using congrFun hgr 2
  have hmk_ex : ∀ k : Fin (part3N - 7), ∃ m : ℤ,
      |(w_k k).re - (Complex.log v_p).re| < 1 / 500 ∧
      |(w_k k).im - ((Complex.log v_p).im + (m : ℝ) * (2 * Real.pi))| < 1 / 500 := fun k =>
    (bridge_fiber_decomp hs₀ hscale₀ hg₀ hρ'_lo (hwk_props k).1 (hwk_props k).2.2.2.1).2.2.2
  let m_k : Fin (part3N - 7) → ℤ := fun k => Classical.choose (hmk_ex k)
  have hmk_spec : ∀ k, |(w_k k).re - (Complex.log v_p).re| < 1 / 500 ∧
      |(w_k k).im - ((Complex.log v_p).im + (m_k k : ℝ) * (2 * Real.pi))| < 1 / 500 :=
    fun k => Classical.choose_spec (hmk_ex k)
  obtain ⟨-, -, -, m_ex, hmex_re, hmex_im⟩ := bridge_fiber_decomp hs₀ hscale₀ hg₀ hρ'_lo hw_ex hw_ex_proj
  have hmk_inj : Function.Injective m_k := by
    intro i j hij
    have hYeq : Y (g₀.Ψ (w_k i)) 2 = Y (g₀.Ψ (w_k j)) 2 :=
      (bridge_fiber_monotone hs₀ hscale₀ hg₀ hρ'_lo (hwk_props i).1 (hwk_props j).1
        (hwk_props j).2.1 (hwk_props j).2.2.1 (hwk_props i).2.2.2.1 (hwk_props j).2.2.2.1
        (hmk_spec i).1 (hmk_spec i).2 (hmk_spec j).1 (hmk_spec j).2).1 hij
    rw [(hwk_props i).2.2.2.2, (hwk_props j).2.2.2.2] at hYeq
    have huh_eq : hg₀.u_h (ξ_k i) = hg₀.u_h (ξ_k j) := by linarith only [hYeq]
    have hstep_ξ : ∀ (a b : Fin (part3N - 7)), a.1 < b.1 → hg₀.u_h (ξ_k a) ≠ hg₀.u_h (ξ_k b) := by
      intro a b hab
      have hξ_shift : ∀ t : ℕ, (t : ℕ) ≤ b.1 - a.1 →
          ξ_k a + ((t : ℕ) : ℂ) * logarithmicGraphStep ∈
            almostFlatLogRegion (2 * s₀) (R_loc / (4 * c.C₂)) hg₀.α_h (part3N - 5) := by
        intro t ht
        let idx : Fin (part3N - 7) := ⟨a.1 + t, by have := b.2; omega⟩
        have hsh := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_k idx) hg₀.mg_h (by positivity)
          (by linarith only [(hθk_band idx).1, hpi]) (by linarith only [(hθk_band idx).2.1, hpi])
        have hξ_idx := hsh.1 p (hp_ann idx)
        have heq_ξ : ξ_k idx = ξ_k a + ((t : ℕ) : ℂ) * logarithmicGraphStep := by
          have hneg_e : exp (-((θ_k idx : ℂ) * I)) = exp (-((θ_k a : ℂ) * I)) := by
            rw [Complex.exp_neg, Complex.exp_neg, (hθk_band idx).2.2, (hθk_band a).2.2]
          dsimp only [ξ_k, thinSlabHalfLog, logarithmicGraphStep]
          rw [hneg_e, add_assoc]
          congr 1
          dsimp only [θ_k, idx]; push_cast; ring
        rwa [← heq_ξ]
      have hξ_b : ξ_k b = ξ_k a + (((b.1 - a.1 : ℕ) : ℂ)) * logarithmicGraphStep := by
        have hneg_e : exp (-((θ_k b : ℂ) * I)) = exp (-((θ_k a : ℂ) * I)) := by
          rw [Complex.exp_neg, Complex.exp_neg, (hθk_band b).2.2, (hθk_band a).2.2]
        dsimp only [ξ_k, thinSlabHalfLog, logarithmicGraphStep]
        rw [hneg_e, add_assoc]
        congr 1
        dsimp only [θ_k]
        have hsub : (b.1 : ℝ) = (a.1 : ℝ) + ((b.1 - a.1 : ℕ) : ℝ) := by
          have : b.1 = a.1 + (b.1 - a.1) := by omega
          exact_mod_cast this
        rw [hsub]; push_cast; ring
      rcases hg₀.sep_sign with hpos | hneg
      · have hind : ∀ t : ℕ, 1 ≤ t → t ≤ b.1 - a.1 → hg₀.u_h (ξ_k a) < hg₀.u_h (ξ_k a + ((t : ℕ) : ℂ) * logarithmicGraphStep) := by
          intro t ht1; induction t with
          | zero => omega
          | succ k ih =>
            intro hk
            have heq : ξ_k a + (((k + 1 : ℕ) : ℂ)) * logarithmicGraphStep =
                (ξ_k a + ((k : ℕ) : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by push_cast; ring
            have hst := hpos _ (hξ_shift k (by omega)) (by rw [← heq]; exact hξ_shift (k + 1) hk)
            unfold sublinearSepSeparation at hst; rw [heq]
            by_cases hk0 : k = 0
            · subst hk0; simp at hst ⊢; linarith only [hst]
            · linarith only [hst, ih (by omega) (by omega)]
        rw [hξ_b]; exact ne_of_lt (hind (b.1 - a.1) (by omega) le_rfl)
      · have hind : ∀ t : ℕ, 1 ≤ t → t ≤ b.1 - a.1 → hg₀.u_h (ξ_k a + ((t : ℕ) : ℂ) * logarithmicGraphStep) < hg₀.u_h (ξ_k a) := by
          intro t ht1; induction t with
          | zero => omega
          | succ k ih =>
            intro hk
            have heq : ξ_k a + (((k + 1 : ℕ) : ℂ)) * logarithmicGraphStep =
                (ξ_k a + ((k : ℕ) : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by push_cast; ring
            have hst := hneg _ (hξ_shift k (by omega)) (by rw [← heq]; exact hξ_shift (k + 1) hk)
            unfold sublinearSepSeparation at hst; rw [heq]
            by_cases hk0 : k = 0
            · subst hk0; simp at hst ⊢; linarith only [hst]
            · linarith only [hst, ih (by omega) (by omega)]
        rw [hξ_b]; exact ne_of_gt (hind (b.1 - a.1) (by omega) le_rfl)
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hstep_ξ i j hlt huh_eq).elim
    · exact Fin.ext heq
    · exact (hstep_ξ j i hgt huh_eq.symm).elim
  -- Finset pigeonhole: `∃ k₁, m_k k₁ ≤ m_ex` and `∃ k₂, m_ex ≤ m_k k₂`.
  set u_base : ℝ := (g₀.α - (Complex.log v_p).im) / (2 * Real.pi)
  set a_lo : ℤ := Int.floor u_base
  set a_hi : ℤ := a_lo + (part3N : ℤ) + 1
  have hu_lo : (a_lo : ℝ) ≤ u_base := Int.floor_le u_base
  have hu_hi : u_base < (a_lo : ℝ) + 1 := Int.lt_floor_add_one u_base
  have h2pi_u : (2 * Real.pi) * u_base = g₀.α - (Complex.log v_p).im := by
    dsimp [u_base]; field_simp [hpi.ne']
  have hmk_bounds : ∀ k : Fin (part3N - 7), a_lo + 2 ≤ m_k k ∧ m_k k ≤ a_hi - 2 := by
    intro k
    have h1 := hwk_inner k
    have h2 := abs_lt.mp (hmk_spec k).2
    constructor
    · have hgt : ((a_lo + 1 : ℤ) : ℝ) < (m_k k : ℝ) := by
        push_cast; nlinarith only [hu_lo, h2pi_u, h1.1, h2.2, hpi3]
      have : a_lo + 1 < m_k k := by exact_mod_cast hgt
      omega
    · have hlt : (m_k k : ℝ) < ((a_hi - 1 : ℤ) : ℝ) := by
        dsimp [a_hi]; push_cast; nlinarith only [hu_hi, h2pi_u, h1.2, h2.1, hpi3]
      have : m_k k < a_hi - 1 := by exact_mod_cast hlt
      omega
  have hmex_bounds : a_lo + 7 ≤ m_ex ∧ m_ex ≤ a_hi - 7 := by
    have h2 := abs_lt.mp hmex_im
    constructor
    · have hgt : ((a_lo + 6 : ℤ) : ℝ) < (m_ex : ℝ) := by
        push_cast; nlinarith only [hu_lo, h2pi_u, hw_ex_lo, h2.2, hpi3]
      have : a_lo + 6 < m_ex := by exact_mod_cast hgt
      omega
    · have hlt : (m_ex : ℝ) < ((a_hi - 6 : ℤ) : ℝ) := by
        dsimp [a_hi]; push_cast; nlinarith only [hu_hi, h2pi_u, hw_ex_hi, h2.1, hpi3]
      have : m_ex < a_hi - 6 := by exact_mod_cast hlt
      omega
  have hex_le : ∃ k₁ : Fin (part3N - 7), m_k k₁ ≤ m_ex := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ.image m_k ⊆ Finset.Icc (m_ex + 1) (a_hi - 2) := by
      intro z hz; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨by have := hall k; omega, (hmk_bounds k).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_fin, Int.card_Icc] at hcard
    have hle : ((a_hi - 2) + 1 - (m_ex + 1)).toNat ≤ part3N - 8 := by dsimp [a_hi] at *; omega
    omega
  have hex_ge : ∃ k₂ : Fin (part3N - 7), m_ex ≤ m_k k₂ := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ.image m_k ⊆ Finset.Icc (a_lo + 2) (m_ex - 1) := by
      intro z hz; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨(hmk_bounds k).1, by have := hall k; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_fin, Int.card_Icc] at hcard
    have hle : (m_ex - 1 + 1 - (a_lo + 2)).toNat ≤ part3N - 8 := by dsimp [a_hi] at *; omega
    omega
  obtain ⟨k₁, hk₁⟩ := hex_le
  obtain ⟨k₂, hk₂⟩ := hex_ge
  have htop1 : h_top < Y (g₀.Ψ (w_k k₁)) 2 := by
    rw [(hwk_props k₁).2.2.2.2]
    exact htop (θ_k k₁) (hθk_band k₁).1 (hθk_band k₁).2.1 (hθk_band k₁).2.2
  have htop2 : h_top < Y (g₀.Ψ (w_k k₂)) 2 := by
    rw [(hwk_props k₂).2.2.2.2]
    exact htop (θ_k k₂) (hθk_band k₂).1 (hθk_band k₂).2.1 (hθk_band k₂).2.2
  have hwex_mid_lo : g₀.α + 1 / 2 < w_exact.im := by linarith only [hw_ex_lo, hpi3]
  have hwex_mid_hi : w_exact.im < g₀.α + 2 * Real.pi * (part3N : ℝ) - 1 / 2 := by linarith only [hw_ex_hi, hpi3]
  have h1 := bridge_fiber_monotone hs₀ hscale₀ hg₀ hρ'_lo (hwk_props k₁).1 hw_ex hwex_mid_lo hwex_mid_hi
    (hwk_props k₁).2.2.2.1 hw_ex_proj (hmk_spec k₁).1 (hmk_spec k₁).2 hmex_re hmex_im
  have h2 := bridge_fiber_monotone hs₀ hscale₀ hg₀ hρ'_lo hw_ex (hwk_props k₂).1
    (hwk_props k₂).2.1 (hwk_props k₂).2.2.1 hw_ex_proj (hwk_props k₂).2.2.2.1
    hmex_re hmex_im (hmk_spec k₂).1 (hmk_spec k₂).2
  rcases eq_or_lt_of_le hk₁ with heq1 | hlt1
  · rw [← h1.1 heq1]; exact htop1
  · rcases eq_or_lt_of_le hk₂ with heq2 | hlt2
    · rw [h2.1 heq2]; exact htop2
    · rcases hsign0 with hpos | hneg
      · have hp1 := (h1.2 hlt1).1 hpos
        have hp2 := (h2.2 hlt2).1 hpos
        rcases lt_or_gt_of_ne ha2_ne with ha_neg | ha_pos
        · have : Y (g₀.Ψ (w_k k₂)) 2 < Y (g₀.Ψ w_exact) 2 := by nlinarith only [hp2, ha_neg]
          linarith only [htop2, this]
        · have : Y (g₀.Ψ (w_k k₁)) 2 < Y (g₀.Ψ w_exact) 2 := by nlinarith only [hp1, ha_pos]
          linarith only [htop1, this]
      · have hn1 := (h1.2 hlt1).2 hneg
        have hn2 := (h2.2 hlt2).2 hneg
        rcases lt_or_gt_of_ne ha2_ne with ha_neg | ha_pos
        · have : Y (g₀.Ψ (w_k k₁)) 2 < Y (g₀.Ψ w_exact) 2 := by nlinarith only [hn1, ha_neg]
          linarith only [htop1, this]
        · have : Y (g₀.Ψ (w_k k₂)) 2 < Y (g₀.Ψ w_exact) 2 := by nlinarith only [hn2, ha_pos]
          linarith only [htop2, this]

end TwoAxisHelicoid.HSStack
