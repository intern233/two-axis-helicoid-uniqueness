import TwoAxisHelicoid.HSStackAux

/-!
# Single-step sheet ordering Case 2a (`thin_slab_step_sheet_lt_case2a`)

Handles Case 2a of `thin_slab_step_sheet_lt`: Alt (1) with small horizontal separation
`‖y₂' - y₁'‖ ≤ 2 * s₁ + (32 / 10) * s₂` (`4 * s₁ < D`, `128 * s₂ ≤ D`, `D < c.C₄ * s₁`).

Factored into three fast sub-lemmas:
* `case2a_ray_contradiction`: rules out `Y y₂ 2 ≥ Y y₁ 2 + (4 / 5) * D` when `d₀ ≤ 2 * s₁` by
  extending a radial ray on `g₂` out to `(5 / 8) * D` inside `oh₁.SigmaMinus` and contradicting `oh₁.below_graph`.
* `case2a_vertical_neg`: establishes `Y y₂ 2 - Y y₁ 2 < -(4 / 5) * D`.
* `thin_slab_step_sheet_lt_case2a`: evaluates at `w_out = y₂' + (5 s₁ + 10 s₂) e_out` and
  propagates to `p` via `thin_slab_propagate_sheet_lt_wide`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Rules out `Y y₂ 2 - Y y₁ 2 > (4 / 5) * D` in the vertical-stacking regime `d₀ ≤ 2 * s₁` by
pushing a radial ray on `g₂.Ψ` from `r_mid = (3 / 8) * D` to `r_end = (5 / 8) * D` inside `oh₁.SigmaMinus`
and contradicting `oh₁.below_graph`. -/
private theorem case2a_ray_contradiction {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₁ y₂ : M} {s₁ s₂ R_loc₁ R_loc₂ : ℝ}
    (pair₂ : ThinSlabPairIII11 d c.C₁ c.R₁ y₂ s₂)
    {g₁ : ThinSlabPairGraph d y₁ s₁ R_loc₁ part3N c.ε c.C₂ c.C₃}
    (oh₁ : ThinSlabOtherHalfData d g₁) (hg₁ : ThinSlabHorizontalPairGraph c d g₁)
    {g₂ : ThinSlabPairGraph d y₂ s₂ R_loc₂ part3N c.ε c.C₂ c.C₃}
    (hg₂ : ThinSlabHorizontalPairGraph c d g₂)
    (hs₁ : 0 < s₁) (hscale₁ : 4 * c.C₂ * s₁ < R_loc₁) (hscale₂ : 4 * c.C₂ * s₂ < R_loc₂)
    (hy₂_sm : y₂ ∈ oh₁.SigmaMinus)
    (hfar : 4 * s₁ < dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (h128 : 128 * s₂ ≤ dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (h4D_lt₁ : 4 * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_loc₁ / (4 * c.C₂))
    (h4D_lt₂ : 4 * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_loc₂ / (4 * c.C₂))
    {e_out : ℂ} (he_out : ‖e_out‖ = 1)
    (hy₂₁_e : (spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)) * e_out⁻¹ =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ))
    (hdz_gt : (4 / 5) * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < Y y₂ 2 - Y y₁ 2) :
    False := by
  have hs₂ : 0 < s₂ := pair₂.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hN1 : 1 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hN30 : 30 ≤ part3N := part3N_ge_30
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  set D : ℝ := dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁))
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hD_pos : 0 < D := by linarith only [hfar, hs₁]
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y₂ 2 - Y y₁ 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hR1_45 : R_loc₁ / (4 * c.C₂) = (5 / 4) * (R_loc₁ / (5 * c.C₂)) := by ring
  have hy₂_not_Ehat : y₂ ∉ oh₁.Ehat := by
    intro hE
    have hbd := thin_slab_Ehat_curvature_bound g₁ oh₁ hN1 hs₁ (by linarith only [hC₂]) hscale₁
      c.hε_pos.le c.hε_le_1000 (c.hε_height_budget.trans (by norm_num)) hE
      (by linarith only [hfar, hs₁]) (by linarith only [h4D_lt₁, hR1_45, hD_pos])
    rw [pair₂.scale_eq] at hbd
    have hmul : 128 * c.C₁ ≤ D * (c.C₁ / s₂) := by
      have h1 := mul_le_mul_of_nonneg_right h128 (div_nonneg (by linarith only [hC₁]) hs₂.le)
      have h2 : 128 * s₂ * (c.C₁ / s₂) = 128 * c.C₁ := by field_simp [hs₂.ne']
      linarith only [h1, h2]
    linarith only [hbd, hmul, hC₁]
  have hball_sm : thinSlabIntrinsicClosedBall d y₂ (D / 2) ⊆ oh₁.SigmaMinus :=
    oh₁.intrinsic_ball_in_SigmaMinus y₂ hy₂_sm hy₂_not_Ehat hfar (by linarith only [h4D_lt₁, hR1_45, hD_pos])
  set v_T : Fin 3 → ℝ := g₂.T ![e_out.re, e_out.im, 0]
  set u_T : ℂ := ⟨v_T 0, v_T 1⟩
  have he2 : e_out.re ^ 2 + e_out.im ^ 2 = 1 := by
    have h := Complex.sq_norm e_out; rw [he_out, one_pow, Complex.normSq_apply] at h; linarith only [h]
  have hvT_unit : v_T 0 ^ 2 + v_T 1 ^ 2 + v_T 2 ^ 2 = 1 := by
    have h1 := g₂.mg.orthogonal ![e_out.re, e_out.im, 0] ![e_out.re, e_out.im, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
    change v_T 0 * v_T 0 + v_T 1 * v_T 1 + v_T 2 * v_T 2 = e_out.re * e_out.re + e_out.im * e_out.im at h1
    nlinarith only [h1, he2]
  have hvT2_bd : |v_T 2| ≤ 1 / 1000 := by
    set a_inv := g₂.T.symm ![0, 0, 1]
    have hainv2 : a_inv 2 = (g₂.T ![0, 0, 1]) 2 := by
      have h1 := orthogonal_symm_dot_right g₂.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
        mul_one, zero_add] at h1
      exact h1
    have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
      have h1 := orthogonal_symm g₂.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 1 at h1
      nlinarith only [h1]
    have ha_unit : (g₂.T ![0, 0, 1]) 0 ^ 2 + (g₂.T ![0, 0, 1]) 1 ^ 2 + (g₂.T ![0, 0, 1]) 2 ^ 2 = 1 := by
      have h1 := g₂.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hsin_sq : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₂.htilt_g 2
      rw [Real.sq_sqrt (by positivity)] at h
      rw [hainv2] at hainv_unit; linarith only [hainv_unit, ha_unit, h]
    have hvT2_eq : v_T 2 = e_out.re * a_inv 0 + e_out.im * a_inv 1 := by
      have hdot : v_T ⬝ᵥ ![0, 0, 1] = ![e_out.re, e_out.im, 0] ⬝ᵥ a_inv := by
        have h2 := g₂.mg.orthogonal ![e_out.re, e_out.im, 0] a_inv
        simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply] at h2
        exact h2
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, mul_one,
        zero_add, add_zero] at hdot
      exact hdot
    have hcs : v_T 2 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [hvT2_eq]
      have h1 : (e_out.re * a_inv 0 + e_out.im * a_inv 1) ^ 2 ≤
          (e_out.re ^ 2 + e_out.im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
        nlinarith only [sq_nonneg (e_out.re * a_inv 1 - e_out.im * a_inv 0)]
      rw [he2, one_mul] at h1; exact h1.trans hsin_sq
    exact abs_le_of_sq_le_sq hcs (by positivity)
  have huT_ge : 999 / 1000 ≤ ‖u_T‖ := by
    have h1 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
    have hv2sq : v_T 2 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvT2_bd 2
    nlinarith only [h1, hvT_unit, hv2sq, norm_nonneg u_T]
  have huT_pos : 0 < ‖u_T‖ := by linarith only [huT_ge]
  set e_T : ℂ := u_T / (‖u_T‖ : ℂ)
  have heT_norm : ‖e_T‖ = 1 := by
    dsimp only [e_T]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huT_pos.le, div_self huT_pos.ne']
  obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g₂.near_center
  have hθe_ex : ∃ θ_e : ℝ, g₂.α < θ_e ∧ θ_e < g₂.α + 2 * Real.pi * (part3N : ℝ) ∧
      |θ_e - θ₀| ≤ 2 * Real.pi ∧ exp ((θ_e : ℂ) * I) = e_T := by
    by_cases hlow : θ₀ ≤ g₂.α + 2 * Real.pi
    · obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band θ₀ heT_norm
      have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
      exact ⟨θ_e, by linarith only [hθ₀1, h1],
        by nlinarith only [h2, hlow, hN30', Real.pi_pos],
        by rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_pos], h3⟩
    · push Not at hlow
      obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (θ₀ - 2 * Real.pi) heT_norm
      exact ⟨θ_e, by linarith only [hlow, h1], by linarith only [h2, hθ₀2],
        by rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_pos], h3⟩
  obtain ⟨θ_e, hθe1, hθe2, hθe_close, hθe_exp⟩ := hθe_ex
  set r_mid : ℝ := (3 / 8) * D
  set r_end : ℝ := (5 / 8) * D
  have hs₂_le_mid : s₂ ≤ r_mid := by dsimp [r_mid]; linarith only [h128, hs₂]
  have hrend_lt : r_end < R_loc₂ / (2 * c.C₂) := by
    have h2 : R_loc₂ / (2 * c.C₂) = 2 * (R_loc₂ / (4 * c.C₂)) := by ring
    dsimp [r_end]; linarith only [h4D_lt₂, h2, hD_pos]
  have hqmid_sm : g₂.Ψ ((Real.log r_mid : ℂ) + (θ_e : ℂ) * I) ∈ oh₁.SigmaMinus := by
    apply hball_sm
    show thinSlabIntrinsicEDist d y₂ (g₂.Ψ ((Real.log r_mid : ℂ) + (θ_e : ℂ) * I)) ≤ ENNReal.ofReal (D / 2)
    have h1 := ThinSlabPairGraph.intrinsicEDist_angular_le g₂ hs₂ c.hε_pos.le c.hε_le_1000 (ρ := s₂) (by linarith only [hs₂])
      (by rw [lt_div_iff₀ (by linarith only [hC₂])]; nlinarith only [hscale₂, hC₂, hs₂])
      hθ₀1 hθ₀2 hθe1 hθe2
    have h2 := ThinSlabPairGraph.intrinsicEDist_radial_le g₂ hs₂ c.hε_pos.le c.hε_le_1000 (by linarith only [hs₂]) hs₂_le_mid
      (by dsimp [r_mid, r_end] at hrend_lt ⊢; linarith only [hrend_lt, hD_pos]) hθe1 hθe2
    have htri1 := thinSlabIntrinsicEDist_triangle d y₂
      (g₂.Ψ ((Real.log s₂ : ℂ) + (θ₀ : ℂ) * I)) (g₂.Ψ ((Real.log s₂ : ℂ) + (θ_e : ℂ) * I))
    have htri2 := thinSlabIntrinsicEDist_triangle d y₂
      (g₂.Ψ ((Real.log s₂ : ℂ) + (θ_e : ℂ) * I)) (g₂.Ψ ((Real.log r_mid : ℂ) + (θ_e : ℂ) * I))
    have htot : thinSlabIntrinsicEDist d y₂ (g₂.Ψ ((Real.log r_mid : ℂ) + (θ_e : ℂ) * I)) ≤
        ENNReal.ofReal (2 * s₂ + (101 / 100) * s₂ * |θ_e - θ₀| + (101 / 100) * (r_mid - s₂)) := by
      rw [ENNReal.ofReal_add (by positivity) (by linarith only [hs₂_le_mid]),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact htri2.trans (add_le_add (htri1.trans (add_le_add hdist₀ h1)) h2)
    refine htot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hang_le : (101 / 100) * s₂ * |θ_e - θ₀| ≤ (101 / 100) * s₂ * 8 :=
      mul_le_mul_of_nonneg_left (hθe_close.trans (by linarith only [Real.pi_lt_four])) (by positivity)
    dsimp [r_mid]; linarith only [hang_le, h128, hs₂, hD_pos]
  let ray : ℝ → M := fun ρ => g₂.Ψ ((Real.log ρ : ℂ) + (θ_e : ℂ) * I)
  have hray_mem : ∀ ρ ∈ Icc r_mid r_end,
      (Real.log ρ : ℂ) + (θ_e : ℂ) * I ∈ almostFlatLogRegion (s₂ / 4) (R_loc₂ / (2 * c.C₂)) g₂.α part3N := by
    intro ρ hρ
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs₂_le_mid, hs₂]),
      by simp; exact Real.log_lt_log (by linarith only [hρ.1, hs₂_le_mid, hs₂]) (lt_of_le_of_lt hρ.2 hrend_lt),
      by simpa using hθe1, by simpa using hθe2⟩
  have hray_props : ∀ ρ ∈ Icc r_mid r_end,
      (19 / 25) * D < Y (ray ρ) 2 - Y y₁ 2 ∧
      d₀ + (999 / 1000) * ρ - (1 / 25000) * D ≤ ((spatialGraphProjection 0 1 (Y (ray ρ)) - y₁') * e_out⁻¹).re ∧
      D < dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₁)) ∧
      dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₁)) < (7 / 4) * D := by
    intro ρ hρ
    set w := (Real.log ρ : ℂ) + (θ_e : ℂ) * I
    have hw := hray_mem ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith only [hs₂, hs₂_le_mid]) hρ.1
    have hw_re : Real.exp w.re = ρ := by simp [w, Real.exp_log hρ_pos]
    have hu2 := ThinSlabPairGraph.height_near_center_bound g₂ (R_in := r_end) hs₂ (by linarith only [hC₂]) hscale₂
      c.hε_pos c.hε_le_part3Eps hw (by linarith only [hs₂_le_mid, hρ.1, hρ.2]) (by rw [hw_re]; exact hρ.2)
    have hv2 := ThinSlabPairGraph.vertical_coord_dev_le g₂ hg₂.htilt_g hw
    rw [hw_re] at hv2
    have hvert_dev : |Y (ray ρ) 2 - Y y₂ 2| < (1 / 25) * D := by
      dsimp [ray, r_end] at hu2 hρ ⊢; linarith only [hv2, hu2, hρ.2, h128, hs₂, hD_pos]
    have hY_gt : (19 / 25) * D < Y (ray ρ) 2 - Y y₁ 2 := by linarith only [hdz_gt, (abs_lt.mp hvert_dev).1]
    have hdot_horiz : ((spatialGraphProjection 0 1 (Y (ray ρ)) - y₂') * e_out⁻¹).re =
        (Y (ray ρ) - Y y₂) ⬝ᵥ ![e_out.re, e_out.im, 0] := by
      have heinv : e_out⁻¹ = starRingEnd ℂ e_out := by
        have hmul : e_out * starRingEnd ℂ e_out = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_out]; norm_num
        exact inv_eq_of_mul_eq_one_right hmul
      rw [heinv, mul_re, Complex.conj_re, Complex.conj_im, sub_re, sub_im]
      simp [dotProduct, Fin.sum_univ_three, y₂', spatialGraphProjection]
    have hdot_T : (Y (ray ρ) - Y y₂) ⬝ᵥ ![e_out.re, e_out.im, 0] = ρ * ‖u_T‖ + g₂.u w * v_T 2 := by
      have h1 := (g₂.mg.orthogonal (Y (ray ρ) - Y y₂) ![e_out.re, e_out.im, 0]).symm
      rw [g₂.mg.graph w hw] at h1
      have hexp_w : exp w = (ρ : ℂ) * e_T := by
        dsimp [w]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos, hθe_exp]
      have hre_eT : (exp w).re * v_T 0 + (exp w).im * v_T 1 = ρ * ‖u_T‖ := by
        rw [hexp_w]
        have hu_eq : e_T.re * v_T 0 + e_T.im * v_T 1 = ‖u_T‖ := by
          have h1 : e_T.re = v_T 0 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_re]
          have h2 : e_T.im = v_T 1 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_im]
          have h3 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
          rw [h1, h2]; field_simp [huT_pos.ne']; linarith only [h3]
        simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
        linarith only [show ρ * e_T.re * v_T 0 + ρ * e_T.im * v_T 1 = ρ * (e_T.re * v_T 0 + e_T.im * v_T 1) by ring,
          congrArg (ρ * ·) hu_eq]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 ⊢
      change _ = (exp w).re * v_T 0 + (exp w).im * v_T 1 + g₂.u w * v_T 2 at h1
      rw [hre_eT] at h1; exact h1
    have hgu_bd : |g₂.u w| < (1 / 25) * D := by dsimp [r_end] at hu2; linarith only [hu2, h128, hs₂, hD_pos]
    have hhoriz_ge : d₀ + (999 / 1000) * ρ - (1 / 25000) * D ≤
        ((spatialGraphProjection 0 1 (Y (ray ρ)) - y₁') * e_out⁻¹).re := by
      have hsplit : (spatialGraphProjection 0 1 (Y (ray ρ)) - y₁') * e_out⁻¹ =
          (d₀ : ℂ) + (spatialGraphProjection 0 1 (Y (ray ρ)) - y₂') * e_out⁻¹ := by
        rw [show spatialGraphProjection 0 1 (Y (ray ρ)) - y₁' =
          (y₂' - y₁') + (spatialGraphProjection 0 1 (Y (ray ρ)) - y₂') by ring, add_mul, hy₂₁_e]
      rw [hsplit, add_re, ofReal_re, hdot_horiz, hdot_T]
      have hprod : |g₂.u w * v_T 2| ≤ (1 / 25000) * D := by
        rw [abs_mul]; nlinarith only [hgu_bd, hvT2_bd, abs_nonneg (g₂.u w), abs_nonneg (v_T 2), hD_pos]
      have h1 : (999 / 1000) * ρ ≤ ρ * ‖u_T‖ := by nlinarith only [huT_ge, hρ_pos]
      linarith only [h1, (abs_le.mp hprod).1]
    have hdist_gt : D < dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₁)) := by
      have hnorm_h : d₀ + (37 / 100) * D ≤ ‖spatialGraphProjection 0 1 (Y (ray ρ)) - y₁'‖ := by
        have h1 : ‖spatialGraphProjection 0 1 (Y (ray ρ)) - y₁'‖ =
            ‖(spatialGraphProjection 0 1 (Y (ray ρ)) - y₁') * e_out⁻¹‖ := by
          rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
        have hρ_lo : (3 / 8) * D ≤ ρ := hρ.1
        have h2 : d₀ + (37 / 100) * D ≤ ((spatialGraphProjection 0 1 (Y (ray ρ)) - y₁') * e_out⁻¹).re := by
          linarith only [hhoriz_ge, hρ_lo, hD_pos]
        rw [h1]; exact h2.trans (Complex.re_le_norm _)
      have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (ray ρ)) (Q := Y y₁)
      have hdz_le : Y y₂ 2 - Y y₁ 2 ≤ D := by nlinarith only [hD_sq, sq_nonneg d₀, hD_pos]
      have h1 : (d₀ + (37 / 100) * D) ^ 2 ≤ ‖spatialGraphProjection 0 1 (Y (ray ρ)) - y₁'‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith only [norm_nonneg (y₂' - y₁'), hD_pos]) hnorm_h 2
      have h2 : ((Y y₂ 2 - Y y₁ 2) - (1 / 25) * D) ^ 2 ≤ (Y (ray ρ) 2 - Y y₁ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hdz_gt, hD_pos]) (by linarith only [(abs_lt.mp hvert_dev).1]) 2
      have hdsq_gt : D ^ 2 < dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₁)) ^ 2 := by
        nlinarith only [hsq, h1, h2, hD_sq, hdz_le, norm_nonneg (y₂' - y₁'), hD_pos]
      nlinarith only [hdsq_gt, dist_nonneg (x := coordinateToEuclidean (Y (ray ρ))) (y := coordinateToEuclidean (Y y₁)), hD_pos]
    have hdist_lt_74 : dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₁)) < (7 / 4) * D := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₂))
        (coordinateToEuclidean (Y y₁))
      have hdsq2 := ThinSlabPairGraph.dist_sq_eq g₂ hw; rw [hw_re] at hdsq2
      have hd2_lt : dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₂)) < (3 / 4) * D := by
        have hsq : dist (coordinateToEuclidean (Y (ray ρ))) (coordinateToEuclidean (Y y₂)) ^ 2 < ((3 / 4) * D) ^ 2 := by
          have hgu2 : g₂.u w ^ 2 ≤ ((1 / 25) * D) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgu_bd.le 2
          have hρ2 : ρ ^ 2 ≤ ((5 / 8) * D) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ.2 2
          nlinarith only [hdsq2, hgu2, hρ2, hD_pos]
        nlinarith only [hsq, dist_nonneg (x := coordinateToEuclidean (Y (ray ρ))) (y := coordinateToEuclidean (Y y₂)), hD_pos]
      linarith only [htri, hd2_lt]
    exact ⟨hY_gt, hhoriz_ge, hdist_gt, hdist_lt_74⟩
  have hray_cont : ContinuousOn ray (Icc r_mid r_end) := by
    have hmap : ContinuousOn (fun ρ : ℝ => (Real.log ρ : ℂ) + (θ_e : ℂ) * I) (Icc r_mid r_end) := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith only [hs₂, hs₂_le_mid]) hρ.1
      exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hρ_pos.ne')).add continuousAt_const).continuousWithinAt
    exact g₂.mg.continuous.comp hmap hray_mem
  have hray_sub_sm : ray '' Icc r_mid r_end ⊆ oh₁.SigmaMinus := by
    apply thinSlab_subset_open_of_isPreconnected_disjoint_frontier
      (isPreconnected_Icc.image ray hray_cont) oh₁.open_SigmaMinus
      ⟨r_mid, ⟨le_rfl, by dsimp [r_mid, r_end]; linarith only [hD_pos]⟩, rfl⟩ hqmid_sm
    rintro _ ⟨ρ, hρ, rfl⟩ hfr
    obtain ⟨hY_gt, _, hdist_gt, hdist_lt_74⟩ := hray_props ρ hρ
    have hcore := oh₁.frontier_sub_core (ray ρ) hfr (by linarith only [hdist_lt_74, h4D_lt₁, hR1_45, hD_pos])
    rcases hcore with hcl_g | hcl_4
    · let U_hi : Set M := {q : M | dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₁)) < (9 / 5) * D ∧
        (1 / 2) * D < Y q 2 - Y y₁ 2}
      have hU_open : IsOpen U_hi :=
        (isOpen_lt ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
          continuous_const).inter
          (isOpen_lt continuous_const (((continuous_apply 2).comp d.closedEmbedding.continuous).sub continuous_const))
      obtain ⟨q', hq'U, hq'g⟩ := mem_closure_iff.mp hcl_g U_hi hU_open
        ⟨by linarith only [hdist_lt_74, hD_pos], by linarith only [hY_gt, hD_pos]⟩
      have hcast2 : ((part3N - 2 : ℕ) : ℝ) = (part3N : ℝ) - 2 := by
        simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ part3N by omega)
      have hcast4 : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
        simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
      rcases hq'g with ⟨w₁, hw₁_in, rfl⟩ | ⟨w₂, hw₂_in, rfl⟩
      · have hw₁ : w₁ ∈ almostFlatLogRegion (s₁ / 4) (R_loc₁ / (2 * c.C₂)) g₁.α part3N :=
          ⟨hw₁_in.1, hw₁_in.2.1, by linarith only [hw₁_in.2.2.1, Real.pi_pos],
            by have h2 : w₁.im < g₁.α + 2 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 2) := by
                simpa [hcast2] using hw₁_in.2.2.2
               linarith only [h2, Real.pi_pos]⟩
        have hq'd : dist (coordinateToEuclidean (Y (g₁.Ψ w₁))) (coordinateToEuclidean (Y y₁)) < (9 / 5) * D := hq'U.1
        have hq'y : (1 / 2) * D < Y (g₁.Ψ w₁) 2 - Y y₁ 2 := hq'U.2
        have hw₁_re : Real.exp w₁.re ≤ (9 / 5) * D := by
          have hdsq := ThinSlabPairGraph.dist_sq_eq g₁ hw₁
          nlinarith only [hdsq, hq'd, dist_nonneg (x := coordinateToEuclidean (Y (g₁.Ψ w₁))) (y := coordinateToEuclidean (Y y₁)),
            Real.exp_pos w₁.re, sq_nonneg (g₁.u w₁), hD_pos]
        have hv1 := ThinSlabPairGraph.vertical_coord_dev_le g₁ hg₁.htilt_g hw₁
        have hu1 := ThinSlabPairGraph.height_near_center_bound g₁ hs₁ (by linarith only [hC₂]) hscale₁
          c.hε_pos c.hε_le_part3Eps hw₁ (by linarith only [hfar, hs₁]) hw₁_re
        linarith only [(abs_le.mp hv1).2, hu1, hw₁_re, hq'y, hfar, hD_pos]
      · have hw₂ : w₂ ∈ almostFlatLogRegion (3 * s₁ / 4) (R_loc₁ / (4 * c.C₂)) oh₁.α₂ (part3N - 2) :=
          ⟨hw₂_in.1, hw₂_in.2.1, by linarith only [hw₂_in.2.2.1, Real.pi_pos],
            by have h2 : w₂.im < oh₁.α₂ + 2 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
                simpa [hcast4] using hw₂_in.2.2.2
               rw [hcast2]; linarith only [h2, Real.pi_pos]⟩
        have hq'd : dist (coordinateToEuclidean (Y (oh₁.Ψ₂ w₂))) (coordinateToEuclidean (Y y₁)) < (9 / 5) * D := hq'U.1
        have hq'y : (1 / 2) * D < Y (oh₁.Ψ₂ w₂) 2 - Y y₁ 2 := hq'U.2
        have hw₂_re : Real.exp w₂.re ≤ (9 / 5) * D := by
          have hdsq : dist (coordinateToEuclidean (Y (oh₁.Ψ₂ w₂))) (coordinateToEuclidean (Y y₁)) ^ 2 =
              Real.exp w₂.re ^ 2 + oh₁.u₂ w₂ ^ 2 := by
            rw [dist_eq_norm, ← map_sub, ← orthogonal_coord_norm_eq g₁.mg.orthogonal, oh₁.mg₂.graph w₂ hw₂,
              ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
              star_trivial]
            have hexp : (exp w₂).re ^ 2 + (exp w₂).im ^ 2 = Real.exp w₂.re ^ 2 := by
              have h1 : ‖exp w₂‖ ^ 2 = (exp w₂).re ^ 2 + (exp w₂).im ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; ring
              rw [← h1, Complex.norm_exp]
            simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            linarith only [hexp, show (exp w₂).re * (exp w₂).re + (exp w₂).im * (exp w₂).im +
              oh₁.u₂ w₂ * oh₁.u₂ w₂ = ((exp w₂).re ^ 2 + (exp w₂).im ^ 2) + oh₁.u₂ w₂ ^ 2 by ring]
          nlinarith only [hdsq, hq'd, dist_nonneg (x := coordinateToEuclidean (Y (oh₁.Ψ₂ w₂))) (y := coordinateToEuclidean (Y y₁)),
            Real.exp_pos w₂.re, sq_nonneg (oh₁.u₂ w₂), hD_pos]
        have hv2 := ThinSlabOtherHalfData.second_graph_vertical_dev_le oh₁ hs₁ (by linarith only [hC₂]) hscale₁
          c.hε_pos c.hε_le_part3Eps hg₁.htilt_g hw₂ (by linarith only [hfar, hs₁]) hw₂_re
        linarith only [(abs_le.mp hv2).2, hq'y, hfar, hD_pos]
    · let U_far : Set M := {q : M | 4 * s₁ < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₁))}
      have hU_open : IsOpen U_far :=
        isOpen_lt continuous_const ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
      obtain ⟨q', hq'U, hq'4⟩ := mem_closure_iff.mp hcl_4 U_far hU_open (lt_trans hfar hdist_gt)
      have hgt4 : 4 * s₁ < dist (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y y₁)) := hq'U
      have hlt4 : dist (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y y₁)) < 4 * s₁ :=
        mem_ball.mp (connectedComponentIn_subset _ _ hq'4).2
      linarith only [hgt4, hlt4]
  have hrend_mem : r_end ∈ Icc r_mid r_end := ⟨by dsimp [r_mid, r_end]; linarith only [hD_pos], le_rfl⟩
  have hqend_sm : ray r_end ∈ oh₁.SigmaMinus := hray_sub_sm ⟨r_end, hrend_mem, rfl⟩
  obtain ⟨hY_gt, hhoriz_end, hdist_gt, hdist_lt_74⟩ := hray_props r_end hrend_mem
  set p_end := spatialGraphProjection 0 1 (Y (ray r_end))
  have hp_norm_gt : (3 / 5) * D < ‖p_end - y₁'‖ := by
    have hnorm_eq : ‖p_end - y₁'‖ = ‖(p_end - y₁') * e_out⁻¹‖ := by
      rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [hnorm_eq]
    exact lt_of_lt_of_le (by dsimp [r_end] at hhoriz_end; linarith only [hhoriz_end, norm_nonneg (y₂' - y₁'), hD_pos])
      (Complex.re_le_norm _)
  have hp_norm_pos : 0 < ‖p_end - y₁'‖ := lt_trans (by positivity) hp_norm_gt
  have hp_norm_lt : ‖p_end - y₁'‖ < (7 / 4) * D :=
    lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y (ray r_end)) (Y y₁)) hdist_lt_74
  set e_q : ℂ := (p_end - y₁') / (‖p_end - y₁'‖ : ℂ)
  have heq_norm : ‖e_q‖ = 1 := by
    dsimp only [e_q]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp_norm_pos.le, div_self hp_norm_pos.ne']
  obtain ⟨α₁, hα1_lo, hα1_lt, hα1_exp⟩ :=
    thin_slab_exists_angle_in_band (hg₁.α_h + Real.pi / 2) heq_norm
  have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hα1_hi : α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    rw [hN3]; have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
    nlinarith only [hα1_lt, hN30', Real.pi_pos]
  have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα1_lo hα1_hi
  have hp_ann : p_end ∈ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
    have hinv : exp (-((α₁ : ℂ) * I)) = e_q⁻¹ := by rw [Complex.exp_neg, hα1_exp]
    have hmul : (p_end - y₁') * e_q⁻¹ = (‖p_end - y₁'‖ : ℂ) := by
      dsimp only [e_q]; have hne : p_end - y₁' ≠ 0 := norm_pos_iff.mp hp_norm_pos
      field_simp [hne, hp_norm_pos.ne']
    exact ⟨by rw [hinv, hmul, ofReal_re]; exact hp_norm_pos,
      by linarith only [hp_norm_gt, hfar, hs₁], by linarith only [hp_norm_lt, h4D_lt₁, hD_pos]⟩
  have hξ₁ := hsh1.1 p_end hp_ann
  have hw₁_in := hg₁.w_map_mem_inner hs₁ hξ₁
  have hw₁ := hg₁.w_map_mem_full hs₁ hξ₁
  have hgr1 := hsh1.2.2.2.2 p_end hp_ann
  have hproj : spatialGraphProjection 0 1 (Y (ray r_end)) =
      spatialGraphProjection 0 1 (Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ p_end)))) := by
    change p_end = spatialGraphProjection 0 1 (Y ((g₁.Ψ ∘ hg₁.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ p_end)))
    rw [hgr1, thinSlabHorizProj_euclideanGraph]
  have hbelow := oh₁.below_graph (hg₁.htilt_g.trans (by norm_num)) (ray r_end) hqend_sm
    (lt_trans hfar hdist_gt) _ hw₁_in hproj
  have hnorm_e : ‖exp (-((α₁ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hξ₁_re : Real.exp (thinSlabHalfLog y₁' α₁ p_end).re = ‖p_end - y₁'‖ := by
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
    exact Real.exp_log hp_norm_pos
  have hw₁_re : Real.exp (hg₁.w_map (thinSlabHalfLog y₁' α₁ p_end)).re ≤ 2 * D := by
    have h1 := thin_slab_horizontal_re_bound hg₁ hs₁ hξ₁
    rw [hξ₁_re] at h1; linarith only [h1, hp_norm_lt, hD_pos]
  have hv1 := ThinSlabPairGraph.vertical_coord_dev_le g₁ hg₁.htilt_g hw₁
  have hu1 := ThinSlabPairGraph.height_near_center_bound g₁ hs₁ (by linarith only [hC₂]) hscale₁
    c.hε_pos c.hε_le_part3Eps hw₁ (by linarith only [hfar, hs₁]) hw₁_re
  linarith only [hbelow, (abs_le.mp hv1).2, hu1, hw₁_re, hY_gt, hfar, hD_pos]

/-- In Case 2a, `y₂` lies strictly below `y₁` by more than `(4 / 5) * D`. -/
private theorem case2a_vertical_neg {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₁ y₂ : M} {s₁ s₂ R_loc₁ R_loc₂ : ℝ}
    (pair₂ : ThinSlabPairIII11 d c.C₁ c.R₁ y₂ s₂)
    {g₁ : ThinSlabPairGraph d y₁ s₁ R_loc₁ part3N c.ε c.C₂ c.C₃}
    (oh₁ : ThinSlabOtherHalfData d g₁) (hg₁ : ThinSlabHorizontalPairGraph c d g₁)
    {g₂ : ThinSlabPairGraph d y₂ s₂ R_loc₂ part3N c.ε c.C₂ c.C₃}
    (hg₂ : ThinSlabHorizontalPairGraph c d g₂)
    (hs₁ : 0 < s₁) (hscale₁ : 4 * c.C₂ * s₁ < R_loc₁) (hscale₂ : 4 * c.C₂ * s₂ < R_loc₂)
    (hy₂_sm : y₂ ∈ oh₁.SigmaMinus)
    (hfar : 4 * s₁ < dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (h128 : 128 * s₂ ≤ dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (hd₀_le : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ ≤
      2 * s₁ + (32 / 10) * s₂)
    (h4D_lt₁ : 4 * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_loc₁ / (4 * c.C₂))
    (h4D_lt₂ : 4 * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_loc₂ / (4 * c.C₂))
    {e_out : ℂ} (he_out : ‖e_out‖ = 1)
    (hy₂₁_e : (spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)) * e_out⁻¹ =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ)) :
    Y y₂ 2 - Y y₁ 2 < -(4 / 5) * dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) := by
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hN30 : 30 ≤ part3N := part3N_ge_30
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  set D : ℝ := dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁))
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hD_pos : 0 < D := by linarith only [hfar, hs₁]
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y₂ 2 - Y y₁ 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hdz_gt : (4 / 5) * D < |Y y₂ 2 - Y y₁ 2| := by
    have hd₀_bd : d₀ < (21 / 40) * D := by linarith only [hd₀_le, hfar, h128]
    have hd₀_sq : d₀ ^ 2 < ((21 / 40) * D) ^ 2 := by nlinarith only [hd₀_bd, norm_nonneg (y₂' - y₁'), hD_pos]
    have hsq : ((4 / 5) * D) ^ 2 < |Y y₂ 2 - Y y₁ 2| ^ 2 := by rw [sq_abs]; nlinarith only [hD_sq, hd₀_sq, hD_pos]
    nlinarith only [hsq, abs_nonneg (Y y₂ 2 - Y y₁ 2), hD_pos]
  rcases lt_or_ge (Y y₂ 2 - Y y₁ 2) 0 with hlt | hge
  · rw [abs_of_neg hlt] at hdz_gt; linarith only [hdz_gt]
  · exfalso
    rw [abs_of_nonneg hge] at hdz_gt
    by_cases hd2s : 2 * s₁ < d₀
    · obtain ⟨α₁, hα1_lo, hα1_lt, hα1_exp⟩ :=
        thin_slab_exists_angle_in_band (hg₁.α_h + Real.pi / 2) he_out
      have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
        simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
      have hα1_hi : α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
        rw [hN3]; have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
        nlinarith only [hα1_lt, hN30', Real.pi_pos]
      have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα1_lo hα1_hi
      have hy₂'_ann : y₂' ∈ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
        have hinv : exp (-((α₁ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα1_exp]
        have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, norm_nonneg (y₂' - y₁'), hD_pos, sq_nonneg (Y y₂ 2 - Y y₁ 2)]
        exact ⟨by rw [hinv, hy₂₁_e, ofReal_re]; linarith only [hd2s, hs₁], hd2s, by linarith only [hd₀_le_D, h4D_lt₁, hD_pos]⟩
      have hξ₁ := hsh1.1 y₂' hy₂'_ann
      have hw₁_in := hg₁.w_map_mem_inner hs₁ hξ₁
      have hw₁ := hg₁.w_map_mem_full hs₁ hξ₁
      have hgr1 := hsh1.2.2.2.2 y₂' hy₂'_ann
      have hproj : spatialGraphProjection 0 1 (Y y₂) =
          spatialGraphProjection 0 1 (Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ y₂')))) := by
        change y₂' = spatialGraphProjection 0 1 (Y ((g₁.Ψ ∘ hg₁.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ y₂')))
        rw [hgr1, thinSlabHorizProj_euclideanGraph]
      have hbelow := oh₁.below_graph (hg₁.htilt_g.trans (by norm_num)) y₂ hy₂_sm hfar _ hw₁_in hproj
      have hnorm_e : ‖exp (-((α₁ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
      have hξ₁_re : Real.exp (thinSlabHalfLog y₁' α₁ y₂').re = d₀ := by
        simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
          mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
        exact Real.exp_log (lt_trans (by positivity) hd2s)
      have hw₁_re : Real.exp (hg₁.w_map (thinSlabHalfLog y₁' α₁ y₂')).re ≤ (11 / 10) * D := by
        have h1 := thin_slab_horizontal_re_bound hg₁ hs₁ hξ₁
        rw [hξ₁_re] at h1
        have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, norm_nonneg (y₂' - y₁'), hD_pos, sq_nonneg (Y y₂ 2 - Y y₁ 2)]
        linarith only [h1, hd₀_le_D]
      have hv1 := ThinSlabPairGraph.vertical_coord_dev_le g₁ hg₁.htilt_g hw₁
      have hu1 := ThinSlabPairGraph.height_near_center_bound g₁ hs₁ (by linarith only [hC₂]) hscale₁
        c.hε_pos c.hε_le_part3Eps hw₁ (by linarith only [hfar, hs₁]) hw₁_re
      linarith only [hbelow, (abs_le.mp hv1).2, hu1, hw₁_re, hdz_gt, hfar, hD_pos]
    · exact case2a_ray_contradiction pair₂ oh₁ hg₁ hg₂ hs₁ hscale₁ hscale₂ hy₂_sm
        hfar h128 h4D_lt₁ h4D_lt₂ he_out hy₂₁_e hdz_gt

/-- **Case 2a of `thin_slab_step_sheet_lt`**: Alt (1) with small horizontal separation
`‖y₂' - y₁'‖ ≤ 2 * s₁ + (32 / 10) * s₂`. -/
theorem thin_slab_step_sheet_lt_case2a {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ y₁ y₂ : M} {s₁ s₂ R_loc₁ R_loc₂ R_min : ℝ}
    (pair₂ : ThinSlabPairIII11 d c.C₁ c.R₁ y₂ s₂)
    {g₁ : ThinSlabPairGraph d y₁ s₁ R_loc₁ part3N c.ε c.C₂ c.C₃}
    (oh₁ : ThinSlabOtherHalfData d g₁) (hg₁ : ThinSlabHorizontalPairGraph c d g₁)
    {g₂ : ThinSlabPairGraph d y₂ s₂ R_loc₂ part3N c.ε c.C₂ c.C₃}
    (hg₂ : ThinSlabHorizontalPairGraph c d g₂)
    (hs₁ : 0 < s₁) (hRmin : 0 < R_min)
    (hy₁_R : ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hy₂_R : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hs₁_R : s₁ < R_min / 32) (hs₂_R : s₂ < R_min / 32)
    (hRout₁ : 2 * R_min < R_loc₁ / (4 * c.C₂))
    (hRout₂ : 2 * R_min < R_loc₂ / (4 * c.C₂))
    (hscale₁ : 4 * c.C₂ * s₁ < R_loc₁) (hscale₂ : 4 * c.C₂ * s₂ < R_loc₂)
    (hy₂_sm : y₂ ∈ oh₁.SigmaMinus)
    (hD_R : dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_min / 2)
    (hfar : 4 * s₁ < dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (h128 : 128 * s₂ ≤ dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (hd₀_le : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ ≤
      2 * s₁ + (32 / 10) * s₂)
    {e_p p : ℂ} (he_p : ‖e_p‖ = 1)
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : p - spatialGraphProjection 0 1 (Y y₀) = (‖p - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    {θ₁ θ₂ : ℝ}
    (hθ₁_lo : hg₁.α_h + 3 * Real.pi / 2 ≤ θ₁)
    (hθ₁_hi : θ₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2)
    (hθ₂_lo : hg₂.α_h + 3 * Real.pi / 2 ≤ θ₂)
    (hθ₂_hi : θ₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2)
    (hθ₁_exp : exp ((θ₁ : ℂ) * I) = e_p) (hθ₂_exp : exp ((θ₂ : ℂ) * I) = e_p) :
    Y y₂ 2 + hg₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ₂ p) <
    Y y₁ 2 + hg₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ₁ p) := by
  have hs₂ : 0 < s₂ := pair₂.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  set D : ℝ := dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁))
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have h4D_lt₁ : 4 * D < R_loc₁ / (4 * c.C₂) := by linarith only [hD_R, hRout₁]
  have h4D_lt₂ : 4 * D < R_loc₂ / (4 * c.C₂) := by linarith only [hD_R, hRout₂]
  set e_out : ℂ := if y₂' = y₁' then 1 else (y₂' - y₁') / (d₀ : ℂ)
  have he_out : ‖e_out‖ = 1 := by
    dsimp only [e_out]; split_ifs with h
    · simp
    · have hp : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
  have he_out_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
  have hy₂₁_e : (y₂' - y₁') * e_out⁻¹ = (d₀ : ℂ) := by
    dsimp only [e_out]; split_ifs with h
    · simp [d₀, h]
    · have hne : y₂' - y₁' ≠ 0 := sub_ne_zero.mpr h
      have hp : 0 < d₀ := norm_pos_iff.mpr hne
      field_simp [hne, hp.ne']
  have hneg : Y y₂ 2 - Y y₁ 2 < -(4 / 5) * D :=
    case2a_vertical_neg pair₂ oh₁ hg₁ hg₂ hs₁ hscale₁ hscale₂ hy₂_sm hfar h128 hd₀_le h4D_lt₁ h4D_lt₂ he_out hy₂₁_e
  set r_out : ℝ := 5 * s₁ + 10 * s₂
  set w_out : ℂ := y₂' + (r_out : ℂ) * e_out
  have hw_out2_eq : (w_out - y₂') * e_out⁻¹ = (r_out : ℂ) := by
    dsimp only [w_out]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ he_out_ne, mul_one]
  have hw_out1_eq : (w_out - y₁') * e_out⁻¹ = ((d₀ + r_out : ℝ) : ℂ) := by
    rw [show w_out - y₁' = (y₂' - y₁') + (w_out - y₂') by ring, add_mul, hy₂₁_e, hw_out2_eq]; push_cast; ring
  have hw_out1 : 2 * s₁ < ((w_out - y₁') * e_out⁻¹).re := by
    rw [hw_out1_eq, ofReal_re]; dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁, hs₂]
  have hw_out2 : 2 * s₂ < ((w_out - y₂') * e_out⁻¹).re := by
    rw [hw_out2_eq, ofReal_re]; dsimp [r_out]; linarith only [hs₁, hs₂]
  have hw_out_R : ‖w_out - y₀'‖ < (7 / 4) * R_min := by
    have htri := norm_add_le (w_out - y₂') (y₂' - y₀')
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖w_out - y₂'‖ = r_out := by
      dsimp only [w_out]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [r_out]; positivity), he_out, mul_one]
    dsimp [r_out] at h1; linarith only [htri, h1, hy₂_R, hs₁_R, hs₂_R, hRmin]
  refine thin_slab_propagate_sheet_lt_wide hg₁ hg₂ hs₁ hs₂ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
    he_out he_p hw_out1 hw_out2 hw_out_R hp_low hp_high hp_dir
    hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp ?_
  intro α₁ α₂ hα11 hα12 hα21 hα22 hα1e hα2e
  have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα11 hα12
  have hsh2 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₂.mg_h (by positivity) hα21 hα22
  have hnorm1 : ‖w_out - y₁'‖ = d₀ + r_out := by
    have h1 : ‖w_out - y₁'‖ = ‖(w_out - y₁') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [h1, hw_out1_eq, Complex.norm_real, Real.norm_of_nonneg (by dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁, hs₂])]
  have hnorm2 : ‖w_out - y₂'‖ = r_out := by
    have h1 : ‖w_out - y₂'‖ = ‖(w_out - y₂') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [h1, hw_out2_eq, Complex.norm_real, Real.norm_of_nonneg (by dsimp [r_out]; positivity)]
  have hw_ann1 : w_out ∈ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
    have hinv : exp (-((α₁ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα1e]
    exact ⟨by rw [hinv, hw_out1_eq, ofReal_re]; dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁, hs₂],
      by rw [hnorm1]; dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁, hs₂],
      by rw [hnorm1]; dsimp [r_out]; linarith only [hd₀_le, hs₁_R, hs₂_R, hRout₁, hRmin]⟩
  have hw_ann2 : w_out ∈ thinSlabHalfAnnulus y₂' (2 * s₂) (R_loc₂ / (4 * c.C₂)) α₂ := by
    have hinv : exp (-((α₂ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα2e]
    exact ⟨by rw [hinv, hw_out2_eq, ofReal_re]; dsimp [r_out]; positivity,
      by rw [hnorm2]; dsimp [r_out]; linarith only [hs₁, hs₂],
      by rw [hnorm2]; dsimp [r_out]; linarith only [hs₁_R, hs₂_R, hRout₂, hRmin]⟩
  have hξ₁ := hsh1.1 w_out hw_ann1
  have hξ₂ := hsh2.1 w_out hw_ann2
  have hw₁ := hg₁.w_map_mem_full hs₁ hξ₁
  have hw₂ := hg₂.w_map_mem_full hs₂ hξ₂
  have hre1 : Real.exp (hg₁.w_map (thinSlabHalfLog y₁' α₁ w_out)).re ≤ 8 * s₁ + 15 * s₂ := by
    have h := thin_slab_horizontal_re_bound hg₁ hs₁ hξ₁
    have hnorm_e : ‖exp (-((α₁ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξre : Real.exp (thinSlabHalfLog y₁' α₁ w_out).re = d₀ + r_out := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm1]
      exact Real.exp_log (by dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁, hs₂])
    rw [hξre] at h; dsimp [r_out] at h; linarith only [h, hd₀_le, hs₁, hs₂]
  have hre2 : Real.exp (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)).re ≤ 6 * s₁ + 11 * s₂ := by
    have h := thin_slab_horizontal_re_bound hg₂ hs₂ hξ₂
    have hnorm_e : ‖exp (-((α₂ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξre : Real.exp (thinSlabHalfLog y₂' α₂ w_out).re = r_out := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm2]
      exact Real.exp_log (by dsimp [r_out]; positivity)
    rw [hξre] at h; dsimp [r_out] at h; linarith only [h, hs₁, hs₂]
  have hv1 := ThinSlabPairGraph.vertical_coord_dev_le g₁ hg₁.htilt_g hw₁
  have hu1 := ThinSlabPairGraph.height_near_center_bound g₁ hs₁ (by linarith only [hC₂]) hscale₁
    c.hε_pos c.hε_le_part3Eps hw₁ (by linarith only [hs₁, hs₂]) hre1
  have hv2 := ThinSlabPairGraph.vertical_coord_dev_le g₂ hg₂.htilt_g hw₂
  have hu2 := ThinSlabPairGraph.height_near_center_bound g₂ hs₂ (by linarith only [hC₂]) hscale₂
    c.hε_pos c.hε_le_part3Eps hw₂ (by linarith only [hs₁, hs₂]) hre2
  have hY1 : Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ w_out))) 2 = Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_out) := by
    have hgr := hsh1.2.2.2.2 w_out hw_ann1; simpa [euclideanGraph] using congrFun hgr 2
  have hY2 : Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out))) 2 = Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_out) := by
    have hgr := hsh2.2.2.2.2 w_out hw_ann2; simpa [euclideanGraph] using congrFun hgr 2
  rw [hY1] at hv1; rw [hY2] at hv2
  linarith only [(abs_le.mp hv1).1, (abs_le.mp hv2).2, hu1, hu2, hre1, hre2, hneg, hfar, h128, hs₁, hs₂]

end TwoAxisHelicoid.HSStack
