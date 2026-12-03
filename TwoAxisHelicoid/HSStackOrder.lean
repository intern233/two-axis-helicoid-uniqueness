import TwoAxisHelicoid.HSStackC5
import TwoAxisHelicoid.HSStackBridge
import TwoAxisHelicoid.HSStackUTS

/-!
# Node C2: Lower-half ordering below the stack and conical decay (`(III.2.2)`)

Proves `thin_slab_below_stack_and_cone`: for any pair `(y, t)` inside `oh₀.SigmaMinus` at scale
`ρ = dist (X y) (X y₀) ∈ [R_min / 2, (3 / 2) * R_min]` with `2 * c.C * t ≤ R_min / 2` and
`ℬ̄_{ρ / 2}(y) ⊆ oh₀.SigmaMinus`, the point `y` lies in the downward cone below `y₀`:

`(c.δ / 3) * dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ Y y₀ 2 - Y y 2`.

Factored into three fast sub-lemmas:
* `order_caseA_contradiction`: Case A (`ρ / 4 ≤ Y y 2 - Y y₀ 2 → False`);
* `order_caseB_step12`: Steps 1–2 of the 4-step Clopen Sheet Lemma (`∀ q ∈ Σ_{y₀, ρ/2}, f_y(θ_y, Π q) < Y q 2`);
* `order_caseB_step34`: Steps 3–4 of the 4-step Clopen Sheet Lemma (`Y y 2 < f_z(θ_z, y')`);
* `thin_slab_below_stack_and_cone`: master Node C2 theorem combining Case A, Case B, C5/C3, UTS, and Bridge.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Helper: if `‖z‖ = 1` and `1 / 2 < z.re`, then `|Complex.arg z| ≤ Real.pi / 3`. -/
private theorem abs_arg_le_pi_div_three_of_re_gt_half {z : ℂ} (hz : ‖z‖ = 1) (hre : 1 / 2 < z.re) :
    |Complex.arg z| ≤ Real.pi / 3 := by
  have hcos_eq : Real.cos |Complex.arg z| = z.re := by
    rw [Real.cos_abs, Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz; norm_num at hz), hz, div_one]
  have harg_le_pi : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  by_contra hnot
  push Not at hnot
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith only [Real.pi_pos]⟩ ⟨abs_nonneg _, harg_le_pi⟩ hnot.le
  rw [hcos_eq, Real.cos_pi_div_three] at hanti
  linarith only [hanti, hre]

/-- **Case A contradiction**: rules out `ρ / 4 ≤ Y y 2 - Y y₀ 2` using `oh₀.below_graph` directly
if `2 * s₀ < ‖y' - y₀'‖`, or stepping radially out on `g_y` to radius `ρ / 8` inside `ℬ̄_{ρ / 2}(y) ⊆ oh₀.SigmaMinus`. -/
private theorem order_caseA_contradiction {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ y : M} {s₀ t R_loc₀ R_loc_y R_min : ℝ}
    (hs₀ : 0 < s₀) (ht : 0 < t) (hRmin : 0 < R_min)
    {g₀ : ThinSlabPairGraph d y₀ s₀ R_loc₀ part3N c.ε c.C₂ c.C₃}
    (oh₀ : ThinSlabOtherHalfData d g₀) (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    {g_y : ThinSlabPairGraph d y t R_loc_y part3N c.ε c.C₂ c.C₃}
    (hg_y : ThinSlabHorizontalPairGraph c d g_y)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc₀) (hscale_y : 4 * c.C₂ * t < R_loc_y)
    (h8Rmin_lt₀ : 8 * R_min < R_loc₀ / (4 * c.C₂))
    (h8Rmin_lt_y : 8 * R_min < R_loc_y / (4 * c.C₂))
    (hy_sm : y ∈ oh₀.SigmaMinus)
    (hρ_hi : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ (3 / 2) * R_min)
    (hs₀_ρ : 32 * s₀ < dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (ht_ρ : 128 * t ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (hball_y_sm : thinSlabIntrinsicClosedBall d y
      (dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) / 2) ⊆ oh₀.SigmaMinus)
    (hcaseA : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) / 4 ≤ Y y 2 - Y y₀ 2) :
    False := by
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
  set ρ : ℝ := dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hs₀_ρ
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y' := spatialGraphProjection 0 1 (Y y)
  by_cases h2s : 2 * s₀ < ‖y' - y₀'‖
  · have hny_pos : 0 < ‖y' - y₀'‖ := lt_trans (by positivity) h2s
    set e_y : ℂ := (y' - y₀') / (‖y' - y₀'‖ : ℂ)
    have hey_norm : ‖e_y‖ = 1 := by
      dsimp only [e_y]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hny_pos.le, div_self hny_pos.ne']
    obtain ⟨α₀, hα0_lo, hα0_lt, hα0_exp⟩ := thin_slab_exists_angle_in_band (hg₀.α_h + Real.pi / 2) hey_norm
    have hα0_hi : α₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
      rw [hN3]; nlinarith only [hα0_lt, hN30', hpi]
    have hsh0 := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := α₀) hg₀.mg_h (by positivity) hα0_lo hα0_hi
    have hny_le_ρ : ‖y' - y₀'‖ ≤ ρ := norm_spatialGraphProjection_sub_le_dist (Y y) (Y y₀)
    have hy'_ann : y' ∈ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc₀ / (4 * c.C₂)) α₀ := by
      have hinv : exp (-((α₀ : ℂ) * I)) = e_y⁻¹ := by rw [Complex.exp_neg, hα0_exp]
      have hmul : (y' - y₀') * e_y⁻¹ = (‖y' - y₀'‖ : ℂ) := by
        dsimp only [e_y]; have hne : y' - y₀' ≠ 0 := norm_pos_iff.mp hny_pos
        field_simp [hne, hny_pos.ne']
      exact ⟨by rw [hinv, hmul, ofReal_re]; exact hny_pos, h2s, by linarith only [hny_le_ρ, hρ_hi, h8Rmin_lt₀, hRmin]⟩
    have hξ₀ := hsh0.1 y' hy'_ann
    have hw₀_in := hg₀.w_map_mem_inner hs₀ hξ₀
    have hw₀ := hg₀.w_map_mem_full hs₀ hξ₀
    have hgr0 := hsh0.2.2.2.2 y' hy'_ann
    have hproj : spatialGraphProjection 0 1 (Y y) =
        spatialGraphProjection 0 1 (Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' α₀ y')))) := by
      change y' = spatialGraphProjection 0 1 (Y ((g₀.Ψ ∘ hg₀.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) α₀ y')))
      rw [hgr0, thinSlabHorizProj_euclideanGraph]
    have hbelow := oh₀.below_graph (hg₀.htilt_g.trans (by norm_num)) y hy_sm (by linarith only [hs₀_ρ, hs₀]) _ hw₀_in hproj
    have hnorm_e : ‖exp (-((α₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξ₀_re : Real.exp (thinSlabHalfLog y₀' α₀ y').re = ‖y' - y₀'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log hny_pos
    have hw₀_re : Real.exp (hg₀.w_map (thinSlabHalfLog y₀' α₀ y')).re ≤ (11 / 10) * ρ := by
      have h1 := thin_slab_horizontal_re_bound hg₀ hs₀ hξ₀
      rw [hξ₀_re] at h1; linarith only [h1, hny_le_ρ]
    have hv0 := ThinSlabPairGraph.vertical_coord_dev_le g₀ hg₀.htilt_g hw₀
    have hu0 := ThinSlabPairGraph.height_near_center_bound g₀ hs₀ (by linarith only [hC₂]) hscale₀
      c.hε_pos c.hε_le_part3Eps hw₀ (by linarith only [hs₀_ρ, hs₀]) hw₀_re
    linarith only [hbelow, (abs_le.mp hv0).2, hu0, hw₀_re, hcaseA, hs₀_ρ, hρ_pos]
  · push Not at h2s
    set d₀ : ℝ := ‖y' - y₀'‖
    set e_out : ℂ := if y' = y₀' then 1 else (y' - y₀') / (d₀ : ℂ)
    have he_out : ‖e_out‖ = 1 := by
      dsimp only [e_out]; split_ifs with h
      · simp
      · have hp : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']
    have he2 : e_out.re ^ 2 + e_out.im ^ 2 = 1 := by
      have h := Complex.sq_norm e_out; rw [he_out, one_pow, Complex.normSq_apply] at h; linarith only [h]
    have hy₁₀_e : (y' - y₀') * e_out⁻¹ = (d₀ : ℂ) := by
      dsimp only [e_out]; split_ifs with h
      · simp [d₀, h]
      · have hne : y' - y₀' ≠ 0 := sub_ne_zero.mpr h
        have hp : 0 < d₀ := norm_pos_iff.mpr hne; field_simp [hne, hp.ne']
    set v_T : Fin 3 → ℝ := g_y.T ![e_out.re, e_out.im, 0]
    set u_T : ℂ := ⟨v_T 0, v_T 1⟩
    have hvT_unit : v_T 0 ^ 2 + v_T 1 ^ 2 + v_T 2 ^ 2 = 1 := by
      have h1 := g_y.mg.orthogonal ![e_out.re, e_out.im, 0] ![e_out.re, e_out.im, 0]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
      change v_T 0 * v_T 0 + v_T 1 * v_T 1 + v_T 2 * v_T 2 = e_out.re * e_out.re + e_out.im * e_out.im at h1
      nlinarith only [h1, he2]
    have hvT2_bd : |v_T 2| ≤ 1 / 1000 := by
      set a_inv := g_y.T.symm ![0, 0, 1]
      have hainv2 : a_inv 2 = (g_y.T ![0, 0, 1]) 2 := by
        have h1 := orthogonal_symm_dot_right g_y.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
          mul_one, zero_add] at h1; exact h1
      have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
        have h1 := orthogonal_symm g_y.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
        change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 1 at h1
        nlinarith only [h1]
      have ha_unit : (g_y.T ![0, 0, 1]) 0 ^ 2 + (g_y.T ![0, 0, 1]) 1 ^ 2 + (g_y.T ![0, 0, 1]) 2 ^ 2 = 1 := by
        have h1 := g_y.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
        nlinarith only [h1]
      have hsin_sq : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_y.htilt_g 2
        rw [Real.sq_sqrt (by positivity)] at h; rw [hainv2] at hainv_unit; linarith only [hainv_unit, ha_unit, h]
      have hvT2_eq : v_T 2 = e_out.re * a_inv 0 + e_out.im * a_inv 1 := by
        have hdot := g_y.mg.orthogonal ![e_out.re, e_out.im, 0] a_inv
        simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hdot; exact hdot
      have hcs : v_T 2 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        rw [hvT2_eq]
        have h1 : (e_out.re * a_inv 0 + e_out.im * a_inv 1) ^ 2 ≤
            (e_out.re ^ 2 + e_out.im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
          nlinarith only [sq_nonneg (e_out.re * a_inv 1 - e_out.im * a_inv 0)]
        rw [he2, one_mul] at h1; exact h1.trans hsin_sq
      exact abs_le_of_sq_le_sq hcs (by positivity)
    have huT_ge : 999 / 1000 ≤ ‖u_T‖ := by
      have h1 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
      have hv2sq : v_T 2 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvT2_bd 2
      nlinarith only [h1, hvT_unit, hv2sq, norm_nonneg u_T]
    have huT_pos : 0 < ‖u_T‖ := by linarith only [huT_ge]
    set e_T : ℂ := u_T / (‖u_T‖ : ℂ)
    have heT_norm : ‖e_T‖ = 1 := by
      dsimp only [e_T]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huT_pos.le, div_self huT_pos.ne']
    obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g_y.near_center
    have hθe_ex : ∃ θ_e : ℝ, g_y.α < θ_e ∧ θ_e < g_y.α + 2 * Real.pi * (part3N : ℝ) ∧
        |θ_e - θ₀| ≤ 2 * Real.pi ∧ exp ((θ_e : ℂ) * I) = e_T := by
      by_cases hlow : θ₀ ≤ g_y.α + 2 * Real.pi
      · obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band θ₀ heT_norm
        exact ⟨θ_e, by linarith only [hθ₀1, h1], by nlinarith only [h2, hlow, hN30', hpi],
          by rw [abs_le]; constructor <;> linarith only [h1, h2, hpi], h3⟩
      · push Not at hlow
        obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (θ₀ - 2 * Real.pi) heT_norm
        exact ⟨θ_e, by linarith only [hlow, h1], by linarith only [h2, hθ₀2],
          by rw [abs_le]; constructor <;> linarith only [h1, h2, hpi], h3⟩
    obtain ⟨θ_e, hθe1, hθe2, hθe_close, hθe_exp⟩ := hθe_ex
    set r_move : ℝ := ρ / 8
    have ht_le_rm : t ≤ r_move := by dsimp [r_move]; linarith only [ht_ρ, ht]
    have hrm_lt : r_move < R_loc_y / (2 * c.C₂) := by
      have h2 : R_loc_y / (2 * c.C₂) = 2 * (R_loc_y / (4 * c.C₂)) := by ring
      dsimp [r_move]; linarith only [hρ_hi, h8Rmin_lt_y, h2, hRmin]
    set w_mv : ℂ := (Real.log r_move : ℂ) + (θ_e : ℂ) * I
    have hrm_pos : 0 < r_move := by dsimp [r_move]; positivity
    have hwmv_mem : w_mv ∈ almostFlatLogRegion (t / 4) (R_loc_y / (2 * c.C₂)) g_y.α part3N :=
      ⟨by simp [w_mv]; exact Real.log_lt_log (by positivity) (by linarith only [ht_le_rm, ht]),
       by simp [w_mv]; exact Real.log_lt_log hrm_pos hrm_lt, by simpa [w_mv] using hθe1, by simpa [w_mv] using hθe2⟩
    have hqmv_sm : g_y.Ψ w_mv ∈ oh₀.SigmaMinus := by
      apply hball_y_sm
      show thinSlabIntrinsicEDist d y (g_y.Ψ w_mv) ≤ ENNReal.ofReal (ρ / 2)
      have h1 := ThinSlabPairGraph.intrinsicEDist_angular_le g_y ht c.hε_pos.le c.hε_le_1000 (ρ := t) (by linarith only [ht])
        (by rw [lt_div_iff₀ (by linarith only [hC₂])]; nlinarith only [hscale_y, hC₂, ht]) hθ₀1 hθ₀2 hθe1 hθe2
      have h2 := ThinSlabPairGraph.intrinsicEDist_radial_le g_y ht c.hε_pos.le c.hε_le_1000 (by linarith only [ht]) ht_le_rm hrm_lt hθe1 hθe2
      have htri1 := thinSlabIntrinsicEDist_triangle d y
        (g_y.Ψ ((Real.log t : ℂ) + (θ₀ : ℂ) * I)) (g_y.Ψ ((Real.log t : ℂ) + (θ_e : ℂ) * I))
      have htri2 := thinSlabIntrinsicEDist_triangle d y (g_y.Ψ ((Real.log t : ℂ) + (θ_e : ℂ) * I)) (g_y.Ψ w_mv)
      have htot : thinSlabIntrinsicEDist d y (g_y.Ψ w_mv) ≤
          ENNReal.ofReal (2 * t + (101 / 100) * t * |θ_e - θ₀| + (101 / 100) * (r_move - t)) := by
        rw [ENNReal.ofReal_add (by positivity) (by linarith only [ht_le_rm]),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact htri2.trans (add_le_add (htri1.trans (add_le_add hdist₀ h1)) h2)
      refine htot.trans (ENNReal.ofReal_le_ofReal ?_)
      have hang_le : (101 / 100) * t * |θ_e - θ₀| ≤ (101 / 100) * t * 8 :=
        mul_le_mul_of_nonneg_left (hθe_close.trans (by linarith only [Real.pi_lt_four])) (by positivity)
      dsimp [r_move]; linarith only [hang_le, ht_ρ, ht, hρ_pos]
    have hwmv_re : Real.exp w_mv.re = r_move := by simp [w_mv, Real.exp_log hrm_pos]
    have hu_mv := ThinSlabPairGraph.height_near_center_bound g_y (R_in := r_move) ht (by linarith only [hC₂]) hscale_y
      c.hε_pos c.hε_le_part3Eps hwmv_mem ht_le_rm hwmv_re.le
    have hv_mv := ThinSlabPairGraph.vertical_coord_dev_le g_y hg_y.htilt_g hwmv_mem; rw [hwmv_re] at hv_mv
    have hYmv_gt : (23 / 100) * ρ < Y (g_y.Ψ w_mv) 2 - Y y₀ 2 := by
      dsimp [r_move] at hu_mv hv_mv; linarith only [hcaseA, (abs_le.mp hv_mv).1, hu_mv, ht_ρ, ht, hρ_pos]
    have hdist_mv_gt4 : 4 * s₀ < dist (coordinateToEuclidean (Y (g_y.Ψ w_mv))) (coordinateToEuclidean (Y y₀)) := by
      have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (g_y.Ψ w_mv)) (Q := Y y₀)
      have h1 : Y (g_y.Ψ w_mv) 2 - Y y₀ 2 ≤ dist (coordinateToEuclidean (Y (g_y.Ψ w_mv))) (coordinateToEuclidean (Y y₀)) := by
        nlinarith only [hsq, sq_nonneg ‖spatialGraphProjection 0 1 (Y (g_y.Ψ w_mv)) - y₀'‖,
          dist_nonneg (x := coordinateToEuclidean (Y (g_y.Ψ w_mv))) (y := coordinateToEuclidean (Y y₀))]
      linarith only [h1, hYmv_gt, hs₀_ρ, hs₀]
    set p_mv := spatialGraphProjection 0 1 (Y (g_y.Ψ w_mv))
    have hpmv_lo : (1 / 10) * ρ < ‖p_mv - y₀'‖ := by
      have hdot_h : ((p_mv - y') * e_out⁻¹).re = (Y (g_y.Ψ w_mv) - Y y) ⬝ᵥ ![e_out.re, e_out.im, 0] := by
        have heinv : e_out⁻¹ = starRingEnd ℂ e_out := by
          have hmul : e_out * starRingEnd ℂ e_out = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_out]; norm_num
          exact inv_eq_of_mul_eq_one_right hmul
        rw [heinv, mul_re, Complex.conj_re, Complex.conj_im, sub_re, sub_im]
        simp [dotProduct, Fin.sum_univ_three, p_mv, y', spatialGraphProjection]
      have hdot_T : (Y (g_y.Ψ w_mv) - Y y) ⬝ᵥ ![e_out.re, e_out.im, 0] = r_move * ‖u_T‖ + g_y.u w_mv * v_T 2 := by
        have h1 := (g_y.mg.orthogonal (Y (g_y.Ψ w_mv) - Y y) ![e_out.re, e_out.im, 0]).symm
        rw [g_y.mg.graph w_mv hwmv_mem] at h1
        have hexp_w : exp w_mv = (r_move : ℂ) * e_T := by
          dsimp [w_mv]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hrm_pos, hθe_exp]
        have hre_eT : (exp w_mv).re * v_T 0 + (exp w_mv).im * v_T 1 = r_move * ‖u_T‖ := by
          rw [hexp_w]
          have hu_eq : e_T.re * v_T 0 + e_T.im * v_T 1 = ‖u_T‖ := by
            have h1 : e_T.re = v_T 0 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_re]
            have h2 : e_T.im = v_T 1 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_im]
            have h3 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
            rw [h1, h2]; field_simp [huT_pos.ne']; linarith only [h3]
          simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
          linarith only [show r_move * e_T.re * v_T 0 + r_move * e_T.im * v_T 1 =
            r_move * (e_T.re * v_T 0 + e_T.im * v_T 1) by ring, congrArg (r_move * ·) hu_eq]
        simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 ⊢
        change _ = (exp w_mv).re * v_T 0 + (exp w_mv).im * v_T 1 + g_y.u w_mv * v_T 2 at h1
        rw [hre_eT] at h1; exact h1
      have hsplit : (p_mv - y₀') * e_out⁻¹ = (d₀ : ℂ) + (p_mv - y') * e_out⁻¹ := by
        rw [show p_mv - y₀' = (y' - y₀') + (p_mv - y') by ring, add_mul, hy₁₀_e]
      have hgu_bd : |g_y.u w_mv| ≤ (1 / 50) * ρ := by dsimp [r_move] at hu_mv; linarith only [hu_mv, ht_ρ, ht, hρ_pos]
      have hprod : |g_y.u w_mv * v_T 2| ≤ (1 / 50000) * ρ := by
        rw [abs_mul]; nlinarith only [hgu_bd, hvT2_bd, abs_nonneg (g_y.u w_mv), abs_nonneg (v_T 2), hρ_pos]
      have hre_gt : (1 / 10) * ρ < ((p_mv - y₀') * e_out⁻¹).re := by
        rw [hsplit, add_re, ofReal_re, hdot_h, hdot_T]
        have h1 : (999 / 1000) * (ρ / 8) ≤ r_move * ‖u_T‖ := by dsimp [r_move]; nlinarith only [huT_ge, hρ_pos]
        linarith only [h1, (abs_le.mp hprod).1, norm_nonneg (y' - y₀'), hρ_pos]
      have hnorm_eq : ‖p_mv - y₀'‖ = ‖(p_mv - y₀') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
      rw [hnorm_eq]; exact lt_of_lt_of_le hre_gt (Complex.re_le_norm _)
    have hpmv_hi : ‖p_mv - y₀'‖ < (1 / 4) * ρ := by
      have htri := norm_add_le (p_mv - y') (y' - y₀')
      rw [sub_add_sub_cancel] at htri
      have hd_mv : ‖p_mv - y'‖ ≤ r_move + |g_y.u w_mv| := by
        have h1 := norm_spatialGraphProjection_sub_le_dist (Y (g_y.Ψ w_mv)) (Y y)
        have hdsq := ThinSlabPairGraph.dist_sq_eq g_y hwmv_mem; rw [hwmv_re] at hdsq
        have hle : dist (coordinateToEuclidean (Y (g_y.Ψ w_mv))) (coordinateToEuclidean (Y y)) ≤
            r_move + |g_y.u w_mv| := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [hdsq, ← sq_abs (g_y.u w_mv)]; nlinarith only [hrm_pos, abs_nonneg (g_y.u w_mv)]
        exact h1.trans hle
      dsimp [r_move] at hd_mv hu_mv; linarith only [htri, hd_mv, hu_mv, h2s, hs₀_ρ, ht_ρ, ht, hρ_pos]
    have hpmv_pos : 0 < ‖p_mv - y₀'‖ := lt_trans (by positivity) hpmv_lo
    set e_mv : ℂ := (p_mv - y₀') / (‖p_mv - y₀'‖ : ℂ)
    have hemv_norm : ‖e_mv‖ = 1 := by
      dsimp only [e_mv]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpmv_pos.le, div_self hpmv_pos.ne']
    obtain ⟨α₀, hα0_lo, hα0_lt, hα0_exp⟩ := thin_slab_exists_angle_in_band (hg₀.α_h + Real.pi / 2) hemv_norm
    have hα0_hi : α₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
      rw [hN3]; nlinarith only [hα0_lt, hN30', hpi]
    have hsh0 := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := α₀) hg₀.mg_h (by positivity) hα0_lo hα0_hi
    have hpmv_ann : p_mv ∈ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc₀ / (4 * c.C₂)) α₀ := by
      have hinv : exp (-((α₀ : ℂ) * I)) = e_mv⁻¹ := by rw [Complex.exp_neg, hα0_exp]
      have hmul : (p_mv - y₀') * e_mv⁻¹ = (‖p_mv - y₀'‖ : ℂ) := by
        dsimp only [e_mv]; have hne : p_mv - y₀' ≠ 0 := norm_pos_iff.mp hpmv_pos
        field_simp [hne, hpmv_pos.ne']
      exact ⟨by rw [hinv, hmul, ofReal_re]; exact hpmv_pos, by linarith only [hpmv_lo, hs₀_ρ, hs₀],
        by linarith only [hpmv_hi, hρ_hi, h8Rmin_lt₀, hRmin]⟩
    have hξ₀ := hsh0.1 p_mv hpmv_ann
    have hw₀_in := hg₀.w_map_mem_inner hs₀ hξ₀
    have hw₀ := hg₀.w_map_mem_full hs₀ hξ₀
    have hgr0 := hsh0.2.2.2.2 p_mv hpmv_ann
    have hproj : spatialGraphProjection 0 1 (Y (g_y.Ψ w_mv)) =
        spatialGraphProjection 0 1 (Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' α₀ p_mv)))) := by
      change p_mv = spatialGraphProjection 0 1 (Y ((g₀.Ψ ∘ hg₀.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) α₀ p_mv)))
      rw [hgr0, thinSlabHorizProj_euclideanGraph]
    have hbelow := oh₀.below_graph (hg₀.htilt_g.trans (by norm_num)) _ hqmv_sm hdist_mv_gt4 _ hw₀_in hproj
    have hnorm_e : ‖exp (-((α₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξ₀_re : Real.exp (thinSlabHalfLog y₀' α₀ p_mv).re = ‖p_mv - y₀'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log hpmv_pos
    have hw₀_re : Real.exp (hg₀.w_map (thinSlabHalfLog y₀' α₀ p_mv)).re ≤ (3 / 10) * ρ := by
      have h1 := thin_slab_horizontal_re_bound hg₀ hs₀ hξ₀
      rw [hξ₀_re] at h1; linarith only [h1, hpmv_hi, hρ_pos]
    have hv0 := ThinSlabPairGraph.vertical_coord_dev_le g₀ hg₀.htilt_g hw₀
    have hu0 := ThinSlabPairGraph.height_near_center_bound g₀ hs₀ (by linarith only [hC₂]) hscale₀
      c.hε_pos c.hε_le_part3Eps hw₀ (by linarith only [hs₀_ρ, hs₀]) hw₀_re
    linarith only [hbelow, (abs_le.mp hv0).2, hu0, hw₀_re, hYmv_gt, hs₀_ρ, hρ_pos]

/-- **Case B, Steps 1–2**: transfers `y ∈ oh₀.SigmaMinus` via T2b on `C_y`, T2a across `U₁`,
and T2b on `Σ_{y₀, ρ / 2}` to show `f_y(θ_y, Π q) < Y q 2` for every `q ∈ Σ_{y₀, ρ / 2}`. -/
private theorem order_caseB_step12 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ y : M} {s₀ t R_loc₀ R_loc_y R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (pair_y : ThinSlabPairIII11 d c.C₁ c.R₁ y t)
    {g₀ : ThinSlabPairGraph d y₀ s₀ R_loc₀ part3N c.ε c.C₂ c.C₃}
    (oh₀ : ThinSlabOtherHalfData d g₀) (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    {g_y : ThinSlabPairGraph d y t R_loc_y part3N c.ε c.C₂ c.C₃}
    (hg_y : ThinSlabHorizontalPairGraph c d g_y)
    (hy₀_in : dist (coordinateToEuclidean (Y y₀)) 0 + R_loc₀ < 2 * r)
    (hy_in : dist (coordinateToEuclidean (Y y)) 0 + R_loc_y < 2 * r)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc₀) (hscale_y : 4 * c.C₂ * t < R_loc_y)
    (hRmin : 0 < R_min)
    (h8Rmin_lt₀ : 8 * R_min < R_loc₀ / (4 * c.C₂))
    (h8Rmin_lt_y : 8 * R_min < R_loc_y / (4 * c.C₂))
    (hy_sm : y ∈ oh₀.SigmaMinus)
    (hρ_hi : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ (3 / 2) * R_min)
    (hs₀_ρ : 32 * s₀ < dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (ht_ρ : 128 * t ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (hρ'_lo_ρ : (7 / 8) * dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) <
      ‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖)
    {e_p : ℂ} (he_p : ‖e_p‖ = 1)
    (hp_dir : spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀) =
      (‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    {θ_y : ℝ}
    (hθy_lo : hg_y.α_h + 2 * Real.pi ≤ θ_y)
    (hθy_hi : θ_y ≤ hg_y.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 2 * Real.pi)
    (hθy_exp : exp ((θ_y : ℂ) * I) = -e_p) :
    ∀ q ∈ thinSlabExtrinsicBallComponent Y V y₀
      (dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) / 2),
      Y y 2 + hg_y.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_y (spatialGraphProjection 0 1 (Y q))) < Y q 2 := by
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have ht : 0 < t := pair_y.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
  set ρ : ℝ := dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hs₀_ρ
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y' := spatialGraphProjection 0 1 (Y y)
  set ρ' : ℝ := ‖y' - y₀'‖
  have hρ'_hi_ρ : ρ' ≤ ρ := norm_spatialGraphProjection_sub_le_dist (Y y) (Y y₀)
  have hρ'_pos : 0 < ρ' := lt_trans (by positivity) hρ'_lo_ρ
  have hp_high : ρ' ≤ (3 / 2) * R_min := hρ'_hi_ρ.trans hρ_hi
  have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
  have hneg_ep : ‖-e_p‖ = 1 := by rw [norm_neg]; exact he_p
  have hy_ne_y0 : y' ≠ y₀' := sub_ne_zero.mp (norm_pos_iff.mp hρ'_pos)
  obtain ⟨θ₀, hθ0_lo, hθ0_lt, hθ0_exp⟩ := thin_slab_exists_angle_in_band (hg₀.α_h + Real.pi / 2) he_p
  have hθ0_hi : θ₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    rw [hN3]; nlinarith only [hθ0_lt, hN30', hpi]
  have hsh0 := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ₀) hg₀.mg_h (by positivity) hθ0_lo hθ0_hi
  have hshy := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_y) hg_y.mg_h (by positivity)
    (by linarith only [hθy_lo, hpi]) (by linarith only [hθy_hi, hpi])
  -- Step 1: T2b on `C_y = Σ_{y, (31 / 10) * t}` gives `f_y(x_near) < f_0(x_near)`.
  let U_y : Set ℂ := ball y' ((31 / 10) * t)
  have hUy_sub0 : U_y ⊆ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc₀ / (4 * c.C₂)) θ₀ := by
    intro w hw
    have hwd : ‖w - y'‖ < (31 / 10) * t := by simpa [U_y, mem_ball, dist_eq_norm] using hw
    have hinv : exp (-((θ₀ : ℂ) * I)) = e_p⁻¹ := by rw [Complex.exp_neg, hθ0_exp]
    have h1 : (w - y₀') * e_p⁻¹ = (ρ' : ℂ) + (w - y') * e_p⁻¹ := by
      calc (w - y₀') * e_p⁻¹ = ((y' - y₀') + (w - y')) * e_p⁻¹ := by ring
        _ = ((ρ' : ℂ) * e_p + (w - y')) * e_p⁻¹ := congrArg (fun x => (x + (w - y')) * e_p⁻¹) hp_dir
        _ = (ρ' : ℂ) + (w - y') * e_p⁻¹ := by rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
    have hb : |((w - y') * e_p⁻¹).re| < (31 / 10) * t :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]; exact hwd)
    have hre_gt : ρ' - (31 / 10) * t < ((w - y₀') * e_p⁻¹).re := by rw [h1, add_re, ofReal_re]; linarith only [(abs_lt.mp hb).1]
    have hnorm_eq : ‖w - y₀'‖ = ‖(w - y₀') * e_p⁻¹‖ := by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]
    have htri := norm_add_le (w - y') (y' - y₀'); rw [sub_add_sub_cancel] at htri
    exact ⟨by rw [hinv]; linarith only [hre_gt, hρ'_lo_ρ, ht_ρ, ht, hρ_pos],
      by rw [hnorm_eq]; exact lt_of_lt_of_le (by linarith only [hre_gt, hρ'_lo_ρ, hs₀_ρ, ht_ρ, ht, hρ_pos]) (Complex.re_le_norm _),
      by linarith only [htri, hwd, hρ'_hi_ρ, hρ_hi, ht_ρ, h8Rmin_lt₀, hRmin]⟩
  have hy_not_0 : y ∉ ((g₀.Ψ ∘ hg₀.w_map) ∘ thinSlabHalfLog y₀' θ₀) '' U_y := by
    rintro ⟨w, hw, hΦw⟩
    have hξ := hsh0.1 w (hUy_sub0 hw)
    have hwd : ‖w - y'‖ < (31 / 10) * t := by simpa [U_y, mem_ball, dist_eq_norm] using hw
    have hnorm_ge : ρ / 2 < ‖w - y₀'‖ := by
      have htri := norm_add_le (w - y₀') (y' - w); rw [sub_add_sub_cancel', norm_sub_rev y' w] at htri
      linarith only [htri, hwd, hρ'_lo_ρ, ht_ρ, ht, hρ_pos]
    have hcurv := hg₀.mg_h.curvature _ hξ
    have hnorm_e : ‖exp (-((θ₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hexp_re : Real.exp (thinSlabHalfLog y₀' θ₀ w).re = ‖w - y₀'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log (lt_trans (by positivity) hnorm_ge)
    rw [hexp_re] at hcurv
    change Real.sqrt 2 * surfaceCurvatureScale Y (((g₀.Ψ ∘ hg₀.w_map) ∘ thinSlabHalfLog y₀' θ₀) w) * ‖w - y₀'‖ ≤
      2 * (1 / 1000 + c.ε) at hcurv
    rw [hΦw, pair_y.scale_eq] at hcurv
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    have hlb : (64 : ℝ) * c.C₁ ≤ Real.sqrt 2 * (c.C₁ / t) * ‖w - y₀'‖ := by
      have h1 : (c.C₁ / t) * (64 * t) ≤ (c.C₁ / t) * ‖w - y₀'‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [hnorm_ge, ht_ρ]) (div_nonneg (by linarith only [hC₁]) ht.le)
      have h2 : (c.C₁ / t) * (64 * t) = 64 * c.C₁ := by field_simp [ht.ne']
      have h3 : (c.C₁ / t) * ‖w - y₀'‖ ≤ Real.sqrt 2 * (c.C₁ / t) * ‖w - y₀'‖ := by
        have hnn : 0 ≤ (c.C₁ / t) * ‖w - y₀'‖ := mul_nonneg (div_nonneg (by linarith only [hC₁]) ht.le) (norm_nonneg _)
        nlinarith only [hsqrt1, hnn]
      linarith only [h1, h2, h3]
    linarith only [hcurv, hlb, c.hε_le_1000, hC₁]
  have hy_lt_0 : Y y 2 < Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ y') := by
    have hξ := hsh0.1 y' (hUy_sub0 (mem_ball_self (by positivity)))
    have hgr := hsh0.2.2.2.2 y' (hUy_sub0 (mem_ball_self (by positivity)))
    have hproj : spatialGraphProjection 0 1 (Y y) =
        spatialGraphProjection 0 1 (Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ y')))) := by
      change y' = spatialGraphProjection 0 1 (Y ((g₀.Ψ ∘ hg₀.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) θ₀ y')))
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hbelow := oh₀.below_graph (hg₀.htilt_g.trans (by norm_num)) y hy_sm (by linarith only [hs₀_ρ, hs₀])
      _ (hg₀.w_map_mem_inner hs₀ hξ) hproj
    have hY2 : Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ y'))) 2 = Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ y') := by
      simpa [euclideanGraph] using congrFun hgr 2
    rwa [hY2] at hbelow
  have hy_comp_y : y ∈ thinSlabExtrinsicBallComponent Y V y ((31 / 10) * t) :=
    mem_connectedComponentIn ⟨pair_y.memV, mem_ball_self (by positivity)⟩
  have hCy_lt_0 := thin_slab_clopen_component_lt d isOpen_ball
    (hsh0.2.2.1.mono hUy_sub0) (fun w hw => hsh0.2.2.2.1 w (hUy_sub0 hw))
    (fun w hw => hsh0.2.2.2.2 w (hUy_sub0 hw))
    (Subset.rfl : ball y' ((31 / 10) * t) ⊆ U_y) hy_comp_y hy_not_0 hy_comp_y hy_lt_0
  set x_near : ℂ := y' - (((21 / 10) * t : ℝ) : ℂ) * e_p
  have hxnear_ann_y : x_near ∈ thinSlabHalfAnnulus y' (2 * t) (R_loc_y / (4 * c.C₂)) θ_y := by
    have hinv : exp (-((θ_y : ℂ) * I)) = (-e_p)⁻¹ := by rw [Complex.exp_neg, hθy_exp]
    have hmul : (x_near - y') * (-e_p)⁻¹ = (((21 / 10) * t : ℝ) : ℂ) := by
      dsimp only [x_near]; rw [sub_sub_cancel_left, inv_neg, mul_neg, neg_mul, neg_neg, mul_assoc,
        mul_inv_cancel₀ hep_ne, mul_one]
    have hnorm : ‖x_near - y'‖ = (21 / 10) * t := by
      have h1 : ‖x_near - y'‖ = ‖(x_near - y') * (-e_p)⁻¹‖ := by rw [norm_mul, norm_inv, hneg_ep, inv_one, mul_one]
      rw [h1, hmul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨by rw [hinv, hmul, ofReal_re]; positivity, by rw [hnorm]; linarith only [ht],
      by rw [hnorm]; linarith only [ht_ρ, hρ_hi, h8Rmin_lt_y, hRmin]⟩
  have hξ_near := hshy.1 x_near hxnear_ann_y
  have hξ_near_re : Real.exp (thinSlabHalfLog y' θ_y x_near).re = (21 / 10) * t := by
    have hnorm_e : ‖exp (-((θ_y : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnorm : ‖x_near - y'‖ = (21 / 10) * t := by
      dsimp only [x_near]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_p, mul_one]
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm]
    exact Real.exp_log (by positivity)
  have hqnear_Cy := thin_slab_horiz_point_in_ball_comp hg_y pair_y.memV ht hscale_y hy_in hξ_near hξ_near_re.le
  have hfy_lt_f0_near : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y x_near) <
      Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ x_near) := by
    have hlt := hCy_lt_0 _ hqnear_Cy
    have hgr := hshy.2.2.2.2 x_near hxnear_ann_y
    have hpr : spatialGraphProjection 0 1 (Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y x_near)))) = x_near := by
      change spatialGraphProjection 0 1 (Y ((g_y.Ψ ∘ hg_y.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_y x_near))) = x_near
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hY2 : Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y x_near))) 2 =
        Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y x_near) := by simpa [euclideanGraph] using congrFun hgr 2
    rwa [hpr, hY2] at hlt
  -- Step 2: T2a on `U₁` transfers to `x_test`, then T2b on `Σ_{y₀, ρ / 2}`.
  have hep_eq : e_p = (y' - y₀') / (ρ' : ℂ) := by
    rw [hp_dir, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hρ'_pos.ne')]
  let U₁ : Set ℂ := thinSlabMidStrip y₀' (2 * ρ') y₀' (2 * s₀) y' (2 * t)
  have hU₁_sub : ∀ w ∈ U₁, w ∈ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc₀ / (4 * c.C₂)) θ₀ ∧
      w ∈ thinSlabHalfAnnulus y' (2 * t) (R_loc_y / (4 * c.C₂)) θ_y := fun w hw =>
    thinSlabMidStrip_mem_halfAnnuli hy_ne_y0.symm (by positivity) (by positivity)
      (by rw [hθ0_exp, hep_eq]) (by rw [hθy_exp, hep_eq])
      (by rw [sub_self, norm_zero, add_zero]; linarith only [hp_high, h8Rmin_lt₀, hRmin])
      (by rw [norm_sub_rev]; linarith only [hp_high, h8Rmin_lt_y, hRmin]) hw
  have hxnear_U₁ : x_near ∈ U₁ := by
    have h1 : (x_near - y₀') * e_p⁻¹ = ((ρ' - (21 / 10) * t : ℝ) : ℂ) := by
      calc (x_near - y₀') * e_p⁻¹ = ((y' - y₀') - (((21 / 10) * t : ℝ) : ℂ) * e_p) * e_p⁻¹ := by dsimp [x_near]; ring
        _ = ((ρ' : ℂ) * e_p - (((21 / 10) * t : ℝ) : ℂ) * e_p) * e_p⁻¹ :=
            congrArg (fun x => (x - (((21 / 10) * t : ℝ) : ℂ) * e_p) * e_p⁻¹) hp_dir
        _ = ((ρ' - (21 / 10) * t : ℝ) : ℂ) := by
            rw [sub_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one, mul_one]; push_cast; ring
    have hnorm : ‖x_near - y₀'‖ < 2 * ρ' := by
      have htri := norm_add_le (x_near - y') (y' - y₀'); rw [sub_add_sub_cancel] at htri
      have hn : ‖x_near - y'‖ = (21 / 10) * t := by
        dsimp [x_near]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), he_p, mul_one]
      linarith only [htri, hn, hρ'_lo_ρ, ht_ρ, ht, hρ_pos]
    refine ⟨hnorm, ?_, ?_⟩
    · show 2 * s₀ < ((x_near - y₀') * ((y' - y₀') / (ρ' : ℂ))⁻¹).re
      rw [← hep_eq, h1, ofReal_re]; linarith only [hρ'_lo_ρ, hs₀_ρ, ht_ρ, ht, hρ_pos]
    · show ((x_near - y₀') * ((y' - y₀') / (ρ' : ℂ))⁻¹).re < ρ' - 2 * t
      rw [← hep_eq, h1, ofReal_re]; linarith only [ht]
  set x_test : ℂ := y₀' + (((21 / 10) * s₀ : ℝ) : ℂ) * e_p
  have hxtest_U₁ : x_test ∈ U₁ := by
    have h1 : (x_test - y₀') * e_p⁻¹ = (((21 / 10) * s₀ : ℝ) : ℂ) := by
      dsimp [x_test]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
    have hnorm : ‖x_test - y₀'‖ = (21 / 10) * s₀ := by
      dsimp [x_test]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_p, mul_one]
    refine ⟨by rw [hnorm]; linarith only [hρ'_lo_ρ, hs₀_ρ, hs₀, hρ_pos], ?_, ?_⟩
    · show 2 * s₀ < ((x_test - y₀') * ((y' - y₀') / (ρ' : ℂ))⁻¹).re
      rw [← hep_eq, h1, ofReal_re]; linarith only [hs₀]
    · show ((x_test - y₀') * ((y' - y₀') / (ρ' : ℂ))⁻¹).re < ρ' - 2 * t
      rw [← hep_eq, h1, ofReal_re]; linarith only [hρ'_lo_ρ, hs₀_ρ, ht_ρ, ht, hρ_pos]
  have hfy_lt_f0_test : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y x_test) <
      Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ x_test) :=
    thin_slab_clopen_graph_lt d (isOpen_thinSlabMidStrip _ _ _ _ _ _)
      (convex_thinSlabMidStrip _ _ _ _ _ _).isPreconnected
      (hshy.2.2.1.mono (fun w hw => (hU₁_sub w hw).2)) (fun w hw => hshy.2.2.2.1 w (hU₁_sub w hw).2)
      (fun w hw => hshy.2.2.2.2 w (hU₁_sub w hw).2)
      (hsh0.2.2.1.mono (fun w hw => (hU₁_sub w hw).1)) (fun w hw => hsh0.2.2.2.1 w (hU₁_sub w hw).1)
      (fun w hw => hsh0.2.2.2.2 w (hU₁_sub w hw).1) hxnear_U₁ hfy_lt_f0_near x_test hxtest_U₁
  have hξ_test := hsh0.1 x_test (hU₁_sub x_test hxtest_U₁).1
  have hξ_test_re : Real.exp (thinSlabHalfLog y₀' θ₀ x_test).re = (21 / 10) * s₀ := by
    have hnorm_e : ‖exp (-((θ₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnorm : ‖x_test - y₀'‖ = (21 / 10) * s₀ := by
      dsimp [x_test]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_p, mul_one]
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm]
    exact Real.exp_log (by positivity)
  have hqtest_C0 : g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ x_test)) ∈
      thinSlabExtrinsicBallComponent Y V y₀ (ρ / 2) := by
    have h1 := thin_slab_horiz_point_in_ball_comp hg₀ pair₀.memV hs₀ hscale₀ hy₀_in hξ_test hξ_test_re.le
    refine connectedComponentIn_mono y₀ ?_ h1
    intro q ⟨hqV, hqb⟩
    exact ⟨hqV, ball_subset_ball (by linarith only [hs₀_ρ, hs₀]) hqb⟩
  let U_y0 : Set ℂ := ball y₀' (ρ / 2)
  have hUy0_sub_y : U_y0 ⊆ thinSlabHalfAnnulus y' (2 * t) (R_loc_y / (4 * c.C₂)) θ_y := by
    intro w hw
    have hwd : ‖w - y₀'‖ < ρ / 2 := by simpa [U_y0, mem_ball, dist_eq_norm] using hw
    have hinv : exp (-((θ_y : ℂ) * I)) = (-e_p)⁻¹ := by rw [Complex.exp_neg, hθy_exp]
    have h1 : (w - y') * (-e_p)⁻¹ = (ρ' : ℂ) - (w - y₀') * e_p⁻¹ := by
      calc (w - y') * (-e_p)⁻¹ = ((y' - y₀') - (w - y₀')) * e_p⁻¹ := by rw [inv_neg]; ring
        _ = ((ρ' : ℂ) * e_p - (w - y₀')) * e_p⁻¹ := congrArg (fun x => (x - (w - y₀')) * e_p⁻¹) hp_dir
        _ = (ρ' : ℂ) - (w - y₀') * e_p⁻¹ := by rw [sub_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
    have hb : |((w - y₀') * e_p⁻¹).re| < ρ / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]; exact hwd)
    have hre_gt : (3 / 8) * ρ < ((w - y') * (-e_p)⁻¹).re := by
      rw [h1, sub_re, ofReal_re]; linarith only [(abs_lt.mp hb).2, hρ'_lo_ρ]
    have hnorm_eq : ‖w - y'‖ = ‖(w - y') * (-e_p)⁻¹‖ := by rw [norm_mul, norm_inv, hneg_ep, inv_one, mul_one]
    have htri := norm_add_le (w - y₀') (y₀' - y'); rw [sub_add_sub_cancel, norm_sub_rev y₀' y'] at htri
    exact ⟨by rw [hinv]; linarith only [hre_gt, hρ_pos],
      by rw [hnorm_eq]; exact lt_of_lt_of_le (by linarith only [hre_gt, ht_ρ, ht, hρ_pos]) (Complex.re_le_norm _),
      by linarith only [htri, hwd, hρ'_hi_ρ, hρ_hi, h8Rmin_lt_y, hRmin]⟩
  have hy0_not_y : y₀ ∉ ((g_y.Ψ ∘ hg_y.w_map) ∘ thinSlabHalfLog y' θ_y) '' U_y0 := by
    rintro ⟨w, hw, hΦw⟩
    have hξ := hshy.1 w (hUy0_sub_y hw)
    have hwd : ‖w - y₀'‖ < ρ / 2 := by simpa [U_y0, mem_ball, dist_eq_norm] using hw
    have hnorm_ge : (3 / 8) * ρ < ‖w - y'‖ := by
      have htri := norm_add_le (w - y') (y₀' - w); rw [sub_add_sub_cancel', norm_sub_rev y₀' w, norm_sub_rev y₀' y'] at htri
      linarith only [htri, hwd, hρ'_lo_ρ]
    have hcurv := hg_y.mg_h.curvature _ hξ
    have hnorm_e : ‖exp (-((θ_y : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hexp_re : Real.exp (thinSlabHalfLog y' θ_y w).re = ‖w - y'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log (lt_trans (by positivity) hnorm_ge)
    rw [hexp_re] at hcurv
    change Real.sqrt 2 * surfaceCurvatureScale Y (((g_y.Ψ ∘ hg_y.w_map) ∘ thinSlabHalfLog y' θ_y) w) * ‖w - y'‖ ≤
      2 * (1 / 1000 + c.ε) at hcurv
    rw [hΦw, pair₀.scale_eq] at hcurv
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    have hlb : (12 : ℝ) * c.C₁ ≤ Real.sqrt 2 * (c.C₁ / s₀) * ‖w - y'‖ := by
      have h1 : (c.C₁ / s₀) * (12 * s₀) ≤ (c.C₁ / s₀) * ‖w - y'‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [hnorm_ge, hs₀_ρ]) (div_nonneg (by linarith only [hC₁]) hs₀.le)
      have h2 : (c.C₁ / s₀) * (12 * s₀) = 12 * c.C₁ := by field_simp [hs₀.ne']
      have h3 : (c.C₁ / s₀) * ‖w - y'‖ ≤ Real.sqrt 2 * (c.C₁ / s₀) * ‖w - y'‖ := by
        have hnn : 0 ≤ (c.C₁ / s₀) * ‖w - y'‖ := mul_nonneg (div_nonneg (by linarith only [hC₁]) hs₀.le) (norm_nonneg _)
        nlinarith only [hsqrt1, hnn]
      linarith only [h1, h2, h3]
    linarith only [hcurv, hlb, c.hε_le_1000, hC₁]
  have hy0_comp0 : y₀ ∈ thinSlabExtrinsicBallComponent Y V y₀ (ρ / 2) :=
    mem_connectedComponentIn ⟨pair₀.memV, mem_ball_self (by positivity)⟩
  have hqtest_gt : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y
      (spatialGraphProjection 0 1 (Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ x_test)))))) <
      Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ x_test))) 2 := by
    have hgr := hsh0.2.2.2.2 x_test (hU₁_sub x_test hxtest_U₁).1
    have hpr : spatialGraphProjection 0 1 (Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ x_test)))) = x_test := by
      change spatialGraphProjection 0 1 (Y ((g₀.Ψ ∘ hg₀.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) θ₀ x_test))) = x_test
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hY2 : Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ x_test))) 2 =
        Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ x_test) := by simpa [euclideanGraph] using congrFun hgr 2
    rwa [hpr, hY2]
  exact thin_slab_clopen_component_gt d isOpen_ball
    (hshy.2.2.1.mono hUy0_sub_y) (fun w hw => hshy.2.2.2.1 w (hUy0_sub_y hw))
    (fun w hw => hshy.2.2.2.2 w (hUy0_sub_y hw))
    (Subset.rfl : ball y₀' (ρ / 2) ⊆ U_y0) hy0_comp0 hy0_not_y hqtest_C0 hqtest_gt

/-- **Case B, Steps 3–4**: tilts from `e_p` to `e_zy = (y' - z') / ‖y' - z'‖`, transfers the Step 2
bound across `U₃` via T2a, and applies T2b on `C_y` to conclude `Y y 2 < f_z(θ_z, y')`. -/
private theorem order_caseB_step34 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r β}
    {y₀ y z : M} {t s_z R_loc_y R_loc_z R_min : ℝ}
    (pair_y : ThinSlabPairIII11 d c.C₁ c.R₁ y t)
    (pair_z : ThinSlabPairIII11 d c.C₁ c.R₁ z s_z)
    {g_y : ThinSlabPairGraph d y t R_loc_y part3N c.ε c.C₂ c.C₃}
    (hg_y : ThinSlabHorizontalPairGraph c d g_y)
    {g_z : ThinSlabPairGraph d z s_z R_loc_z part3N c.ε c.C₂ c.C₃}
    (hg_z : ThinSlabHorizontalPairGraph c d g_z)
    (hy_in : dist (coordinateToEuclidean (Y y)) 0 + R_loc_y < 2 * r)
    (hz_in : dist (coordinateToEuclidean (Y z)) 0 + R_loc_z < 2 * r)
    (hscale_y : 4 * c.C₂ * t < R_loc_y) (hscale_z : 4 * c.C₂ * s_z < R_loc_z)
    (hRmin : 0 < R_min)
    (h8Rmin_lt_y : 8 * R_min < R_loc_y / (4 * c.C₂))
    (h8Rmin_lt_z : 8 * R_min < R_loc_z / (4 * c.C₂))
    (hρ_lo : R_min / 2 ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (hρ_hi : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ (3 / 2) * R_min)
    (ht_ρ : 128 * t ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (hρ'_lo_ρ : (7 / 8) * dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) <
      ‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖)
    {e_p : ℂ} (he_p : ‖e_p‖ = 1)
    (hp_low : (7 / 16) * R_min ≤ ‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀) =
      (‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    (hz_comp0 : z ∈ thinSlabExtrinsicBallComponent Y V y₀ (R_min / 16))
    (hz_dist0 : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) < R_min / 16)
    (hs_z_R : s_z < R_min / 32)
    {θ_z θ_y : ℝ}
    (hθz_lo : hg_z.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_z)
    (hθz_hi : θ_z < hg_z.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2)
    (hθz_exp : exp ((θ_z : ℂ) * I) = e_p)
    (hθy_lo : hg_y.α_h + 2 * Real.pi ≤ θ_y)
    (hθy_hi : θ_y ≤ hg_y.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 2 * Real.pi)
    (hθy_exp : exp ((θ_y : ℂ) * I) = -e_p)
    (hC0_gt_y : ∀ q ∈ thinSlabExtrinsicBallComponent Y V y₀
      (dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) / 2),
      Y y 2 + hg_y.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_y (spatialGraphProjection 0 1 (Y q))) < Y q 2) :
    Y y 2 < Y z 2 + hg_z.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y z)) θ_z (spatialGraphProjection 0 1 (Y y))) := by
  have ht : 0 < t := pair_y.s_pos
  have hs_z : 0 < s_z := pair_z.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hNS : 10 < part3SepSheets := part3SepSheets_gt_ten
  have hNsep : 2 * part3SepSheets + 24 ≤ (part3N : ℝ) := part3N_ge_sep
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  set ρ : ℝ := dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y' := spatialGraphProjection 0 1 (Y y)
  set z' := spatialGraphProjection 0 1 (Y z)
  set ρ' : ℝ := ‖y' - y₀'‖
  have hρ'_pos : 0 < ρ' := lt_trans (by positivity) hρ'_lo_ρ
  have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
  have hz'_dist : ‖z' - y₀'‖ < R_min / 16 :=
    lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y z) (Y y₀)) hz_dist0
  have hyz_lo : (3 / 4) * ρ < ‖y' - z'‖ := by
    have htri := norm_add_le (y' - z') (z' - y₀'); rw [sub_add_sub_cancel] at htri
    linarith only [htri, hρ'_lo_ρ, hz'_dist, hρ_lo]
  have hyz_pos : 0 < ‖y' - z'‖ := lt_trans (by positivity) hyz_lo
  have hy_ne_z : z' ≠ y' := (sub_ne_zero.mp (norm_pos_iff.mp hyz_pos)).symm
  set e_zy : ℂ := (y' - z') / (‖y' - z'‖ : ℂ)
  have he_zy : ‖e_zy‖ = 1 := by
    dsimp only [e_zy]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hyz_pos.le, div_self hyz_pos.ne']
  have hezy_ne : e_zy ≠ 0 := by intro h0; rw [h0, norm_zero] at he_zy; norm_num at he_zy
  set δθ : ℝ := Complex.arg (e_zy * e_p⁻¹)
  have hδθ_le : |δθ| ≤ Real.pi / 3 := by
    apply abs_arg_le_pi_div_three_of_re_gt_half (by rw [norm_mul, norm_inv, he_zy, he_p, inv_one, mul_one])
    have hba : (y' - z') * (y' - y₀')⁻¹ = 1 + (y₀' - z') * (y' - y₀')⁻¹ := by
      have hne : y' - y₀' ≠ 0 := norm_pos_iff.mp hρ'_pos
      rw [show y' - z' = (y' - y₀') + (y₀' - z') by ring, add_mul, mul_inv_cancel₀ hne]
    have hratio : e_zy * e_p⁻¹ = ((ρ' / ‖y' - z'‖ : ℝ) : ℂ) * ((y' - z') * (y' - y₀')⁻¹) := by
      dsimp only [e_zy]; push_cast
      have hne : y' - y₀' ≠ 0 := norm_pos_iff.mp hρ'_pos
      have hep_eq : e_p = (y' - y₀') / (ρ' : ℂ) := by
        rw [hp_dir, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hρ'_pos.ne')]
      rw [hep_eq]; field_simp [hne, hρ'_pos.ne', hyz_pos.ne']
    have hpert : ‖(y₀' - z') * (y' - y₀')⁻¹‖ < 1 / 7 := by
      rw [norm_mul, norm_inv, norm_sub_rev, mul_inv_lt_iff₀ hρ'_pos]
      linarith only [hz'_dist, hρ_lo, hρ'_lo_ρ]
    have hre_ba : 6 / 7 < ((y' - z') * (y' - y₀')⁻¹).re := by
      rw [hba, add_re, one_re]
      have h1 := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hpert)).1
      linarith only [h1]
    have hnorm_ratio : 7 / 8 < ρ' / ‖y' - z'‖ := by
      rw [lt_div_iff₀ hyz_pos]
      have htri := norm_add_le (y' - y₀') (y₀' - z'); rw [sub_add_sub_cancel, norm_sub_rev y₀' z'] at htri
      linarith only [htri, hz'_dist, hρ_lo, hρ'_lo_ρ]
    rw [hratio, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith only [hre_ba, hnorm_ratio]
  set θ_z_zy : ℝ := θ_z + δθ
  set θ_y_zy : ℝ := θ_y + δθ
  have hexp_δθ : exp ((δθ : ℂ) * I) = e_zy * e_p⁻¹ := by
    have hn : ‖e_zy * e_p⁻¹‖ = 1 := by rw [norm_mul, norm_inv, he_zy, he_p, inv_one, mul_one]
    have h := Complex.norm_mul_exp_arg_mul_I (e_zy * e_p⁻¹); rwa [hn, ofReal_one, one_mul] at h
  have hθzzy_exp : exp ((θ_z_zy : ℂ) * I) = e_zy := by
    dsimp [θ_z_zy]; rw [show ((θ_z + δθ : ℝ) : ℂ) * I = (θ_z : ℂ) * I + (δθ : ℂ) * I by push_cast; ring,
      exp_add, hθz_exp, hexp_δθ]; field_simp [hep_ne]
  have hθyzy_exp : exp ((θ_y_zy : ℂ) * I) = -e_zy := by
    dsimp [θ_y_zy]; rw [show ((θ_y + δθ : ℝ) : ℂ) * I = (θ_y : ℂ) * I + (δθ : ℂ) * I by push_cast; ring,
      exp_add, hθy_exp, hexp_δθ]; field_simp [hep_ne]
  have hshz := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_z_zy) hg_z.mg_h (by positivity)
    (by dsimp [θ_z_zy]; nlinarith only [hθz_lo, (abs_le.mp hδθ_le).1, hNS, hpi3])
    (by dsimp [θ_z_zy]; rw [hN3]; nlinarith only [hθz_hi, (abs_le.mp hδθ_le).2, hNsep, hNS, hpi3])
  have hshy_zy := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ_y_zy) hg_y.mg_h (by positivity)
    (by dsimp [θ_y_zy]; linarith only [hθy_lo, (abs_le.mp hδθ_le).1, hpi])
    (by dsimp [θ_y_zy]; linarith only [hθy_hi, (abs_le.mp hδθ_le).2, hpi])
  set x_z_near : ℂ := z' + (((21 / 10) * s_z : ℝ) : ℂ) * e_zy
  have hxznear_ann_z : x_z_near ∈ thinSlabHalfAnnulus z' (2 * s_z) (R_loc_z / (4 * c.C₂)) θ_z_zy := by
    have hinv : exp (-((θ_z_zy : ℂ) * I)) = e_zy⁻¹ := by rw [Complex.exp_neg, hθzzy_exp]
    have hmul : (x_z_near - z') * e_zy⁻¹ = (((21 / 10) * s_z : ℝ) : ℂ) := by
      dsimp [x_z_near]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hezy_ne, mul_one]
    have hnorm : ‖x_z_near - z'‖ = (21 / 10) * s_z := by
      dsimp [x_z_near]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_zy, mul_one]
    exact ⟨by rw [hinv, hmul, ofReal_re]; positivity, by rw [hnorm]; linarith only [hs_z],
      by rw [hnorm]; linarith only [hs_z_R, h8Rmin_lt_z, hRmin]⟩
  have hξ_znear := hshz.1 x_z_near hxznear_ann_z
  have hξ_znear_re : Real.exp (thinSlabHalfLog z' θ_z_zy x_z_near).re = (21 / 10) * s_z := by
    have hnorm_e : ‖exp (-((θ_z_zy : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnorm : ‖x_z_near - z'‖ = (21 / 10) * s_z := by
      dsimp [x_z_near]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_zy, mul_one]
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm]
    exact Real.exp_log (by positivity)
  have hqznear_C0 : g_z.Ψ (hg_z.w_map (thinSlabHalfLog z' θ_z_zy x_z_near)) ∈
      thinSlabExtrinsicBallComponent Y V y₀ (ρ / 2) := by
    have h1 := thin_slab_horiz_point_in_ball_comp hg_z pair_z.memV hs_z hscale_z hz_in hξ_znear hξ_znear_re.le
    have hsub : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) ((31 / 10) * s_z) ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₀)) (ρ / 2) := by
      intro q ⟨hqV, hqb⟩
      refine ⟨hqV, mem_ball.mpr ?_⟩
      change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < ρ / 2
      have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
        (coordinateToEuclidean (Y y₀))
      have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < (31 / 10) * s_z := mem_ball.mp hqb
      linarith only [htri, hqb', hz_dist0, hs_z_R, hρ_lo, hRmin]
    have hz_in_C0 : z ∈ thinSlabExtrinsicBallComponent Y V y₀ (ρ / 2) := by
      refine connectedComponentIn_mono y₀ ?_ hz_comp0
      intro q ⟨hqV, hqb⟩
      exact ⟨hqV, ball_subset_ball (by linarith only [hρ_lo, hRmin]) hqb⟩
    have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z ((31 / 10) * s_z) :=
      mem_connectedComponentIn ⟨pair_z.memV, mem_ball_self (by positivity)⟩
    change _ ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₀)) (ρ / 2)) y₀
    rw [connectedComponentIn_eq hz_in_C0]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz_self
      ((connectedComponentIn_subset _ _).trans hsub) h1
  have hfy_lt_fz_znear_old : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y x_z_near) <
      Y z 2 + hg_z.u_h (thinSlabHalfLog z' θ_z_zy x_z_near) := by
    have hgt := hC0_gt_y _ hqznear_C0
    have hgr := hshz.2.2.2.2 x_z_near hxznear_ann_z
    have hpr : spatialGraphProjection 0 1 (Y (g_z.Ψ (hg_z.w_map (thinSlabHalfLog z' θ_z_zy x_z_near)))) = x_z_near := by
      change spatialGraphProjection 0 1 (Y ((g_z.Ψ ∘ hg_z.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y z)) θ_z_zy x_z_near))) = x_z_near
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hY2 : Y (g_z.Ψ (hg_z.w_map (thinSlabHalfLog z' θ_z_zy x_z_near))) 2 =
        Y z 2 + hg_z.u_h (thinSlabHalfLog z' θ_z_zy x_z_near) := by simpa [euclideanGraph] using congrFun hgr 2
    rwa [hpr, hY2] at hgt
  let U₃ : Set ℂ := thinSlabMidStrip y₀' (2 * ρ') z' (2 * s_z) y' (2 * t)
  have hU₃_sub : ∀ w ∈ U₃, w ∈ thinSlabHalfAnnulus z' (2 * s_z) (R_loc_z / (4 * c.C₂)) θ_z_zy ∧
      w ∈ thinSlabHalfAnnulus y' (2 * t) (R_loc_y / (4 * c.C₂)) θ_y_zy := fun w hw =>
    thinSlabMidStrip_mem_halfAnnuli hy_ne_z (by positivity) (by positivity) hθzzy_exp hθyzy_exp
      (by rw [norm_sub_rev]; linarith only [hp_high, hz'_dist, h8Rmin_lt_z, hRmin])
      (by rw [norm_sub_rev]; linarith only [hp_high, h8Rmin_lt_y, hRmin]) hw
  have hxznear_U₃ : x_z_near ∈ U₃ := by
    have h1 : (x_z_near - z') * e_zy⁻¹ = (((21 / 10) * s_z : ℝ) : ℂ) := by
      dsimp [x_z_near]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hezy_ne, mul_one]
    have hnorm : ‖x_z_near - y₀'‖ < 2 * ρ' := by
      have htri := norm_add_le (x_z_near - z') (z' - y₀'); rw [sub_add_sub_cancel] at htri
      have hn : ‖x_z_near - z'‖ = (21 / 10) * s_z := by
        dsimp [x_z_near]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), he_zy, mul_one]
      linarith only [htri, hn, hz'_dist, hs_z_R, hρ_lo, hρ'_lo_ρ, hRmin]
    exact ⟨hnorm, by change 2 * s_z < ((x_z_near - z') * e_zy⁻¹).re; rw [h1, ofReal_re]; linarith only [hs_z],
      by change ((x_z_near - z') * e_zy⁻¹).re < ‖y' - z'‖ - 2 * t; rw [h1, ofReal_re]; linarith only [hyz_lo, hs_z_R, ht_ρ, hρ_lo, ht, hRmin]⟩
  have hfy_lt_fz_znear : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y_zy x_z_near) <
      Y z 2 + hg_z.u_h (thinSlabHalfLog z' θ_z_zy x_z_near) := by
    have hre_old : 0 < ((x_z_near - y') * exp (-((θ_y : ℂ) * I))).re := by
      rw [Complex.exp_neg, hθy_exp]
      have h1 : (x_z_near - y') * (-e_p)⁻¹ = (ρ' : ℂ) - (x_z_near - y₀') * e_p⁻¹ := by
        calc (x_z_near - y') * (-e_p)⁻¹ = ((y' - y₀') - (x_z_near - y₀')) * e_p⁻¹ := by rw [inv_neg]; ring
          _ = ((ρ' : ℂ) * e_p - (x_z_near - y₀')) * e_p⁻¹ := congrArg (fun x => (x - (x_z_near - y₀')) * e_p⁻¹) hp_dir
          _ = (ρ' : ℂ) - (x_z_near - y₀') * e_p⁻¹ := by rw [sub_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hdist_x : ‖x_z_near - y₀'‖ < ρ / 2 := by
        have htri := norm_add_le (x_z_near - z') (z' - y₀'); rw [sub_add_sub_cancel] at htri
        have hn : ‖x_z_near - z'‖ = (21 / 10) * s_z := by
          dsimp [x_z_near]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), he_zy, mul_one]
        linarith only [htri, hn, hz'_dist, hs_z_R, hρ_lo, hRmin]
      have hb : |((x_z_near - y₀') * e_p⁻¹).re| < ρ / 2 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]; exact hdist_x)
      rw [h1, sub_re, ofReal_re]; linarith only [(abs_lt.mp hb).2, hρ'_lo_ρ, hρ_pos]
    have hL := thin_slab_halfLog_eq_of_angle_close (y' := y') (w := x_z_near) (θ₁ := θ_y) (θ₂ := θ_y_zy)
      hre_old (hU₃_sub x_z_near hxznear_U₃).2.1
      (by dsimp [θ_y_zy]; rw [show θ_y - (θ_y + δθ) = -δθ by ring, abs_neg]; exact hδθ_le)
    rwa [← hL]
  set x_y_near : ℂ := y' - (((21 / 10) * t : ℝ) : ℂ) * e_zy
  have hxynear_U₃ : x_y_near ∈ U₃ := by
    have hyz_e : (y' - z') * e_zy⁻¹ = (‖y' - z'‖ : ℂ) := by
      dsimp [e_zy]; have hne : y' - z' ≠ 0 := norm_pos_iff.mp hyz_pos; field_simp [hne, hyz_pos.ne']
    have h1 : (x_y_near - z') * e_zy⁻¹ = ((‖y' - z'‖ - (21 / 10) * t : ℝ) : ℂ) := by
      rw [show x_y_near - z' = (y' - z') - (((21 / 10) * t : ℝ) : ℂ) * e_zy by dsimp [x_y_near]; ring,
        sub_mul, hyz_e, mul_assoc, mul_inv_cancel₀ hezy_ne, mul_one]; push_cast; ring
    have hnorm : ‖x_y_near - y₀'‖ < 2 * ρ' := by
      have htri := norm_add_le (x_y_near - y') (y' - y₀'); rw [sub_add_sub_cancel] at htri
      have hn : ‖x_y_near - y'‖ = (21 / 10) * t := by
        dsimp [x_y_near]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), he_zy, mul_one]
      linarith only [htri, hn, hρ'_lo_ρ, ht_ρ, ht, hρ_pos]
    exact ⟨hnorm, by change 2 * s_z < ((x_y_near - z') * e_zy⁻¹).re; rw [h1, ofReal_re]; linarith only [hyz_lo, hs_z_R, ht_ρ, hρ_lo, ht, hRmin],
      by change ((x_y_near - z') * e_zy⁻¹).re < ‖y' - z'‖ - 2 * t; rw [h1, ofReal_re]; linarith only [ht]⟩
  have hfy_lt_fz_ynear : Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y_zy x_y_near) <
      Y z 2 + hg_z.u_h (thinSlabHalfLog z' θ_z_zy x_y_near) :=
    thin_slab_clopen_graph_lt d (isOpen_thinSlabMidStrip _ _ _ _ _ _)
      (convex_thinSlabMidStrip _ _ _ _ _ _).isPreconnected
      (hshy_zy.2.2.1.mono (fun w hw => (hU₃_sub w hw).2)) (fun w hw => hshy_zy.2.2.2.1 w (hU₃_sub w hw).2)
      (fun w hw => hshy_zy.2.2.2.2 w (hU₃_sub w hw).2)
      (hshz.2.2.1.mono (fun w hw => (hU₃_sub w hw).1)) (fun w hw => hshz.2.2.2.1 w (hU₃_sub w hw).1)
      (fun w hw => hshz.2.2.2.2 w (hU₃_sub w hw).1) hxznear_U₃ hfy_lt_fz_znear x_y_near hxynear_U₃
  -- Step 4: T2b on `C_y` against `Φ_z(θ_z_zy)`.
  let U_y : Set ℂ := ball y' ((31 / 10) * t)
  have hUy_sub_z : U_y ⊆ thinSlabHalfAnnulus z' (2 * s_z) (R_loc_z / (4 * c.C₂)) θ_z_zy := by
    intro w hw
    have hwd : ‖w - y'‖ < (31 / 10) * t := by simpa [U_y, mem_ball, dist_eq_norm] using hw
    have hinv : exp (-((θ_z_zy : ℂ) * I)) = e_zy⁻¹ := by rw [Complex.exp_neg, hθzzy_exp]
    have hyz_e : (y' - z') * e_zy⁻¹ = (‖y' - z'‖ : ℂ) := by
      dsimp [e_zy]; have hne : y' - z' ≠ 0 := norm_pos_iff.mp hyz_pos; field_simp [hne, hyz_pos.ne']
    have h1 : (w - z') * e_zy⁻¹ = (‖y' - z'‖ : ℂ) + (w - y') * e_zy⁻¹ := by
      rw [show w - z' = (y' - z') + (w - y') by ring, add_mul, hyz_e]
    have hb : |((w - y') * e_zy⁻¹).re| < (31 / 10) * t :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_zy, inv_one, mul_one]; exact hwd)
    have hre_gt : ‖y' - z'‖ - (31 / 10) * t < ((w - z') * e_zy⁻¹).re := by
      rw [h1, add_re, ofReal_re]; linarith only [(abs_lt.mp hb).1]
    have hnorm_eq : ‖w - z'‖ = ‖(w - z') * e_zy⁻¹‖ := by rw [norm_mul, norm_inv, he_zy, inv_one, mul_one]
    have htri := norm_add_le (w - y') (y' - z'); rw [sub_add_sub_cancel] at htri
    have hyz_hi : ‖y' - z'‖ < 2 * R_min := by
      have ht2 := norm_add_le (y' - y₀') (y₀' - z'); rw [sub_add_sub_cancel, norm_sub_rev y₀' z'] at ht2
      linarith only [ht2, hp_high, hz'_dist, hRmin]
    exact ⟨by rw [hinv]; linarith only [hre_gt, hyz_lo, ht_ρ, ht, hρ_pos],
      by rw [hnorm_eq]; exact lt_of_lt_of_le (by linarith only [hre_gt, hyz_lo, hs_z_R, ht_ρ, hρ_lo, ht, hRmin]) (Complex.re_le_norm _),
      by linarith only [htri, hwd, hyz_hi, ht_ρ, hρ_hi, h8Rmin_lt_z, hRmin]⟩
  have hy_not_z : y ∉ ((g_z.Ψ ∘ hg_z.w_map) ∘ thinSlabHalfLog z' θ_z_zy) '' U_y := by
    rintro ⟨w, hw, hΦw⟩
    have hξ := hshz.1 w (hUy_sub_z hw)
    have hwd : ‖w - y'‖ < (31 / 10) * t := by simpa [U_y, mem_ball, dist_eq_norm] using hw
    have hnorm_ge : ρ / 2 < ‖w - z'‖ := by
      have htri := norm_add_le (w - z') (y' - w); rw [sub_add_sub_cancel', norm_sub_rev y' w] at htri
      linarith only [htri, hwd, hyz_lo, ht_ρ, ht, hρ_pos]
    have hcurv := hg_z.mg_h.curvature _ hξ
    have hnorm_e : ‖exp (-((θ_z_zy : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hexp_re : Real.exp (thinSlabHalfLog z' θ_z_zy w).re = ‖w - z'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log (lt_trans (by positivity) hnorm_ge)
    rw [hexp_re] at hcurv
    change Real.sqrt 2 * surfaceCurvatureScale Y (((g_z.Ψ ∘ hg_z.w_map) ∘ thinSlabHalfLog z' θ_z_zy) w) * ‖w - z'‖ ≤
      2 * (1 / 1000 + c.ε) at hcurv
    rw [hΦw, pair_y.scale_eq] at hcurv
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    have hlb : (64 : ℝ) * c.C₁ ≤ Real.sqrt 2 * (c.C₁ / t) * ‖w - z'‖ := by
      have h1 : (c.C₁ / t) * (64 * t) ≤ (c.C₁ / t) * ‖w - z'‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [hnorm_ge, ht_ρ]) (div_nonneg (by linarith only [hC₁]) ht.le)
      have h2 : (c.C₁ / t) * (64 * t) = 64 * c.C₁ := by field_simp [ht.ne']
      have h3 : (c.C₁ / t) * ‖w - z'‖ ≤ Real.sqrt 2 * (c.C₁ / t) * ‖w - z'‖ := by
        have hnn : 0 ≤ (c.C₁ / t) * ‖w - z'‖ := mul_nonneg (div_nonneg (by linarith only [hC₁]) ht.le) (norm_nonneg _)
        nlinarith only [hsqrt1, hnn]
      linarith only [h1, h2, h3]
    linarith only [hcurv, hlb, c.hε_le_1000, hC₁]
  have hy_comp_y : y ∈ thinSlabExtrinsicBallComponent Y V y ((31 / 10) * t) :=
    mem_connectedComponentIn ⟨pair_y.memV, mem_ball_self (by positivity)⟩
  have hξ_ynear := hshy_zy.1 x_y_near (hU₃_sub x_y_near hxynear_U₃).2
  have hξ_ynear_re : Real.exp (thinSlabHalfLog y' θ_y_zy x_y_near).re = (21 / 10) * t := by
    have hnorm_e : ‖exp (-((θ_y_zy : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnorm : ‖x_y_near - y'‖ = (21 / 10) * t := by
      dsimp [x_y_near]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he_zy, mul_one]
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm]
    exact Real.exp_log (by positivity)
  have hqynear_Cy := thin_slab_horiz_point_in_ball_comp hg_y pair_y.memV ht hscale_y hy_in hξ_ynear hξ_ynear_re.le
  have hqynear_lt : Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y_zy x_y_near))) 2 <
      Y z 2 + hg_z.u_h (thinSlabHalfLog z' θ_z_zy
        (spatialGraphProjection 0 1 (Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y_zy x_y_near)))))) := by
    have hgr := hshy_zy.2.2.2.2 x_y_near (hU₃_sub x_y_near hxynear_U₃).2
    have hpr : spatialGraphProjection 0 1 (Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y_zy x_y_near)))) = x_y_near := by
      change spatialGraphProjection 0 1 (Y ((g_y.Ψ ∘ hg_y.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_y_zy x_y_near))) = x_y_near
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hY2 : Y (g_y.Ψ (hg_y.w_map (thinSlabHalfLog y' θ_y_zy x_y_near))) 2 =
        Y y 2 + hg_y.u_h (thinSlabHalfLog y' θ_y_zy x_y_near) := by simpa [euclideanGraph] using congrFun hgr 2
    rwa [hpr, hY2]
  have hy_lt_zzy := thin_slab_clopen_component_lt d isOpen_ball
    (hshz.2.2.1.mono hUy_sub_z) (fun w hw => hshz.2.2.2.1 w (hUy_sub_z hw))
    (fun w hw => hshz.2.2.2.2 w (hUy_sub_z hw))
    (Subset.rfl : ball y' ((31 / 10) * t) ⊆ U_y) hy_comp_y hy_not_z hqynear_Cy hqynear_lt y hy_comp_y
  have hy'_re_p : 0 < ((y' - z') * exp (-((θ_z : ℂ) * I))).re := by
    rw [Complex.exp_neg, hθz_exp]
    have h1 : (y' - z') * e_p⁻¹ = (ρ' : ℂ) + (y₀' - z') * e_p⁻¹ := by
      calc (y' - z') * e_p⁻¹ = ((y' - y₀') + (y₀' - z')) * e_p⁻¹ := by ring
        _ = ((ρ' : ℂ) * e_p + (y₀' - z')) * e_p⁻¹ := congrArg (fun x => (x + (y₀' - z')) * e_p⁻¹) hp_dir
        _ = (ρ' : ℂ) + (y₀' - z') * e_p⁻¹ := by rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
    have hb : |((y₀' - z') * e_p⁻¹).re| < R_min / 16 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one, norm_sub_rev]; exact hz'_dist)
    rw [h1, add_re, ofReal_re]; linarith only [hp_low, (abs_lt.mp hb).1, hRmin]
  have hLz := thin_slab_halfLog_eq_of_angle_close (y' := z') (w := y') (θ₁ := θ_z_zy) (θ₂ := θ_z)
    (hUy_sub_z (mem_ball_self (by positivity))).1 hy'_re_p
    (by dsimp [θ_z_zy]; rw [add_sub_cancel_left]; exact hδθ_le)
  rwa [hLz] at hy_lt_zzy

/-- **Node C2 (`thin_slab_below_stack_and_cone`)**:
combines Case A (`ρ / 4 ≤ |Y y 2 - Y y₀ 2|`) and Case B (the 4-step Clopen Sheet Lemma chain
with `thin_slab_cor_III13_and_III18`, `thin_slab_uts_height_at_point`, and
`thin_slab_sheet_lt_exact_of_wide`) to prove the conical decay `(c.δ / 3) * dist (X y) (X y₀) ≤ Y y₀ 2 - Y y 2`. -/
theorem thin_slab_below_stack_and_cone {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (hnest : ∀ {y : M} {s R_loc : ℝ}
      (hp : ThinSlabPairIII11 d c.C₁ 8 y s)
      (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
      (hscale : 8 * c.C₂ * c.C₀ * s < R_loc) (hy_h : Y y 2 ≤ c.β_II13 * R_loc)
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
      {y' : M} {s' R_loc' : ℝ}
      (hp' : ThinSlabPairIII11 d c.C₁ 8 y' s')
      (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
      (hscale' : 8 * c.C₂ * c.C₀ * s' < R_loc') (hy'_h : Y y' 2 ≤ c.β_II13 * R_loc')
      (hy_h' : Y y 2 ≤ c.β_II13 * R_loc')
      (g' : ThinSlabPairGraph d y' s' R_loc' part3N c.ε c.C₂ c.C₃),
      R_loc' + 4 * c.C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc →
      y' ∈ (oh_of hp hR hB hscale hy_h g).SigmaMinus →
      thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
        (oh_of hp hR hB hscale hy_h g).SigmaMinus \
          ((oh_of hp hR hB hscale hy_h g).E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) →
      ((4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
        32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
       (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) →
      (oh_of hp' hR' hB' hscale' hy'_h g').SigmaMinus ⊆
        (oh_of hp hR hB hscale hy_h g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))
    (htilt_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000)
    {y₀ : M} {s₀ R_loc₀ R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hR₀_lo : r / 8 ≤ R_loc₀) (hR₀_hi : R_loc₀ ≤ r / 4)
    (hy₀_in : dist (coordinateToEuclidean (Y y₀)) 0 ≤ 13 * r / 8)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc₀)
    (g₀ : ThinSlabPairGraph d y₀ s₀ R_loc₀ part3N c.ε c.C₂ c.C₃)
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    (hscale₀_C₀ : 8 * c.C₂ * c.C₀ * s₀ < R_loc₀)
    (hβ₀_R : Y y₀ 2 ≤ c.β_II13 * R_loc₀)
    (hy₀_h : Y y₀ 2 + c.C_b * s₀ ≤ c.β₀ * r)
    (hs₀_Cbar_Cb : c.C_b * s₀ ≤ (R_loc₀ / 4) / c.Cbar)
    (hs_anc_lo : 2 * Real.exp 1 * part3Muts * s₀ ≤ hsUtsEtaAnc c * hsUtsR2Min c * r)
    (hs_uts_s : 6 * (utsPairFactor * c.ε) *
      Real.sqrt (part3Muts * s₀ / (hsUtsEtaAnc c * hsUtsR2Min c * r)) ≤ c.δ / 64)
    (hs_sin_r : 15 * (Real.exp 1 * part3Muts * s₀) / (hsUtsEtaAnc c * hsUtsR2Min c * r) ≤ c.δ / 64)
    (hs_y_r : 3 * Y y₀ 2 / (hsUtsEtaAnc c * hsUtsR2Min c * r) ≤ c.δ / 64)
    (hRmin_lo : c.C * s₀ < R_min) (hRmin_hi : R_min ≤ c.C_b * s₀ / 2)
    (hκ_min : ∀ q ∈ (oh_of (pair₀.mono c.hR₁) (by linarith only [hR₀_lo, d.r_pos])
        (by linarith only [hy₀_in, hR₀_hi, d.r_pos]) hscale₀_C₀ hβ₀_R g₀).SigmaMinus,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < R_min →
      surfaceCurvatureScale Y q ≤ 4 * c.C₁ / s₀)
    {y : M} {t : ℝ} (pair_y : ThinSlabPairIII11 d c.C₁ c.R₁ y t)
    (hy_sm : y ∈ (oh_of (pair₀.mono c.hR₁) (by linarith only [hR₀_lo, d.r_pos])
        (by linarith only [hy₀_in, hR₀_hi, d.r_pos]) hscale₀_C₀ hβ₀_R g₀).SigmaMinus)
    (hρ_lo : R_min / 2 ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)))
    (hρ_hi : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ (3 / 2) * R_min)
    (ht_hi : 2 * c.C * t ≤ R_min / 2)
    (hball_y_sm : thinSlabIntrinsicClosedBall d y
        (dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) / 2) ⊆
      (oh_of (pair₀.mono c.hR₁) (by linarith only [hR₀_lo, d.r_pos])
        (by linarith only [hy₀_in, hR₀_hi, d.r_pos]) hscale₀_C₀ hβ₀_R g₀).SigmaMinus) :
    (c.δ / 3) * dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤ Y y₀ 2 - Y y 2 := by
  have hr : 0 < r := d.r_pos
  have hR₀_pos : 0 < R_loc₀ := by linarith only [hR₀_lo, hr]
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have ht : 0 < t := pair_y.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hNS : 10 < part3SepSheets := part3SepSheets_gt_ten
  have hpi : 0 < Real.pi := Real.pi_pos
  have hRmin : 0 < R_min := lt_trans (by nlinarith only [hC64, hs₀]) hRmin_lo
  set oh₀ := oh_of (pair₀.mono c.hR₁) hR₀_pos (by linarith only [hy₀_in, hR₀_hi, hr]) hscale₀_C₀ hβ₀_R g₀
  set ρ : ℝ := dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
  have hs₀_ρ : 32 * s₀ < ρ := by
    have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
    linarith only [h1, hρ_lo]
  have ht_ρ : 128 * t ≤ ρ := by
    have h1 : 128 * t ≤ 2 * c.C * t := by nlinarith only [hC64, ht]
    linarith only [h1, ht_hi, hρ_lo]
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hs₀_Cbar : s₀ * c.Cbar ≤ R_loc₀ / 2 := (le_div_iff₀ hCbar_pos).mp hg₀.hs_Cbar
  have h8Rmin_lt_half : 8 * R_min < (R_loc₀ / 2) / (4 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]
    have h1 : 8 * R_min ≤ 4 * c.C_b * s₀ := by linarith only [hRmin_hi]
    have h2 : 4 * c.C_b * s₀ * (4 * c.C₂) = s₀ * (16 * c.C₂ * c.C_b) := by ring
    have hexp : 1 ≤ Real.exp (part3SepSheets + 2) := Real.one_le_exp (by linarith only [hNS])
    have h3 : 16 * c.C₂ * c.C_b < 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by
      have ha : 0 < c.C₂ * c.C_b := by nlinarith only [hC₂, hCb]
      nlinarith only [ha, hexp]
    have h4 : s₀ * (16 * c.C₂ * c.C_b) < s₀ * c.Cbar :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h3 c.hCbar_ge_sepDom) hs₀
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith only [hC₂] : 0 ≤ 4 * c.C₂)
    linarith only [hmul, h2, h4, hs₀_Cbar]
  have h8Rmin_lt₀ : 8 * R_min < R_loc₀ / (4 * c.C₂) :=
    lt_of_lt_of_le h8Rmin_lt_half (div_le_div_of_nonneg_right (by linarith only [hR₀_pos]) (by linarith only [hC₂]))
  have hRmin_lt_r16 : (3 / 2) * R_min < r / 8 := by
    have h1 : (R_loc₀ / 2) / (4 * c.C₂) ≤ r / 256 := by
      rw [div_le_div_iff₀ (by linarith only [hC₂]) (by norm_num)]; nlinarith only [hC₂, hR₀_hi, hr]
    linarith only [h8Rmin_lt_half, h1, hRmin, hr]
  have hy_in : dist (coordinateToEuclidean (Y y)) 0 + R_loc₀ < 2 * r := by
    have htri := dist_triangle (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) 0
    linarith only [htri, hρ_hi, hRmin_lt_r16, hy₀_in, hR₀_hi, hr]
  have hscale_y : 4 * c.C₂ * t < R_loc₀ := by
    have h1 : 8 * R_min * (4 * c.C₂) < R_loc₀ := (lt_div_iff₀ (by linarith only [hC₂])).mp h8Rmin_lt₀
    have h2 : t < 8 * R_min := by linarith only [ht_ρ, hρ_hi, hRmin]
    have h3 := mul_lt_mul_of_pos_left h2 (by linarith only [hC₂] : 0 < 4 * c.C₂)
    linarith only [h1, h3]
  have ht_Cbar : t ≤ (R_loc₀ / 2) / c.Cbar := by
    have h1 : t ≤ c.C_b * s₀ := by linarith only [ht_ρ, hρ_hi, hRmin_hi, ht, hRmin]
    have h2 : (R_loc₀ / 4) / c.Cbar ≤ (R_loc₀ / 2) / c.Cbar :=
      div_le_div_of_nonneg_right (by linarith only [hR₀_pos]) hCbar_pos.le
    exact h1.trans (hs₀_Cbar_Cb.trans h2)
  have hscale_y_C₀ : 8 * c.C₂ * c.C₀ * t < R_loc₀ := by
    have hmul : t * c.Cbar ≤ R_loc₀ / 2 := (le_div_iff₀ hCbar_pos).mp ht_Cbar
    have ha : 0 < c.C₂ * c.C₀ := by have := c.hC₀; positivity
    have h1 : 8 * c.C₂ * c.C₀ < c.Cbar := by linarith only [ha, c.hCbar_ge_C₀]
    nlinarith only [h1, hmul, ht, hR₀_pos]
  have hy_β : Y y 2 ≤ c.β_II13 * R_loc₀ := by
    have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y) (Q := Y y₀)
    have hv_le : Y y 2 - Y y₀ 2 ≤ ρ := by
      nlinarith only [hsq, sq_nonneg ‖spatialGraphProjection 0 1 (Y y) - spatialGraphProjection 0 1 (Y y₀)‖,
        dist_nonneg (x := coordinateToEuclidean (Y y)) (y := coordinateToEuclidean (Y y₀))]
    have hy_le : Y y 2 ≤ c.β₀ * r := by linarith only [hv_le, hρ_hi, hRmin_hi, hy₀_h, hRmin]
    have h1 : c.β₀ * r ≤ (c.β_II13 / 16) * r := mul_le_mul_of_nonneg_right (by linarith only [c.hβ₀_II13]) hr.le
    have h2 : (c.β_II13 / 16) * r ≤ c.β_II13 * R_loc₀ := by nlinarith only [hR₀_lo, c.hβ_II13, hr]
    exact hy_le.trans (h1.trans h2)
  obtain ⟨g_y⟩ := c.thmII22 M Y V r β d y t R_loc₀ (pair_y.mono c.hR₁) hR₀_pos hy_in hscale_y
  have htilt_y := htilt_of (pair_y.mono c.hR₁) hscale_y_C₀ hy_β g_y
  obtain ⟨hg_y⟩ := thin_slab_horizontal_regraph_with_sep c d pair_y.memV ht
    (by linarith only [hR₀_lo, hr]) hscale_y g_y ht_Cbar htilt_y
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y' := spatialGraphProjection 0 1 (Y y)
  have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
  by_cases hcaseA : ρ / 4 ≤ |Y y 2 - Y y₀ 2|
  · rcases lt_or_ge (Y y 2 - Y y₀ 2) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hcaseA
      have hδ12 := c.hδ_le_half
      nlinarith only [hcaseA, hδ12, hρ_pos]
    · rw [abs_of_nonneg hpos] at hcaseA
      exact (order_caseA_contradiction hs₀ ht hRmin oh₀ hg₀ hg_y hscale₀ hscale_y
        h8Rmin_lt₀ h8Rmin_lt₀ hy_sm hρ_hi hs₀_ρ ht_ρ hball_y_sm hcaseA).elim
  · push Not at hcaseA
    set ρ' : ℝ := ‖y' - y₀'‖
    have hρ'_hi_ρ : ρ' ≤ ρ := norm_spatialGraphProjection_sub_le_dist (Y y) (Y y₀)
    have hρ'_lo_ρ : (7 / 8) * ρ < ρ' := by
      have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y) (Q := Y y₀)
      have hv2 : (Y y 2 - Y y₀ 2) ^ 2 < (ρ / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hcaseA (abs_nonneg _) (by norm_num)
      have h1 : ((7 / 8) * ρ) ^ 2 < ρ' ^ 2 := by nlinarith only [hsq, hv2, hρ_pos]
      nlinarith only [h1, norm_nonneg (y' - y₀'), hρ_pos]
    have hρ'_pos : 0 < ρ' := lt_trans (by positivity) hρ'_lo_ρ
    have hp_low : (7 / 16) * R_min ≤ ρ' := by linarith only [hρ'_lo_ρ, hρ_lo]
    have hp_high : ρ' ≤ (3 / 2) * R_min := hρ'_hi_ρ.trans hρ_hi
    set e_p : ℂ := (y' - y₀') / (ρ' : ℂ)
    have he_p : ‖e_p‖ = 1 := by
      dsimp only [e_p]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ'_pos.le, div_self hρ'_pos.ne']
    have hp_dir : y' - y₀' = (ρ' : ℂ) * e_p := by dsimp only [e_p]; field_simp [hρ'_pos.ne']
    obtain ⟨z, s_z, R_loc_z, pair_z, g_z, hg_z, θ_z, h_top, hRz_lo, -, -, hz_comp0, hz_dist0, hz_in, hs_z_R, hscale_z,
        hθz_lo, hθz_hi, hθz_exp, htop_lt_g0, hstack_drop⟩ :=
      thin_slab_cor_III13_and_III18 c d hHS oh_of hnest htilt_of pair₀ hR₀_lo hR₀_hi hy₀_in hscale₀ g₀ hg₀ hscale₀_C₀ hβ₀_R
        hy₀_h hs₀_Cbar_Cb hRmin_lo hRmin_hi hκ_min he_p hp_low hp_high hp_dir
    have h8Rmin_lt_z : 8 * R_min < R_loc_z / (4 * c.C₂) :=
      lt_of_lt_of_le h8Rmin_lt_half (div_le_div_of_nonneg_right hRz_lo (by linarith only [hC₂]))
    obtain ⟨w_exact, hwex_mem, hwex_proj, hwex_lo, hwex_hi, huts_bd⟩ :=
      thin_slab_uts_height_at_point c d hHS pair₀ (by linarith only [hR₀_lo, hr]) hscale₀ g₀ hg₀
        hs_anc_lo hs_uts_s hs_sin_r hs_y_r hRmin_lo hRmin_hi hp_low hp_high
    have htop_lt_wex : h_top < Y (g₀.Ψ w_exact) 2 :=
      thin_slab_sheet_lt_exact_of_wide pair₀ hscale₀ hg₀ hRmin_lo (by linarith only [h8Rmin_lt₀, hRmin])
        he_p hp_low hp_high hp_dir hwex_mem hwex_proj hwex_lo hwex_hi htop_lt_g0
    have hneg_ep : ‖-e_p‖ = 1 := by rw [norm_neg]; exact he_p
    obtain ⟨θ_y, hθy_lo, hθy_lt, hθy_exp⟩ := thin_slab_exists_angle_in_band (hg_y.α_h + 2 * Real.pi) hneg_ep
    have hθy_hi : θ_y ≤ hg_y.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 2 * Real.pi := by
      rw [hN3]; nlinarith only [hθy_lt, hN30', hpi]
    have hC0_gt_y := order_caseB_step12 pair₀ pair_y oh₀ hg₀ hg_y (by linarith only [hy₀_in, hR₀_hi, hr])
      hy_in hscale₀ hscale_y hRmin h8Rmin_lt₀ h8Rmin_lt₀ hy_sm hρ_hi hs₀_ρ ht_ρ hρ'_lo_ρ he_p hp_dir hθy_lo hθy_hi hθy_exp
    have hbelow_z := order_caseB_step34 pair_y pair_z hg_y hg_z hy_in hz_in hscale_y hscale_z
      hRmin h8Rmin_lt₀ h8Rmin_lt_z hρ_lo hρ_hi ht_ρ hρ'_lo_ρ he_p hp_low hp_high hp_dir hz_comp0 hz_dist0 hs_z_R
      hθz_lo hθz_hi hθz_exp hθy_lo hθy_hi hθy_exp hC0_gt_y
    have hsep_ge_4δ : 4 * c.δ ≤ c.C₆ * (s₀ / ρ') ^ part3SepExp := by
      have hratio : 2 / (3 * c.C_b) ≤ s₀ / ρ' := by
        rw [div_le_div_iff₀ (by positivity) hρ'_pos]
        have h1 : ρ' ≤ (3 / 4) * c.C_b * s₀ := hp_high.trans (by linarith only [hRmin_hi])
        nlinarith only [h1, hCb, hs₀]
      have hrpow := Real.rpow_le_rpow (by positivity) hratio part3SepExp_pos.le
      have hC₆_pos : 0 < c.C₆ := by rw [c.hC₆_def]; have := part3HarnackFactor_pos; have := c.hC₃; have := c.hC₄; positivity
      have h1 := mul_le_mul_of_nonneg_left hrpow hC₆_pos.le
      linarith only [c.hδ_le_sep, h1]
    have hsep_ge_4δ_ρ' : 4 * c.δ * ρ' ≤ c.C₆ * (s₀ / ρ') ^ part3SepExp * ρ' :=
      mul_le_mul_of_nonneg_right hsep_ge_4δ hρ'_pos.le
    have hdrop_tot : (11 / 5) * c.δ * ρ' ≤ Y y₀ 2 - Y y 2 := by
      have hu := (abs_le.mp huts_bd).2
      linarith only [hu, htop_lt_wex, hstack_drop, hbelow_z, hsep_ge_4δ_ρ']
    have h1 : (c.δ / 3) * ρ ≤ (11 / 5) * c.δ * ρ' := by nlinarith only [hρ'_lo_ρ, c.hδ_pos, hρ_pos]
    exact h1.trans hdrop_tot

end TwoAxisHelicoid.HSStack
