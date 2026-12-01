import TwoAxisHelicoid.ThinSlabStackingAux

/-!
# UTS exact-sheet height decay at `p` (Node C2 UTS bridge)

Produces a central point `w_exact ∈ Ω₀` with `spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p`
satisfying the UTS height decay bound consumed by Node C2 (`ThinSlabStackingOrder`).

Factored into three sub-theorems for fast elaboration:
* `uts_exists_exact_point`: Steps 1–2 (exact central lift `w_exact ∈ Ω₀` projecting to `p`);
* `uts_outer_tilt_at_sheet`: Step 3 (UTS outer-tilt transfer at an arbitrary central sheet `ℓ`);
* `thin_slab_uts_height_at_point`: Step 4 (UTS radial integration and height decay at `p`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## Steps 1–2: exact central lift `w_exact ∈ Ω₀` projecting to `p` -/

/-- Produces an exact central point `w_exact ∈ Ω₀` with `Π(Y (g₀.Ψ w_exact)) = p`,
angle in `(g₀.α + π N - π - 1, g₀.α + π N + π + 1)`, and radius in `[(7/10) ρ', (11/10) ρ']`. -/
private theorem uts_exists_exact_point {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y₀ : M} {s₀ R_loc R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    (g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃)
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    (hRmin_lo : c.C * s₀ < R_min) (hRmin_hi : R_min ≤ c.C_b * s₀ / 2)
    {p : ℂ}
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min) :
    ∃ w_exact ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
      spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p ∧
      g₀.α + Real.pi * (part3N : ℝ) - Real.pi - 1 < w_exact.im ∧
      w_exact.im < g₀.α + Real.pi * (part3N : ℝ) + Real.pi + 1 ∧
      (7 / 10) * ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ Real.exp w_exact.re ∧
      Real.exp w_exact.re ≤ (11 / 10) * ‖p - spatialGraphProjection 0 1 (Y y₀)‖ := by
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₂_pos : 0 < c.C₂ := by linarith only [hC₂]
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hNuts : 2 * utsGrowthSheets + 24 ≤ (part3N : ℝ) := part3N_ge_uts
  have hNU10 : 10 < utsGrowthSheets := utsGrowthSheets_gt_ten
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set ρ' : ℝ := ‖p - y₀'‖
  have hρ'_lo_s : 28 * s₀ < ρ' := by
    have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
    linarith only [hp_low, h1]
  have hρ'_pos : 0 < ρ' := by linarith only [hρ'_lo_s, hs₀]
  have hs₀_Cbar_mul : s₀ * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hg₀.hs_Cbar
  set vp_vec : Fin 3 → ℝ := g₀.T ![(p - y₀').re, (p - y₀').im, 0]
  set u_p : ℂ := ⟨vp_vec 0, vp_vec 1⟩
  set a_inv : Fin 3 → ℝ := g₀.T.symm ![0, 0, 1]
  have ha_unit : (g₀.T ![0, 0, 1]) 0 ^ 2 + (g₀.T ![0, 0, 1]) 1 ^ 2 + (g₀.T ![0, 0, 1]) 2 ^ 2 = 1 := by
    have h1 := g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    nlinarith only [h1]
  have hainv2 : a_inv 2 = (g₀.T ![0, 0, 1]) 2 := by
    have h1 := orthogonal_symm_dot_right g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
      mul_one, zero_add] at h1
    exact h1
  have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
    have h1 := orthogonal_symm g₀.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 0 * 0 + 0 * 0 + 1 * 1 at h1
    nlinarith only [h1]
  have hsin_inv : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₀.htilt_g 2
    rw [Real.sq_sqrt (by positivity)] at h
    rw [hainv2] at hainv_unit
    linarith only [hainv_unit, ha_unit, h]
  have hvp_norm_sq : vp_vec 0 ^ 2 + vp_vec 1 ^ 2 + vp_vec 2 ^ 2 = ρ' ^ 2 := by
    have h1 := g₀.mg.orthogonal ![(p - y₀').re, (p - y₀').im, 0] ![(p - y₀').re, (p - y₀').im, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
    have h2 : ρ' ^ 2 = (p - y₀').re ^ 2 + (p - y₀').im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change vp_vec 0 * vp_vec 0 + vp_vec 1 * vp_vec 1 + vp_vec 2 * vp_vec 2 = _ at h1
    nlinarith only [h1, h2]
  have hvp2_le : |vp_vec 2| ≤ (1 / 1000) * ρ' := by
    have hvp2_eq : vp_vec 2 = (p - y₀').re * a_inv 0 + (p - y₀').im * a_inv 1 := by
      have hdot := g₀.mg.orthogonal ![(p - y₀').re, (p - y₀').im, 0] a_inv
      simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hdot
      exact hdot
    have h2 : (p - y₀').re ^ 2 + (p - y₀').im ^ 2 = ρ' ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcs : vp_vec 2 ^ 2 ≤ ((1 / 1000) * ρ') ^ 2 := by
      rw [hvp2_eq]
      have h1 : ((p - y₀').re * a_inv 0 + (p - y₀').im * a_inv 1) ^ 2 ≤
          ((p - y₀').re ^ 2 + (p - y₀').im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
        nlinarith only [sq_nonneg ((p - y₀').re * a_inv 1 - (p - y₀').im * a_inv 0)]
      have h3 := mul_le_mul_of_nonneg_left hsin_inv (sq_nonneg ρ')
      rw [h2] at h1
      linarith only [h1, h3, show ρ' ^ 2 * (1 / 1000 : ℝ) ^ 2 = ((1 / 1000) * ρ') ^ 2 by ring]
    exact abs_le_of_sq_le_sq hcs (by positivity)
  have hup_ge : (999 / 1000) * ρ' ≤ ‖u_p‖ := by
    have h1 : ‖u_p‖ ^ 2 = vp_vec 0 ^ 2 + vp_vec 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_p]; ring
    have h2 : vp_vec 2 ^ 2 ≤ ((1 / 1000) * ρ') ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvp2_le 2
    nlinarith only [h1, h2, hvp_norm_sq, norm_nonneg u_p, hρ'_pos]
  have hup_le : ‖u_p‖ ≤ ρ' := by
    have h1 : ‖u_p‖ ^ 2 = vp_vec 0 ^ 2 + vp_vec 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_p]; ring
    nlinarith only [h1, hvp_norm_sq, sq_nonneg (vp_vec 2), norm_nonneg u_p, hρ'_pos]
  have hup_pos : 0 < ‖u_p‖ := by linarith only [hup_ge, hρ'_pos]
  set e_up : ℂ := u_p / (‖u_p‖ : ℂ)
  have heup_norm : ‖e_up‖ = 1 := by
    dsimp only [e_up]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hup_pos.le, div_self hup_pos.ne']
  obtain ⟨θ_p, hθp_lo, hθp_lt, hθp_exp⟩ :=
    thin_slab_exists_angle_in_band (g₀.α + Real.pi * (part3N : ℝ) - Real.pi) heup_norm
  set w_ap : ℂ := (Real.log ‖u_p‖ : ℂ) + (θ_p : ℂ) * I
  have hexp_wap : exp w_ap = u_p := by
    dsimp only [w_ap]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hup_pos, hθp_exp]
    dsimp only [e_up]; field_simp [hup_pos.ne']
  have hρ'_lt_outer : Real.exp 1 * ρ' < R_loc / (2 * c.C₂) := by
    rw [lt_div_iff₀ (by positivity)]
    have hρ'_le : ρ' ≤ (3 / 4) * c.C_b * s₀ := by linarith only [hp_high, hRmin_hi]
    have h1 : Real.exp 1 * ρ' ≤ Real.exp 1 * ((3 / 4) * c.C_b * s₀) :=
      mul_le_mul_of_nonneg_left hρ'_le (Real.exp_pos 1).le
    have h2 : Real.exp 1 * ((3 / 4) * c.C_b * s₀) * (2 * c.C₂) < s₀ * (64 * c.C₂ * c.C_b) := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 < c.C₂ * c.C_b * s₀ := by positivity
      nlinarith only [he3, hpos]
    have h3 : s₀ * (64 * c.C₂ * c.C_b) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_Cb hs₀.le
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * c.C₂)
    have hR_pos : 0 < R_loc := lt_trans (by positivity) hscale₀
    linarith only [hmul, h2, h3, hs₀_Cbar_mul, hR_pos]
  have hball_wap : ball w_ap 1 ⊆ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hz)
    have him := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm _) hz)
    simp only [sub_re, sub_im, w_ap, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
    have hlo_re : Real.log (s₀ / 4) < z.re := by
      have h1 : Real.exp 1 * (s₀ / 4) < ‖u_p‖ := by
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith only [he3, hup_ge, hρ'_lo_s, hs₀]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h2
      linarith only [h2, hre.1]
    have hhi_re : z.re < Real.log (R_loc / (2 * c.C₂)) := by
      have h1 : Real.exp 1 * ‖u_p‖ < R_loc / (2 * c.C₂) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hup_le (Real.exp_pos 1).le) hρ'_lt_outer
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul (Real.exp_pos 1).ne' hup_pos.ne', Real.log_exp] at h2
      linarith only [h2, hre.2]
    refine ⟨hlo_re, hhi_re, ?_, ?_⟩
    · nlinarith only [him.1, hθp_lo, hNuts, hNU10, hpi3]
    · nlinarith only [him.2, hθp_lt, hNuts, hNU10, hpi3]
  have hlam : Real.sqrt ((g₀.T ![0, 0, 1] 0) ^ 2 + (g₀.T ![0, 0, 1] 1) ^ 2) + c.ε ≤ 1 / 2 := by
    linarith only [hg₀.htilt_g, c.hε_le_1000]
  obtain ⟨g_loc, v_loc, -, hloc, -⟩ := thin_slab_sheet_regraph_horizontal g₀.mg c.hε_pos.le hball_wap hlam
  set x' : ℂ := spatialGraphProjection 0 1 (Y (g₀.Ψ w_ap) - Y y₀)
  have hx'_close : p - y₀' ∈ ball x' (Real.exp w_ap.re / 10) := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have hwap_mem : w_ap ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N :=
      hball_wap (mem_ball_self zero_lt_one)
    have hwap_re : Real.exp w_ap.re = ‖u_p‖ := by simp [w_ap, Real.exp_log hup_pos]
    have hdiff_T : g₀.T ((Y (g₀.Ψ w_ap) - Y y₀) - ![(p - y₀').re, (p - y₀').im, 0]) =
        (g₀.u w_ap - vp_vec 2) • ![0, 0, 1] := by
      rw [map_sub, g₀.mg.graph w_ap hwap_mem]
      ext j; fin_cases j
      · have h := congrArg Complex.re hexp_wap; simp [logarithmicGraph, vp_vec, u_p] at h ⊢; linarith only [h]
      · have h := congrArg Complex.im hexp_wap; simp [logarithmicGraph, vp_vec, u_p] at h ⊢; linarith only [h]
      · simp [logarithmicGraph, vp_vec]
    have hdiff_vec : (Y (g₀.Ψ w_ap) - Y y₀) - ![(p - y₀').re, (p - y₀').im, 0] =
        (g₀.u w_ap - vp_vec 2) • a_inv := by
      have h := congrArg g₀.T.symm hdiff_T
      simpa only [ContinuousLinearEquiv.symm_apply_apply, map_smul, a_inv] using h
    have hx'_diff : x' - (p - y₀') = ((g₀.u w_ap - vp_vec 2 : ℝ) : ℂ) * ⟨a_inv 0, a_inv 1⟩ := by
      apply Complex.ext
      · have h0 := congrFun hdiff_vec 0
        simpa [x', spatialGraphProjection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h0
      · have h1 := congrFun hdiff_vec 1
        simpa [x', spatialGraphProjection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hu_ap := g₀.height_near_center_bound (R_in := ρ') hs₀ hC₂_pos hscale₀
      c.hε_pos c.hε_le_part3Eps hwap_mem (by linarith only [hρ'_lo_s, hs₀]) (by rw [hwap_re]; exact hup_le)
    have ha_inv_h : ‖(⟨a_inv 0, a_inv 1⟩ : ℂ)‖ ≤ 1 / 1000 := by
      have h1 : ‖(⟨a_inv 0, a_inv 1⟩ : ℂ)‖ ^ 2 = a_inv 0 ^ 2 + a_inv 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      exact le_of_sq_le_sq (by linarith only [h1, hsin_inv]) (by norm_num)
    rw [hx'_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hwap_re]
    have hcoeff : |g₀.u w_ap - vp_vec 2| ≤ (1 / 10) * ρ' := by
      have h1 := abs_sub_le (g₀.u w_ap) 0 (vp_vec 2)
      simp only [sub_zero, zero_sub, abs_neg] at h1
      linarith only [h1, hu_ap, hvp2_le, hρ'_lo_s, hs₀, hρ'_pos]
    have hmul : |g₀.u w_ap - vp_vec 2| * ‖(⟨a_inv 0, a_inv 1⟩ : ℂ)‖ ≤ ((1 / 10) * ρ') * (1 / 1000) :=
      mul_le_mul hcoeff ha_inv_h (norm_nonneg _) (by positivity)
    linarith only [hmul, hup_ge, hρ'_pos]
  obtain ⟨hg_ball, hv_gr, -, -, -⟩ := hloc (p - y₀') hx'_close
  set w_exact : ℂ := logarithmicGraphBranch w_ap (g_loc (p - y₀'))
  have hgw_norm : ‖g_loc (p - y₀') / exp w_ap‖ < 1 / 4 := by
    rw [mem_ball_zero_iff] at hg_ball
    rw [norm_div, Complex.norm_exp]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith only [hg_ball])
  have hwex_close_wap : ‖w_exact - w_ap‖ < 1 := by
    have hsub : w_exact - w_ap = Complex.log (1 + g_loc (p - y₀') / exp w_ap) := by
      dsimp only [w_exact, logarithmicGraphBranch]; ring
    rw [hsub]
    set z1 : ℂ := 1 + g_loc (p - y₀') / exp w_ap
    have hz1_re : 3 / 4 < z1.re := by
      have h1 := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hgw_norm)).1
      dsimp only [z1]; rw [add_re, one_re]; linarith only [h1]
    have hz1_norm_lo : 3 / 4 < ‖z1‖ := lt_of_lt_of_le hz1_re (Complex.re_le_norm _)
    have hz1_norm_hi : ‖z1‖ < 5 / 4 := by
      have h1 := norm_add_le (1 : ℂ) (g_loc (p - y₀') / exp w_ap)
      rw [norm_one] at h1; linarith only [h1, hgw_norm]
    have hlog_re : |(Complex.log z1).re| < 1 / 2 := by
      rw [Complex.log_re, abs_lt]
      have h1 := Real.log_le_sub_one_of_pos (by linarith only [hz1_norm_lo] : 0 < ‖z1‖)
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hz1_norm_lo] : 0 < ‖z1‖))
      rw [Real.log_inv] at h2
      have hinv : ‖z1‖⁻¹ < 4 / 3 := by rw [inv_lt_comm₀ (by linarith only [hz1_norm_lo]) (by norm_num)]; linarith only [hz1_norm_lo]
      constructor <;> linarith only [h1, h2, hz1_norm_hi, hinv]
    have harg_lt : |Complex.arg z1| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hz1_re]))
    have hsin_abs : Real.sin |Complex.arg z1| = |Real.sin (Complex.arg z1)| := by
      rcases le_or_gt 0 (Complex.arg z1) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith only [(abs_lt.mp harg_lt).2, hpi]))]
      · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h
          (by linarith only [(abs_lt.mp harg_lt).1, hpi]))]
    have hsin_bd : Real.sin |Complex.arg z1| < 1 / 3 := by
      rw [hsin_abs, Complex.sin_arg, abs_div, abs_norm]
      have him : |z1.im| < 1 / 4 := by
        have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hgw_norm
        simpa [z1, add_im] using h1
      rw [div_lt_iff₀ (by linarith only [hz1_norm_lo])]; linarith only [him, hz1_norm_lo]
    have hlog_im : |(Complex.log z1).im| < 1 / 2 := by
      rw [Complex.log_im]
      by_contra hnot; push Not at hnot
      have hlb : (1 / 3 : ℝ) < Real.sin (1 / 2) := by
        have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2); linarith only [this]
      have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [hpi], by linarith only [hpi3]⟩
        ⟨by linarith only [abs_nonneg (Complex.arg z1), hpi], harg_lt.le⟩ hnot
      linarith only [hmono, hsin_bd, hlb]
    have hle := Complex.norm_le_abs_re_add_abs_im (Complex.log z1)
    linarith only [hle, hlog_re, hlog_im]
  have hwex_mem : w_exact ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N :=
    hball_wap (by rw [mem_ball, dist_eq_norm]; exact hwex_close_wap)
  have hwex_proj : spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p := by
    have h1 := congrArg (spatialGraphProjection 0 1) hv_gr
    rw [thinSlabHorizProj_euclideanGraph] at h1
    apply Complex.ext
    · have h := congrArg Complex.re h1; simp [spatialGraphProjection, y₀'] at h ⊢; linarith only [h]
    · have h := congrArg Complex.im h1; simp [spatialGraphProjection, y₀'] at h ⊢; linarith only [h]
  have hwex_im_diff : |w_exact.im - θ_p| < 1 := by
    have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm (w_exact - w_ap)) hwex_close_wap
    simpa [w_ap, sub_im] using h1
  have hwex_re_lo : (7 / 10) * ρ' ≤ Real.exp w_exact.re := by
    have hnorm_ge : 3 / 4 ≤ ‖(1 : ℂ) + g_loc (p - y₀') / exp w_ap‖ := by
      have h2 := norm_sub_norm_le (1 : ℂ) (-(g_loc (p - y₀') / exp w_ap))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h2; linarith only [h2, hgw_norm]
    have hexp_eq : exp w_exact = exp w_ap * (1 + g_loc (p - y₀') / exp w_ap) := by
      dsimp only [w_exact, logarithmicGraphBranch]
      have hne : (1 : ℂ) + g_loc (p - y₀') / exp w_ap ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm_ge; norm_num at hnorm_ge
      rw [exp_add, Complex.exp_log hne]
    have hre_eq : Real.exp w_exact.re = ‖u_p‖ * ‖(1 : ℂ) + g_loc (p - y₀') / exp w_ap‖ := by
      rw [← Complex.norm_exp, hexp_eq, norm_mul, hexp_wap]
    rw [hre_eq]; nlinarith only [hup_ge, hnorm_ge, hρ'_pos]
  have hwex_re_hi : Real.exp w_exact.re ≤ (11 / 10) * ρ' := by
    have hdsq1 := g₀.dist_sq_eq hwex_mem
    have hdsq2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (g₀.Ψ w_exact)) (Q := Y y₀)
    rw [hwex_proj] at hdsq2
    have hv := g₀.vertical_coord_dev_le hg₀.htilt_g hwex_mem
    have hu_lin := g₀.height_linear_bound_all (le_trans (by norm_num) hN30) hs₀ hC₂_pos
      hscale₀ c.hε_pos.le (c.hε_height_budget.trans (by norm_num)) w_exact hwex_mem
    have hv_sq : (Y (g₀.Ψ w_exact) 2 - Y y₀ 2) ^ 2 ≤ g₀.u w_exact ^ 2 + (1 / 10) * Real.exp w_exact.re ^ 2 := by
      have h1 : (Y (g₀.Ψ w_exact) 2 - Y y₀ 2) ^ 2 ≤ (|g₀.u w_exact| + (1 / 1000) * Real.exp w_exact.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      have h2 : |g₀.u w_exact| ^ 2 = g₀.u w_exact ^ 2 := sq_abs _
      exact h1.trans (by nlinarith only [h2, hu_lin, Real.exp_pos w_exact.re])
    exact le_of_sq_le_sq (by nlinarith only [hdsq1, hdsq2, hv_sq, Real.exp_pos w_exact.re, hρ'_pos]) (by positivity)
  exact ⟨w_exact, hwex_mem, hwex_proj,
    by linarith only [hθp_lo, (abs_lt.mp hwex_im_diff).1],
    by linarith only [hθp_lt, (abs_lt.mp hwex_im_diff).2],
    hwex_re_lo, hwex_re_hi⟩

/-! ## Step 3: UTS outer-tilt transfer at an arbitrary central sheet `ℓ` -/

private theorem uts_outer_tilt_at_sheet {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y₀ : M} {s₀ R_loc : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hR_lo : r / 16 ≤ R_loc)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    (g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃)
    {ℓ_use : ℤ}
    (hα1 : g₀.α ≤ 2 * Real.pi * (ℓ_use : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1))
    (hα2 : 2 * Real.pi * (ℓ_use : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      g₀.α + 2 * Real.pi * (part3N : ℝ)) :
    ∃ (k : ℕ) (V_sl : ℂ) (σ : ℝ),
      s₀ ≤ (R_loc / 2) / c.Cbar ∧
      (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤ (2 : ℝ) ^ (k + 1) * (part3Muts * s₀) ∧
      (σ = 1 ∨ σ = -1) ∧
      ‖coordinateToEuclidean (σ • g₀.T.symm (utsSlopeUnitNormal V_sl)) -
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ c.δ / 8 ∧
      ∀ w : ℂ, Real.log (part3Muts * s₀) + 1 ≤ w.re →
        w.re ≤ Real.log ((2 : ℝ) ^ (k + 1) * (part3Muts * s₀)) - 1 →
        |w.im - (2 * Real.pi * (ℓ_use : ℝ) + 2 * Real.pi)| ≤ Real.pi →
        ‖utsMgSlope g₀.u w - V_sl‖ + utsMgHess g₀.u w ≤
          utsPairFactor * c.ε *
            (Real.sqrt (Real.exp w.re / ((2 : ℝ) ^ (k + 1) * (part3Muts * s₀))) +
              Real.sqrt ((part3Muts * s₀) / Real.exp w.re)) := by
  have hr : 0 < r := d.r_pos
  have hR_pos : 0 < R_loc := by linarith only [hR_lo, hr]
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₂_pos : 0 < c.C₂ := by linarith only [hC₂]
  have hC₃_pos : 0 < c.C₃ := c.hC₃
  have hβ₀_pos : 0 < c.β₀ := c.hβ₀_pos
  have hCb : 32 ≤ c.C_b := c.hCb
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hN3 : 3 ≤ part3N := le_trans (by norm_num) hN30
  have hNU10 : 10 < utsGrowthSheets := utsGrowthSheets_gt_ten
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hsign := g₀.sep_strict_sign (by omega) hs₀ hC₂_pos hscale₀
  obtain ⟨hw_sep0, hw_sepk, hdrop⟩ := g₀.total_drop_at_inner hN3 hs₀ hC₂_pos hscale₀
  have hslab : ∀ w ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
      |(Y (g₀.Ψ w) - Y y₀) 2 - (-Y y₀ 2)| ≤ c.β₀ * r := by
    intro w hw
    have hmemV : g₀.Ψ w ∈ V := (connectedComponentIn_subset _ _ (g₀.mapsTo_comp w hw)).1
    simpa [Pi.sub_apply, sub_neg_eq_add, sub_add_cancel] using d.slab (g₀.Ψ w) (subset_closure hmemV)
  have hc₃ : |-Y y₀ 2| ≤ c.β₀ * r := by rw [abs_neg]; exact d.slab y₀ (subset_closure pair₀.memV)
  have hslab2 : ∀ w ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
      |(Y (g₀.Ψ w) - Y y₀) 2| ≤ 2 * (c.β₀ * r) := by
    intro w hw; have h1 := hslab w hw; rw [abs_le] at h1 hc₃ ⊢; constructor <;> linarith only [h1.1, h1.2, hc₃.1, hc₃.2]
  have hρ_mid_gt : s₀ / 4 < (R_loc / 2) / (2 * c.C₂) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hscale₀, hC₂_pos, hs₀]
  have hρ_mid_lt : (R_loc / 2) / (2 * c.C₂) < R_loc / (2 * c.C₂) :=
    div_lt_div_of_pos_right (by linarith only [hR_pos]) (by positivity)
  have htilt_21 : 4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) + Real.pi * c.ε / 2 ≤ 21 / 100 := by
    have h1 : 4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) ≤ 4 * c.C₂ * (c.β₀ * r) / (r / 32) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hR_lo])
    have h2 : 4 * c.C₂ * (c.β₀ * r) / (r / 32) = 128 * c.C₂ * c.β₀ := by
      calc 4 * c.C₂ * (c.β₀ * r) / (r / 32) = (128 * c.C₂ * c.β₀) * (r / r) := by ring
        _ = 128 * c.C₂ * c.β₀ := by rw [div_self hr.ne', mul_one]
    linarith only [h1, h2, c.hβ₀_tilt, c.hε_tilt_budget]
  have htilt_raw := thin_slab_multigraph_plane_tilt g₀.mg hN3 (by positivity) c.hε_pos.le
    (by positivity : 0 ≤ 2 * (c.β₀ * r)) hρ_mid_gt hρ_mid_lt hslab2
  have hrew_tilt : 2 * (c.β₀ * r) / ((R_loc / 2) / (2 * c.C₂)) + Real.pi * c.ε / 2 =
      4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) + Real.pi * c.ε / 2 := by
    rw [div_div_eq_mul_div]; ring
  rw [hrew_tilt] at htilt_raw
  have hs_raw := thin_slab_multigraph_scale_bound g₀.mg (by positivity : 0 ≤ 2 * (c.β₀ * r))
    (htilt_raw.trans htilt_21) hw_sep0 hw_sepk hslab2 hdrop
  have hN1_pos : (0 : ℝ) < ((part3N - 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ part3N - 1 := by omega
    have : (1 : ℝ) ≤ ((part3N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hs_le_h : s₀ ≤ 6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hs_raw, c.hC₃, hN1_pos, hs₀]
  have hscale_Cbar : 6 * (c.β₀ * r) * c.Cbar ≤ ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (R_loc / 2) := by
    have h1 := mul_le_mul_of_nonneg_right c.hβ₀_scale_Cbar (by positivity : 0 ≤ r / 32)
    have h2 : ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (r / 32) ≤ ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (R_loc / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR_lo]) (by positivity)
    linarith only [h1, h2]
  have hs_le_R2 : s₀ ≤ (R_loc / 2) / c.Cbar := by
    rw [le_div_iff₀ hCbar_pos]
    have hmul := mul_le_mul_of_nonneg_right hs_le_h hCbar_pos.le
    have hdiv : 6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃) * c.Cbar ≤ R_loc / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hscale_Cbar]
    exact hmul.trans hdiv
  have hMuts_pos : 0 < part3Muts := part3Muts_pos
  set R₀ : ℝ := part3Muts * s₀
  have hR₀_pos : 0 < R₀ := mul_pos hMuts_pos hs₀
  set ρ₂ : ℝ := R_loc / (2 * c.C₂)
  set q : ℝ := ρ₂ / (Real.exp (utsGrowthSheets + 1) * R₀)
  have hq_ge : Real.exp 4 ≤ q := by
    have hq_low : c.Cbar / (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) ≤ q := by
      dsimp only [q, R₀, ρ₂]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : c.Cbar * s₀ ≤ R_loc / 2 := by rwa [le_div_iff₀ hCbar_pos, mul_comm] at hs_le_R2
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp (utsGrowthSheets + 1) * part3Muts)
      have h3 : (R_loc / (2 * c.C₂)) * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
          (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by
        calc (R_loc / (2 * c.C₂)) * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
            (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) * (c.C₂ / c.C₂) := by ring
          _ = (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by rw [div_self hC₂_pos.ne', mul_one]
      have h4 : c.Cbar * (Real.exp (utsGrowthSheets + 1) * (part3Muts * s₀)) =
          c.Cbar * s₀ * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by ring
      linarith only [h2, h3, h4]
    have hcb : Real.exp 4 ≤ c.Cbar / (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) := by
      rw [le_div_iff₀ (by positivity)]
      have hexp : Real.exp 4 * Real.exp (utsGrowthSheets + 1) ≤ Real.exp (2 * utsGrowthSheets + 10) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hNU10])
      have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hC₂_pos.le part3Muts_pos.le)
      have h3 : Real.exp 4 * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
          Real.exp 4 * Real.exp (utsGrowthSheets + 1) * (c.C₂ * part3Muts) := by ring
      have h4 : Real.exp (2 * utsGrowthSheets + 10) * (c.C₂ * part3Muts) ≤
          64 * c.C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts := by
        have hnn : 0 ≤ c.C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts := by positivity
        linarith only [hnn]
      linarith only [c.hCbar_ge_utsDom, h2, h3, h4]
    exact hcb.trans hq_low
  have hq_pos : 0 < q := lt_of_lt_of_le (Real.exp_pos 4) hq_ge
  set k : ℕ := Nat.floor (Real.logb 2 q)
  have h2k_le : (2 : ℝ) ^ k ≤ q := by
    have h1 := Nat.floor_le (Real.logb_nonneg one_lt_two ((Real.one_le_exp (by norm_num)).trans hq_ge))
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rwa [Real.rpow_natCast, Real.rpow_logb zero_lt_two (by norm_num) hq_pos] at h2
  have hq_lt_2k1 : q < (2 : ℝ) ^ (k + 1) := by
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Nat.lt_floor_add_one (Real.logb 2 q))
    rwa [Real.rpow_logb zero_lt_two (by norm_num) hq_pos, ← Nat.cast_add_one, Real.rpow_natCast] at h2
  have hhigh : Real.exp (utsGrowthSheets + 1) * ((2 : ℝ) ^ k * R₀) ≤ ρ₂ := by
    have h1 := mul_le_mul_of_nonneg_right h2k_le (by positivity : 0 ≤ Real.exp (utsGrowthSheets + 1) * R₀)
    have h2 : q * (Real.exp (utsGrowthSheets + 1) * R₀) = ρ₂ := by
      dsimp only [q]; exact div_mul_cancel₀ _ (by positivity)
    linarith only [h1, h2, show Real.exp (utsGrowthSheets + 1) * ((2 : ℝ) ^ k * R₀) =
      (2 : ℝ) ^ k * (Real.exp (utsGrowthSheets + 1) * R₀) by ring]
  have hRout_ge : (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
    have h1 := mul_le_mul_of_nonneg_right hq_lt_2k1.le hR₀_pos.le
    have h2 : q * R₀ = (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) := by
      dsimp only [q, ρ₂]; rw [div_mul_eq_div_div, div_mul_cancel₀ _ hR₀_pos.ne']
    linarith only [h1, h2]
  have hlong : Real.log R₀ + 4 ≤ Real.log ((2 : ℝ) ^ (k + 1) * R₀) := by
    rw [Real.log_mul (by positivity) hR₀_pos.ne', add_comm]
    have h1 : (4 : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (hq_ge.trans hq_lt_2k1.le)
    linarith only [h1]
  have hlow : s₀ / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ := by
    dsimp only [R₀, part3Muts]
    rw [Real.exp_neg, show (Real.exp (utsGrowthSheets + 1))⁻¹ * (Real.exp (utsGrowthSheets + 1) / 2 * s₀) =
      (s₀ / 2) * (Real.exp (utsGrowthSheets + 1) / Real.exp (utsGrowthSheets + 1)) by ring,
      div_self (Real.exp_pos _).ne', mul_one]
    linarith only [hs₀]
  have hanchor_low : Real.log R₀ + 1 ≤ Real.log (c.K_δ * (c.β₀ * r)) := by
    have heR₀ : Real.exp 1 * R₀ ≤ c.K_δ * (c.β₀ * r) := by
      calc Real.exp 1 * R₀ = Real.exp 1 * part3Muts * s₀ := by dsimp only [R₀]; ring
        _ ≤ Real.exp 1 * part3Muts * (6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃)) :=
            mul_le_mul_of_nonneg_left hs_le_h (by positivity)
        _ = (6 * Real.exp 1 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * c.C₃)) * (c.β₀ * r) := by ring
        _ ≤ c.K_δ * (c.β₀ * r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith only [c.hKδ_anchor_low]
    have h1 := Real.log_le_log (by positivity) heR₀
    rwa [Real.log_mul (Real.exp_pos 1).ne' hR₀_pos.ne', Real.log_exp, add_comm] at h1
  have hanchor_high : Real.log (c.K_δ * (c.β₀ * r)) ≤ Real.log ((2 : ℝ) ^ (k + 1) * R₀) - 1 := by
    have hK_pos : 0 < c.K_δ := by linarith only [c.hKδ_ge_5]
    have heKh : Real.exp 1 * (c.K_δ * (c.β₀ * r)) ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
      refine le_trans ?_ hRout_ge
      rw [le_div_iff₀ (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right c.hβ₀_anchor_high (by positivity : 0 ≤ r / (32 * c.C₂))
      have h2 : 64 * Real.exp 1 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) * (r / (32 * c.C₂)) =
          2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) := by
        calc 64 * Real.exp 1 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) * (r / (32 * c.C₂)) =
            2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) * (c.C₂ / c.C₂) := by ring
          _ = 2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) := by
              rw [div_self hC₂_pos.ne', mul_one]
      have hR_le : r / (32 * c.C₂) ≤ R_loc / (2 * c.C₂) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hR_lo, hC₂_pos]
      have hnn : 0 ≤ Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1) := by positivity
      linarith only [h1, h2, hR_le, hnn]
    have h1 := Real.log_le_log (by positivity) heKh
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1; linarith only [h1]
  have hanchor_uts_outer : utsPairFactor * c.ε *
      Real.sqrt (c.K_δ * (c.β₀ * r) / ((2 : ℝ) ^ (k + 1) * R₀)) ≤ c.δ / 32 := by
    have hK_pos : 0 < c.K_δ := by linarith only [c.hKδ_ge_5]
    have hratio : c.K_δ * (c.β₀ * r) / ((2 : ℝ) ^ (k + 1) * R₀) ≤
        64 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ c.K_δ * (c.β₀ * r)) (by positivity) hRout_ge
      have hR_le : (r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤
          (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) := by
        refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hR_lo, hC₂_pos]
      have h1' := h1.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ c.K_δ * (c.β₀ * r)) (by positivity) hR_le)
      have h2 : c.K_δ * (c.β₀ * r) / ((r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
          32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by
        calc c.K_δ * (c.β₀ * r) / ((r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
            (32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1)) * (r / r) := by
              rw [div_div_eq_mul_div, div_div_eq_mul_div]; ring
          _ = 32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by rw [div_self hr.ne', mul_one]
      have hnn : 0 ≤ c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by positivity
      linarith only [h1', h2, hnn]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio)
      (by have := utsPairFactor_pos; have := c.hε_pos; positivity)).trans c.hβ₀_anchor_uts
  obtain ⟨-, -, V_sl, -, σ, hσ, hV_tilt, hV_uts⟩ :=
    thin_slab_uts_outer_tilt_transfer g₀.mg (by positivity) hs₀ (by positivity : 0 < R_loc / 2) hC₂_pos
      hC₃_pos hCbar_pos c.hδ_pos c.hKδ_ge_5 (by positivity) hR₀_pos part3Muts_pos hN3 c.hε_pos
      (c.hε_le_1000.trans (by norm_num)) c.hε_tiny le_rfl hlong hlow hhigh hα1 hα2 hsign
      hρ_mid_gt hρ_mid_lt htilt_21 hc₃ hslab hw_sep0 hw_sepk hdrop hscale_Cbar hanchor_low
      hanchor_high c.hKδ_outer c.hKδ_inner hanchor_uts_outer
  exact ⟨k, V_sl, σ, hs_le_R2, hRout_ge, hσ, hV_tilt, hV_uts⟩

/-! ## Step 4: radial integration and UTS height decay at `p` -/

/-- **UTS exact-sheet height decay at `p`**: produces a central `w_exact ∈ Ω₀` with
`Π(Y (g₀.Ψ w_exact)) = p` satisfying the Node C2 UTS height decay bound. -/
theorem thin_slab_uts_height_at_point {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y₀ : M} {s₀ R_loc R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hR_lo : r / 16 ≤ R_loc)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc)
    (g₀ : ThinSlabPairGraph d y₀ s₀ R_loc part3N c.ε c.C₂ c.C₃)
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    (hRmin_lo : c.C * s₀ < R_min) (hRmin_hi : R_min ≤ c.C_b * s₀ / 2)
    {p : ℂ}
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min) :
    ∃ w_exact ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N,
      spatialGraphProjection 0 1 (Y (g₀.Ψ w_exact)) = p ∧
      g₀.α + 14 * Real.pi ≤ w_exact.im ∧
      w_exact.im ≤ g₀.α + 2 * Real.pi * (part3N : ℝ) - 14 * Real.pi ∧
      |Y (g₀.Ψ w_exact) 2 - Y y₀ 2| ≤
        (c.C₆ / 4) * (s₀ / ‖p - spatialGraphProjection 0 1 (Y y₀)‖) ^ part3SepExp *
          ‖p - spatialGraphProjection 0 1 (Y y₀)‖ +
        (4 / 5) * c.δ * ‖p - spatialGraphProjection 0 1 (Y y₀)‖ := by
  have hr : 0 < r := d.r_pos
  have hR_pos : 0 < R_loc := by linarith only [hR_lo, hr]
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₂_pos : 0 < c.C₂ := by linarith only [hC₂]
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hNuts : 2 * utsGrowthSheets + 24 ≤ (part3N : ℝ) := part3N_ge_uts
  have hNU10 : 10 < utsGrowthSheets := utsGrowthSheets_gt_ten
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set ρ' : ℝ := ‖p - y₀'‖
  have hρ'_lo_s : 28 * s₀ < ρ' := by
    have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
    linarith only [hp_low, h1]
  have hρ'_pos : 0 < ρ' := by linarith only [hρ'_lo_s, hs₀]
  have hs₀_Cbar_mul : s₀ * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hg₀.hs_Cbar
  obtain ⟨w_exact, hwex_mem, hwex_proj, hwex_im_lo, hwex_im_hi, hwex_re_lo, hwex_re_hi⟩ :=
    uts_exists_exact_point c d pair₀ hscale₀ g₀ hg₀ hRmin_lo hRmin_hi hp_low hp_high
  have hwex_lo : g₀.α + 14 * Real.pi ≤ w_exact.im := by nlinarith only [hwex_im_lo, hNuts, hNU10, hpi3]
  have hwex_hi : w_exact.im ≤ g₀.α + 2 * Real.pi * (part3N : ℝ) - 14 * Real.pi := by
    nlinarith only [hwex_im_hi, hNuts, hNU10, hpi3]
  set ℓ_use : ℤ := Int.floor ((w_exact.im - Real.pi) / (2 * Real.pi))
  have hℓ_lo : 2 * Real.pi * (ℓ_use : ℝ) + Real.pi ≤ w_exact.im := by
    have h1 := Int.floor_le ((w_exact.im - Real.pi) / (2 * Real.pi))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)
    have heq : 2 * Real.pi * ((w_exact.im - Real.pi) / (2 * Real.pi)) = w_exact.im - Real.pi :=
      mul_div_cancel₀ _ (by positivity)
    linarith only [h2, heq]
  have hℓ_hi : w_exact.im < 2 * Real.pi * (ℓ_use : ℝ) + 3 * Real.pi := by
    have h1 := Int.lt_floor_add_one ((w_exact.im - Real.pi) / (2 * Real.pi))
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * Real.pi)
    have heq : 2 * Real.pi * ((w_exact.im - Real.pi) / (2 * Real.pi)) = w_exact.im - Real.pi :=
      mul_div_cancel₀ _ (by positivity)
    linarith only [h2, heq]
  have hℓ_im_abs : |w_exact.im - (2 * Real.pi * (ℓ_use : ℝ) + 2 * Real.pi)| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith only [hℓ_lo, hℓ_hi]
  have hα1 : g₀.α ≤ 2 * Real.pi * (ℓ_use : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) := by
    nlinarith only [hwex_im_lo, hℓ_hi, hNuts, hNU10, hpi3]
  have hα2 : 2 * Real.pi * (ℓ_use : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      g₀.α + 2 * Real.pi * (part3N : ℝ) := by
    nlinarith only [hwex_im_hi, hℓ_lo, hNuts, hNU10, hpi3]
  obtain ⟨k, V_sl, σ, hs_le_R2, hRout_ge, hσ, hV_tilt, hV_uts⟩ :=
    uts_outer_tilt_at_sheet c d pair₀ hR_lo hscale₀ g₀ hα1 hα2
  have hMuts_pos : 0 < part3Muts := part3Muts_pos
  set R₀ : ℝ := part3Muts * s₀
  have hR₀_pos : 0 < R₀ := mul_pos hMuts_pos hs₀
  set s_in : ℝ := Real.exp 1 * R₀
  have hs_in_pos : 0 < s_in := by positivity
  set ρ_w : ℝ := Real.exp w_exact.re
  change (7 / 10) * ρ' ≤ ρ_w at hwex_re_lo
  change ρ_w ≤ (11 / 10) * ρ' at hwex_re_hi
  have hρw_pos : 0 < ρ_w := Real.exp_pos _
  have hs_in_le_ρw : s_in ≤ ρ_w := by
    have h1 : 16 * s_in ≤ c.C * s₀ := by
      have hm := mul_le_mul_of_nonneg_right c.hC_ge_utsStart hs₀.le
      dsimp only [s_in, R₀]; linarith only [hm]
    have h2 : 16 * s_in < R_min := lt_of_le_of_lt h1 hRmin_lo
    linarith only [h2, hp_low, hwex_re_lo, hs_in_pos]
  have hρw_le_Cb : ρ_w ≤ c.C_b * s₀ := by
    have h1 : ρ' ≤ (3 / 4) * c.C_b * s₀ := by linarith only [hp_high, hRmin_hi]
    have hnn : 0 ≤ c.C_b * s₀ := by nlinarith only [hCb, hs₀]
    linarith only [hwex_re_hi, h1, hnn]
  have hρw_le_outer : Real.exp 1 * ρ_w ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
    refine le_trans ?_ hRout_ge
    rw [le_div_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp 1 * ρ_w * Real.exp (utsGrowthSheets + 1) =
        ρ_w * Real.exp (utsGrowthSheets + 2) := by
      rw [mul_comm (Real.exp 1) ρ_w, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1]
    have h2 : ρ_w * Real.exp (utsGrowthSheets + 2) ≤ (c.C_b * s₀) * Real.exp (utsGrowthSheets + 2) :=
      mul_le_mul_of_nonneg_right hρw_le_Cb (Real.exp_pos _).le
    have h3 : (c.C_b * s₀) * Real.exp (utsGrowthSheets + 2) * (2 * c.C₂) ≤ s₀ * c.Cbar := by
      have hm := mul_le_mul_of_nonneg_left c.hCbar_ge_utsCb hs₀.le
      have hpos : 0 ≤ s₀ * c.C₂ * Real.exp (utsGrowthSheets + 2) * c.C_b := by positivity
      linarith only [hm, hpos,
        show (c.C_b * s₀) * Real.exp (utsGrowthSheets + 2) * (2 * c.C₂) =
          2 * (s₀ * c.C₂ * Real.exp (utsGrowthSheets + 2) * c.C_b) by ring,
        show s₀ * (256 * c.C₂ * Real.exp (utsGrowthSheets + 2) * c.C_b) =
          256 * (s₀ * c.C₂ * Real.exp (utsGrowthSheets + 2) * c.C_b) by ring]
    have h4 : (c.C_b * s₀) * Real.exp (utsGrowthSheets + 2) ≤ R_loc / (2 * c.C₂) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h3, hs₀_Cbar_mul, hR_pos]
    exact h2.trans h4
  have hlog_sin : Real.log s_in = Real.log R₀ + 1 := by
    dsimp only [s_in]; rw [Real.log_mul (Real.exp_pos 1).ne' hR₀_pos.ne', Real.log_exp, add_comm]
  have hlog_ρw_hi : Real.log ρ_w ≤ Real.log ((2 : ℝ) ^ (k + 1) * R₀) - 1 := by
    have h1 := Real.log_le_log (by positivity) hρw_le_outer
    rw [Real.log_mul (Real.exp_pos 1).ne' hρw_pos.ne', Real.log_exp] at h1; linarith only [h1]
  have hray : ∀ t ∈ Icc (Real.log s_in) (Real.log ρ_w),
      (t : ℂ) + (w_exact.im : ℂ) * I ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N ∧
      ‖utsMgSlope g₀.u ((t : ℂ) + (w_exact.im : ℂ) * I) - V_sl‖ ≤
        (utsPairFactor * c.ε) *
          (Real.sqrt (Real.exp t / ((2 : ℝ) ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp t)) := by
    intro t ht
    have hlo_t : Real.log (s₀ / 4) < t := by
      have h1 : s₀ / 4 < s_in := by
        dsimp only [s_in, R₀]; have hM := part3Muts_gt_one
        have he1 : (1 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hMs : s₀ < part3Muts * s₀ := by nlinarith only [hM, hs₀]
        nlinarith only [hMs, he1, hs₀]
      exact lt_of_lt_of_le (Real.log_lt_log (by positivity) h1) ht.1
    have hhi_t : t < Real.log (R_loc / (2 * c.C₂)) := by
      have h1 : Real.log ρ_w = w_exact.re := Real.log_exp _
      exact lt_of_le_of_lt (ht.2.trans_eq h1) hwex_mem.2.1
    have hmem : (t : ℂ) + (w_exact.im : ℂ) * I ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N :=
      ⟨by simpa using hlo_t, by simpa using hhi_t, by simpa using hwex_mem.2.2.1, by simpa using hwex_mem.2.2.2⟩
    have huts := hV_uts ((t : ℂ) + (w_exact.im : ℂ) * I)
      (by simp; linarith only [ht.1, hlog_sin])
      (by simp; linarith only [ht.2, hlog_ρw_hi])
      (by simpa using hℓ_im_abs)
    have hhess_nn : 0 ≤ utsMgHess g₀.u ((t : ℂ) + (w_exact.im : ℂ) * I) := norm_nonneg _
    have hre_t : ((t : ℂ) + (w_exact.im : ℂ) * I).re = t := by simp
    rw [hre_t] at huts
    exact ⟨hmem, by linarith only [huts, hhess_nn]⟩
  have hdecay := almostFlatMultigraph_uts_horizontal_height_decay g₀.mg
    (mul_nonneg utsPairFactor_pos.le c.hε_pos.le) hR₀_pos (by positivity) hs_in_pos hs_in_le_ρw
    hray hσ hV_tilt
  set w_in : ℂ := (Real.log s_in : ℂ) + (w_exact.im : ℂ) * I
  have hw_ex_eq : (Real.log ρ_w : ℂ) + (w_exact.im : ℂ) * I = w_exact := by
    dsimp only [ρ_w]; rw [Real.log_exp]; exact Complex.re_add_im w_exact
  rw [hw_ex_eq] at hdecay
  have hdecay_y : |Y (g₀.Ψ w_exact) 2 - Y (g₀.Ψ w_in) 2| ≤
      2 * (utsPairFactor * c.ε) * (Real.sqrt (ρ_w / ((2 : ℝ) ^ (k + 1) * R₀)) + Real.sqrt (R₀ / ρ_w)) * ρ_w +
      (c.δ / 8) * dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y (g₀.Ψ w_in))) := by
    have h1 : (Y (g₀.Ψ w_exact) - Y y₀) 2 - (Y (g₀.Ψ w_in) - Y y₀) 2 = Y (g₀.Ψ w_exact) 2 - Y (g₀.Ψ w_in) 2 := by
      simp [Pi.sub_apply]
    have h2 : dist (coordinateToEuclidean (Y (g₀.Ψ w_exact) - Y y₀)) (coordinateToEuclidean (Y (g₀.Ψ w_in) - Y y₀)) =
        dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y (g₀.Ψ w_in))) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]; congr 2; ext j; simp
    simpa only [h1, h2] using hdecay
  have hwin_mem : w_in ∈ almostFlatLogRegion (s₀ / 4) (R_loc / (2 * c.C₂)) g₀.α part3N :=
    (hray (Real.log s_in) ⟨le_rfl, Real.log_le_log hs_in_pos hs_in_le_ρw⟩).1
  have hs₀_le_sin : s₀ ≤ s_in := by
    dsimp only [s_in, R₀]; have hM := part3Muts_gt_one
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hMs : s₀ < part3Muts * s₀ := by nlinarith only [hM, hs₀]
    nlinarith only [hMs, he1, hs₀]
  have hwin_re : Real.exp w_in.re = s_in := by simp [w_in, Real.exp_log hs_in_pos]
  have hu_in := g₀.height_near_center_bound (R_in := s_in) hs₀ hC₂_pos hscale₀
    c.hε_pos c.hε_le_part3Eps hwin_mem hs₀_le_sin hwin_re.le
  have hv_in := g₀.vertical_coord_dev_le hg₀.htilt_g hwin_mem
  rw [hwin_re] at hv_in
  have hbase_bd : |Y (g₀.Ψ w_in) 2 - Y y₀ 2| ≤ 2 * s_in := by linarith only [hv_in, hu_in, hs₀_le_sin, hs_in_pos]
  have hinner_tot : |Y (g₀.Ψ w_in) 2 - Y y₀ 2| +
      2 * (utsPairFactor * c.ε) * Real.sqrt (R₀ / ρ_w) * ρ_w ≤
      (c.C₆ / 4) * (s₀ / ρ') ^ part3SepExp * ρ' := by
    have hsρ_pos : 0 < s₀ / ρ' := div_pos hs₀ hρ'_pos
    have hsρ_le1 : s₀ / ρ' ≤ 1 := by rw [div_le_one hρ'_pos]; linarith only [hρ'_lo_s, hs₀]
    have hsρ_le_sqrt : s₀ / ρ' ≤ Real.sqrt (s₀ / ρ') := by
      have h1 : (s₀ / ρ') ^ 2 ≤ s₀ / ρ' := by nlinarith only [hsρ_pos, hsρ_le1]
      exact (Real.sqrt_sq hsρ_pos.le).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hpiece1 : 2 * s_in ≤ (10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2) * Real.sqrt (s₀ / ρ') * ρ' := by
      have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
      have heM_pos : 0 < Real.exp 1 * part3Muts := mul_pos (Real.exp_pos 1) part3Muts_pos
      have hc1 : 2 * Real.exp 1 * part3Muts ≤ 10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2 := by
        nlinarith only [hN30', heM_pos]
      have h2 : 2 * s_in = (2 * Real.exp 1 * part3Muts) * (s₀ / ρ') * ρ' := by
        dsimp only [s_in, R₀]; rw [mul_assoc, div_mul_cancel₀ _ hρ'_pos.ne']; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 hsρ_le_sqrt hsρ_pos.le (by positivity)) hρ'_pos.le
    have hpiece2 : 2 * (utsPairFactor * c.ε) * Real.sqrt (R₀ / ρ_w) * ρ_w ≤
        (2 * utsPairFactor * c.ε * Real.sqrt (2 * part3Muts)) * Real.sqrt (s₀ / ρ') * ρ' := by
      have hrt : Real.sqrt (R₀ / ρ_w) * ρ_w ≤ Real.sqrt (2 * part3Muts) * Real.sqrt (s₀ / ρ') * ρ' := by
        have hl : Real.sqrt (R₀ / ρ_w) * ρ_w = Real.sqrt (R₀ * ρ_w) := by
          rw [Real.sqrt_div hR₀_pos.le, div_mul_eq_mul_div,
            show Real.sqrt R₀ * ρ_w / Real.sqrt ρ_w = Real.sqrt R₀ * (ρ_w / Real.sqrt ρ_w) by ring,
            Real.div_sqrt, ← Real.sqrt_mul hR₀_pos.le]
        have hr_eq : Real.sqrt (2 * part3Muts) * Real.sqrt (s₀ / ρ') * ρ' =
            Real.sqrt (2 * part3Muts * s₀ * ρ') := by
          calc Real.sqrt (2 * part3Muts) * Real.sqrt (s₀ / ρ') * ρ'
              = Real.sqrt (2 * part3Muts * (s₀ / ρ')) * Real.sqrt (ρ' ^ 2) := by
                rw [← Real.sqrt_mul (by positivity), Real.sqrt_sq hρ'_pos.le]
            _ = Real.sqrt (2 * part3Muts * (s₀ / ρ') * ρ' ^ 2) := by rw [← Real.sqrt_mul (by positivity)]
            _ = Real.sqrt (2 * part3Muts * s₀ * ρ') := by
                congr 1
                calc 2 * part3Muts * (s₀ / ρ') * ρ' ^ 2
                    = 2 * part3Muts * s₀ * ρ' * (ρ' / ρ') := by ring
                  _ = 2 * part3Muts * s₀ * ρ' := by rw [div_self hρ'_pos.ne', mul_one]
        rw [hl, hr_eq]
        apply Real.sqrt_le_sqrt
        dsimp only [R₀]
        have hps_pos : 0 < part3Muts * s₀ := mul_pos hMuts_pos hs₀
        nlinarith only [hwex_re_hi, hps_pos, hρ'_pos]
      have hpre_nn : 0 ≤ 2 * (utsPairFactor * c.ε) := by have := utsPairFactor_pos; have := c.hε_pos; positivity
      have hmul := mul_le_mul_of_nonneg_left hrt hpre_nn
      linarith only [hmul,
        show 2 * (utsPairFactor * c.ε) * (Real.sqrt (R₀ / ρ_w) * ρ_w) =
          2 * (utsPairFactor * c.ε) * Real.sqrt (R₀ / ρ_w) * ρ_w by ring,
        show 2 * (utsPairFactor * c.ε) * (Real.sqrt (2 * part3Muts) * Real.sqrt (s₀ / ρ') * ρ') =
          (2 * utsPairFactor * c.ε * Real.sqrt (2 * part3Muts)) * Real.sqrt (s₀ / ρ') * ρ' by ring]
    have hsplit_sqrt : Real.sqrt (s₀ / ρ') = (s₀ / ρ') ^ ((7 : ℝ) / 16) * (s₀ / ρ') ^ part3SepExp := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hsρ_pos]; congr 1; norm_num [part3SepExp]
    have hpow716 : (s₀ / ρ') ^ ((7 : ℝ) / 16) ≤ 2 * (2 / c.C) ^ ((7 : ℝ) / 16) := by
      have hC_pos : 0 < c.C := by linarith only [hC64]
      have hbase : s₀ / ρ' ≤ 2 * (2 / c.C) := by
        rw [div_le_iff₀ hρ'_pos]
        have h1 : c.C * s₀ < (16 / 7) * ρ' := by linarith only [hRmin_lo, hp_low]
        have h2 : s₀ * c.C < 4 * ρ' := by linarith only [h1, hρ'_pos]
        have h3 : 2 * (2 / c.C) * ρ' = 4 * ρ' / c.C := by ring
        rw [h3, le_div_iff₀ hC_pos]; linarith only [h2]
      have h1 := Real.rpow_le_rpow hsρ_pos.le hbase (by norm_num : (0 : ℝ) ≤ 7 / 16)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h2le : (2 : ℝ) ^ ((7 : ℝ) / 16) ≤ 2 := by
        calc (2 : ℝ) ^ ((7 : ℝ) / 16) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by positivity) _))
    set A_in : ℝ := 10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2 +
      2 * utsPairFactor * c.ε * Real.sqrt (2 * part3Muts)
    have hAin_nn : 0 ≤ A_in := by have := utsPairFactor_pos; have := c.hε_pos; have := part3Muts_pos; positivity
    have hsum1 : |Y (g₀.Ψ w_in) 2 - Y y₀ 2| +
        2 * (utsPairFactor * c.ε) * Real.sqrt (R₀ / ρ_w) * ρ_w ≤ A_in * Real.sqrt (s₀ / ρ') * ρ' := by
      have := add_le_add (hbase_bd.trans hpiece1) hpiece2
      linarith only [this, show (10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2) * Real.sqrt (s₀ / ρ') * ρ' +
        (2 * utsPairFactor * c.ε * Real.sqrt (2 * part3Muts)) * Real.sqrt (s₀ / ρ') * ρ' =
        A_in * Real.sqrt (s₀ / ρ') * ρ' by dsimp only [A_in]; ring]
    have hsum2 : A_in * Real.sqrt (s₀ / ρ') * ρ' ≤ (c.C₆ / 4) * (s₀ / ρ') ^ part3SepExp * ρ' := by
      rw [hsplit_sqrt]
      have h1 : A_in * (s₀ / ρ') ^ ((7 : ℝ) / 16) ≤ c.C₆ / 4 := by
        have h2 := mul_le_mul_of_nonneg_left hpow716 hAin_nn
        have h3 := c.hC_uts_inner
        linarith only [h2, h3, show A_in * (2 * (2 / c.C) ^ ((7 : ℝ) / 16)) = 2 * (A_in * (2 / c.C) ^ ((7 : ℝ) / 16)) by ring]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hsρ_pos.le part3SepExp)) hρ'_pos.le
      linarith only [hmul,
        show A_in * ((s₀ / ρ') ^ ((7 : ℝ) / 16) * (s₀ / ρ') ^ part3SepExp) * ρ' =
          (A_in * (s₀ / ρ') ^ ((7 : ℝ) / 16)) * (s₀ / ρ') ^ part3SepExp * ρ' by ring]
    exact hsum1.trans hsum2
  have houter_bd : 2 * (utsPairFactor * c.ε) * Real.sqrt (ρ_w / ((2 : ℝ) ^ (k + 1) * R₀)) * ρ_w ≤
      (11 / 20) * c.δ * ρ' := by
    have hratio : ρ_w / ((2 : ℝ) ^ (k + 1) * R₀) ≤ 6 * c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar := by
      have h1 : ρ_w / ((2 : ℝ) ^ (k + 1) * R₀) ≤ (c.C_b * ((R_loc / 2) / c.Cbar)) /
          ((R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) :=
        div_le_div₀ (by positivity) (hρw_le_Cb.trans (mul_le_mul_of_nonneg_left hs_le_R2 (by linarith only [hCb])))
          (by positivity) hRout_ge
      have h2 : (c.C_b * ((R_loc / 2) / c.Cbar)) / ((R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
          c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar := by
        calc (c.C_b * ((R_loc / 2) / c.Cbar)) / ((R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
            (c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar) * (R_loc / R_loc) := by
              rw [div_div_eq_mul_div, div_div_eq_mul_div]; ring
          _ = c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar := by rw [div_self hR_pos.ne', mul_one]
      have hnn : 0 ≤ c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar := by positivity
      rw [h2] at h1
      linarith only [h1, hnn, show 6 * c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar =
        6 * (c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar) by ring]
    have hpre_le : 2 * (utsPairFactor * c.ε) * Real.sqrt (ρ_w / ((2 : ℝ) ^ (k + 1) * R₀)) ≤ c.δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio)
        (by have := utsPairFactor_pos; have := c.hε_pos; positivity : 0 ≤ 2 * (utsPairFactor * c.ε))
      have h2 := c.hCbar_uts_outer
      linarith only [h1, h2, show 2 * (utsPairFactor * c.ε) * Real.sqrt (6 * c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar) =
        2 * utsPairFactor * c.ε * Real.sqrt (6 * c.C_b * c.C₂ * Real.exp (utsGrowthSheets + 1) / c.Cbar) by ring]
    have hmul := mul_le_mul hpre_le hwex_re_hi hρw_pos.le (by linarith only [c.hδ_pos])
    linarith only [hmul]
  have htilt_bd : (c.δ / 8) * dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y (g₀.Ψ w_in))) ≤
      (1 / 4) * c.δ * ρ' := by
    have htri := dist_triangle (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y y₀))
      (coordinateToEuclidean (Y (g₀.Ψ w_in)))
    rw [dist_comm (coordinateToEuclidean (Y y₀)) (coordinateToEuclidean (Y (g₀.Ψ w_in)))] at htri
    have hd_ex : dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y y₀)) ≤ (6 / 5) * ρ' := by
      have hu_ex := g₀.height_near_center_bound (R_in := (11 / 10) * ρ') hs₀ hC₂_pos hscale₀
        c.hε_pos c.hε_le_part3Eps hwex_mem (by linarith only [hρ'_lo_s, hs₀]) hwex_re_hi
      have hdsq := g₀.dist_sq_eq hwex_mem
      have hle : dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y y₀)) ≤
          ρ_w + |g₀.u w_exact| := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [hdsq, ← sq_abs (g₀.u w_exact)]; nlinarith only [hρw_pos, abs_nonneg (g₀.u w_exact)]
      linarith only [hle, hwex_re_hi, hu_ex, hρ'_lo_s, hs₀, hρ'_pos]
    have hd_in : dist (coordinateToEuclidean (Y (g₀.Ψ w_in))) (coordinateToEuclidean (Y y₀)) ≤ (4 / 5) * ρ' := by
      have hdsq := g₀.dist_sq_eq hwin_mem; rw [hwin_re] at hdsq
      have hle : dist (coordinateToEuclidean (Y (g₀.Ψ w_in))) (coordinateToEuclidean (Y y₀)) ≤
          s_in + |g₀.u w_in| := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [hdsq, ← sq_abs (g₀.u w_in)]; nlinarith only [hs_in_pos, abs_nonneg (g₀.u w_in)]
      have h1 : 16 * s_in ≤ c.C * s₀ := by
        have hm := mul_le_mul_of_nonneg_right c.hC_ge_utsStart hs₀.le
        dsimp only [s_in, R₀]; linarith only [hm]
      have h2 : 16 * s_in < R_min := lt_of_le_of_lt h1 hRmin_lo
      linarith only [hle, hu_in, hs₀_le_sin, h2, hp_low, hs_in_pos]
    have hdist_le : dist (coordinateToEuclidean (Y (g₀.Ψ w_exact))) (coordinateToEuclidean (Y (g₀.Ψ w_in))) ≤ 2 * ρ' := by
      linarith only [htri, hd_ex, hd_in]
    have hmul := mul_le_mul_of_nonneg_left hdist_le (by linarith only [c.hδ_pos] : 0 ≤ c.δ / 8)
    linarith only [hmul]
  refine ⟨w_exact, hwex_mem, hwex_proj, hwex_lo, hwex_hi, ?_⟩
  have htri_y := abs_sub_le (Y (g₀.Ψ w_exact) 2) (Y (g₀.Ψ w_in) 2) (Y y₀ 2)
  have hsplit_d : 2 * (utsPairFactor * c.ε) * (Real.sqrt (ρ_w / ((2 : ℝ) ^ (k + 1) * R₀)) + Real.sqrt (R₀ / ρ_w)) * ρ_w =
      2 * (utsPairFactor * c.ε) * Real.sqrt (ρ_w / ((2 : ℝ) ^ (k + 1) * R₀)) * ρ_w +
      2 * (utsPairFactor * c.ε) * Real.sqrt (R₀ / ρ_w) * ρ_w := by ring
  linarith only [htri_y, hdecay_y, hsplit_d, hinner_tot, houter_bd, htilt_bd]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_uts_height_at_point
