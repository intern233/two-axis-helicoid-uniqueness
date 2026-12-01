import TwoAxisHelicoid.ThinSlabPropII13DiskSplit

/-!
# Thin-slab CM IV Prop II.1.3 ambient `below_graph` bound

Proves `thinSlab_below_graph_ambient` on
`almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 1. Polar shift & MVT helpers for ambient `below_graph` -/

private theorem thinSlab_exp_shift_approx {w z_q : ℂ}
    (hclose : ‖z_q - Complex.exp w‖ ≤ (1 / 10 : ℝ) * ‖Complex.exp w‖) :
    ∃ w' : ℂ, Complex.exp w' = z_q ∧ |w'.im - w.im| < Real.pi / 6 ∧
      ‖w' - w‖ ≤ 5 * (‖z_q - Complex.exp w‖ / ‖Complex.exp w‖) := by
  set z_w : ℂ := Complex.exp w
  have hzw_ne : z_w ≠ 0 := Complex.exp_ne_zero w
  have hzw_pos : 0 < ‖z_w‖ := norm_pos_iff.mpr hzw_ne
  set ζ : ℂ := z_q / z_w
  have hζ_sub : ‖ζ - 1‖ = ‖z_q - z_w‖ / ‖z_w‖ := by
    have h : ζ - 1 = (z_q - z_w) / z_w := by dsimp [ζ]; field_simp [hzw_ne]
    rw [h, norm_div]
  have hζ_le : ‖ζ - 1‖ ≤ 1 / 10 := by rw [hζ_sub, div_le_iff₀ hzw_pos]; exact hclose
  have hζ_norm_lo : 9 / 10 ≤ ‖ζ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at htri; linarith only [htri, hζ_le]
  have hζ_norm_hi : ‖ζ‖ ≤ 11 / 10 := by
    have htri := norm_sub_norm_le ζ (1 : ℂ)
    rw [norm_one] at htri; linarith only [htri, hζ_le]
  have hζ_pos : 0 < ‖ζ‖ := by linarith only [hζ_norm_lo]
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hre_ge : 9 / 10 ≤ ζ.re := by
    have h1 : |(ζ - 1).re| ≤ ‖ζ - 1‖ := Complex.abs_re_le_norm (ζ - 1)
    simp only [sub_re, one_re] at h1
    linarith only [(abs_le.mp h1).1, hζ_le]
  have him_le : |ζ.im| ≤ ‖ζ - 1‖ := by
    have h1 : |(ζ - 1).im| ≤ ‖ζ - 1‖ := Complex.abs_im_le_norm (ζ - 1)
    simpa only [sub_im, one_im, sub_zero] using h1
  set r : ℝ := ‖ζ‖
  set φ : ℝ := Complex.arg ζ
  have hlog_le : |Real.log r| ≤ 2 * ‖ζ - 1‖ := by
    have hr_sub : |r - 1| ≤ ‖ζ - 1‖ := by
      have h1 := abs_norm_sub_norm_le ζ (1 : ℂ); simpa [r] using h1
    have hup : Real.log r ≤ 2 * ‖ζ - 1‖ := by
      have h1 := Real.log_le_sub_one_of_pos hζ_pos
      linarith only [h1, (abs_le.mp hr_sub).2, norm_nonneg (ζ - 1)]
    have hlo : -Real.log r ≤ 2 * ‖ζ - 1‖ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hζ_pos)
      rw [Real.log_inv] at h1
      have h2 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hζ_pos.ne']
      rw [h2] at h1
      have h3 : (1 - r) / r ≤ 2 * |r - 1| := by
        rw [div_le_iff₀ hζ_pos]
        have h4' : 1 - r ≤ |r - 1| := by rw [← neg_sub]; exact neg_le_abs (r - 1)
        nlinarith only [h4', hζ_norm_lo, abs_nonneg (r - 1)]
      linarith only [h1, h3, hr_sub]
    exact abs_le.mpr ⟨by linarith only [hlo], hup⟩
  have hcos_ge : 1 / 2 ≤ Real.cos φ := by
    have hcos : Real.cos φ = ζ.re / r := Complex.cos_arg hζ_ne
    rw [hcos, le_div_iff₀ hζ_pos]; linarith only [hre_ge, hζ_norm_hi]
  have hsin_le : |Real.sin φ| ≤ (10 / 9 : ℝ) * ‖ζ - 1‖ := by
    have hsin : Real.sin φ = ζ.im / r := Complex.sin_arg ζ
    rw [hsin, abs_div, abs_of_pos hζ_pos, div_le_iff₀ hζ_pos]
    nlinarith only [him_le, hζ_norm_lo, norm_nonneg (ζ - 1)]
  have hφ_abs_le_pi2 : |φ| ≤ Real.pi / 2 := by
    have h1 : φ ∈ Icc (-Real.pi) Real.pi := ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩
    by_contra hgt; push Not at hgt
    have hcos_neg : Real.cos φ < 0 := by
      rcases lt_or_ge φ 0 with hneg | hnn
      · rw [abs_of_neg hneg] at hgt
        have hcos_eq : Real.cos φ = -Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi, neg_neg]
        rw [hcos_eq]; linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith only [h1.1, Real.pi_pos], by linarith only [hgt]⟩ :
          φ + Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))]
      · rw [abs_of_nonneg hnn] at hgt
        have hcos_eq : Real.cos φ = -Real.cos (φ - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
        rw [hcos_eq]; linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith only [hgt], by linarith only [h1.2, Real.pi_pos]⟩ :
          φ - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))]
    linarith only [hcos_ge, hcos_neg]
  have hφ_le : |φ| ≤ 2 * |Real.sin φ| := by
    have hsin_ge : (1 / 2 : ℝ) * |φ| ≤ Real.sin |φ| := by
      let f : ℝ → ℝ := fun t => Real.sin t - (1 / 2 : ℝ) * t
      have hmono : MonotoneOn f (Icc 0 |φ|) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 |φ|) (by fun_prop) (by fun_prop) fun t ht => ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt f (Real.cos t - 1 / 2) t := by
          have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2) t := by
            have h0 := (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
            rw [mul_one] at h0
            exact h0
          exact (Real.hasDerivAt_sin t).sub h1
        rw [hd.deriv]
        have hcos_mono : Real.cos |φ| ≤ Real.cos t :=
          Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, ht.2.le.trans (hφ_abs_le_pi2.trans (by linarith only [Real.pi_pos]))⟩
            ⟨abs_nonneg φ, hφ_abs_le_pi2.trans (by linarith only [Real.pi_pos])⟩ ht.2.le
        rw [Real.cos_abs] at hcos_mono
        linarith only [hcos_ge, hcos_mono]
      have h0 := hmono (left_mem_Icc.mpr (abs_nonneg φ)) (right_mem_Icc.mpr (abs_nonneg φ)) (abs_nonneg φ)
      simp only [f, Real.sin_zero, mul_zero, sub_zero] at h0
      linarith only [h0]
    have hsin_abs : |Real.sin φ| = Real.sin |φ| := by
      rcases le_or_gt 0 φ with hnn | hneg
      · have hφ_le_pi : φ ≤ Real.pi := by rw [abs_of_nonneg hnn] at hφ_abs_le_pi2; linarith only [hφ_abs_le_pi2, Real.pi_pos]
        rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hnn, hφ_le_pi⟩)]
      · have hmφ_le_pi : -φ ≤ Real.pi := by rw [abs_of_neg hneg] at hφ_abs_le_pi2; linarith only [hφ_abs_le_pi2, Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin (-φ) := Real.sin_nonneg_of_mem_Icc ⟨by linarith only [hneg], hmφ_le_pi⟩
        have hsin_np : Real.sin φ ≤ 0 := by rw [Real.sin_neg] at hsin_nn; linarith only [hsin_nn]
        rw [abs_of_neg hneg, abs_of_nonpos hsin_np, Real.sin_neg]
    linarith only [hsin_ge, hsin_abs]
  let w' : ℂ := w + ((Real.log r : ℂ) + (φ : ℂ) * I)
  refine ⟨w', ?_, ?_, ?_⟩
  · dsimp only [w']
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hζ_pos,
      Complex.norm_mul_exp_arg_mul_I ζ]
    dsimp only [z_w, ζ]; field_simp [hzw_ne]
  · have him : w'.im - w.im = φ := by simp [w']
    rw [him]
    have h1 : |φ| ≤ (20 / 9 : ℝ) * ‖ζ - 1‖ := by linarith only [hφ_le, hsin_le]
    have h2 : |φ| ≤ 2 / 9 := by nlinarith only [h1, hζ_le]
    linarith only [h2, Real.pi_gt_three]
  · have hsub : w' - w = (Real.log r : ℂ) + (φ : ℂ) * I := by dsimp [w']; ring
    rw [hsub]
    have htri := norm_add_le (Real.log r : ℂ) ((φ : ℂ) * I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at htri
    rw [← hζ_sub]
    linarith only [htri, hlog_le, hφ_le, hsin_le, norm_nonneg (ζ - 1)]

private theorem thinSlab_u_norm_segment_lip
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w w' : ℂ}
    (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hw' : w' ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    |ds.u_norm w' - ds.u_norm w| ≤ (1 / 1000 : ℝ) * Real.exp (max w.re w'.re) * ‖w' - w‖ := by
  let S : Set ℂ := {z : ℂ | Real.log (s / 4) < z.re ∧ z.re ≤ max w.re w'.re ∧
    g.α < z.im ∧ z.im < g.α + 2 * Real.pi * (N : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [add_re, Complex.smul_re, smul_eq_mul]
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁p
      · rw [zero_mul, zero_add, show t₂ = 1 by linarith only [hsum], one_mul]; exact hb.1
      · calc Real.log (s / 4) = t₁ * Real.log (s / 4) + t₂ * Real.log (s / 4) := by rw [← add_mul, hsum, one_mul]
          _ < t₁ * a.re + t₂ * b.re :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha.1 ht₁p) (mul_le_mul_of_nonneg_left hb.1.le ht₂)
    · simp only [add_re, Complex.smul_re, smul_eq_mul]
      calc t₁ * a.re + t₂ * b.re ≤ t₁ * max w.re w'.re + t₂ * max w.re w'.re :=
          add_le_add (mul_le_mul_of_nonneg_left ha.2.1 ht₁) (mul_le_mul_of_nonneg_left hb.2.1 ht₂)
        _ = max w.re w'.re := by rw [← add_mul, hsum, one_mul]
    · simp only [add_im, Complex.smul_im, smul_eq_mul]
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁p
      · rw [zero_mul, zero_add, show t₂ = 1 by linarith only [hsum], one_mul]; exact hb.2.2.1
      · calc g.α = t₁ * g.α + t₂ * g.α := by rw [← add_mul, hsum, one_mul]
          _ < t₁ * a.im + t₂ * b.im :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha.2.2.1 ht₁p) (mul_le_mul_of_nonneg_left hb.2.2.1.le ht₂)
    · simp only [add_im, Complex.smul_im, smul_eq_mul]
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁p
      · rw [zero_mul, zero_add, show t₂ = 1 by linarith only [hsum], one_mul]; exact hb.2.2.2
      · calc t₁ * a.im + t₂ * b.im < t₁ * (g.α + 2 * Real.pi * (N : ℝ)) + t₂ * (g.α + 2 * Real.pi * (N : ℝ)) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha.2.2.2 ht₁p) (mul_le_mul_of_nonneg_left hb.2.2.2.le ht₂)
          _ = g.α + 2 * Real.pi * (N : ℝ) := by rw [← add_mul, hsum, one_mul]
  have hS_sub : S ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
    ⟨hz.1, hz.2.1.trans_lt (max_lt hw.2.1 hw'.2.1), hz.2.2.1, hz.2.2.2⟩
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ ds.u_norm z := fun z hz =>
    (ds.mg_norm.smooth z (hS_sub hz)).differentiableAt (by simp)
  have hbd : ∀ z ∈ S, ‖fderiv ℝ ds.u_norm z‖ ≤ (1 / 1000 : ℝ) * Real.exp (max w.re w'.re) := by
    intro z hz
    have hgr := ds.mg_norm.gradient z (hS_sub hz)
    have hexp2 : Real.exp (2 * z.re) = Real.exp z.re ^ 2 := by
      rw [show 2 * z.re = z.re + z.re by ring, Real.exp_add, sq]
    rw [hexp2] at hgr
    have hexp_le : Real.exp z.re ≤ Real.exp (max w.re w'.re) := Real.exp_le_exp.mpr hz.2.1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    have hlin : fderiv ℝ ds.u_norm z ξ = ξ.re * fderiv ℝ ds.u_norm z 1 + ξ.im * fderiv ℝ ds.u_norm z I := by
      have hdecomp : ξ = ξ.re • (1 : ℂ) + ξ.im • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [Real.norm_eq_abs, hlin]
    have hcs : (ξ.re * fderiv ℝ ds.u_norm z 1 + ξ.im * fderiv ℝ ds.u_norm z I) ^ 2 ≤
        (ξ.re ^ 2 + ξ.im ^ 2) * (fderiv ℝ ds.u_norm z 1 ^ 2 + fderiv ℝ ds.u_norm z I ^ 2) := by
      nlinarith only [sq_nonneg (ξ.re * fderiv ℝ ds.u_norm z I - ξ.im * fderiv ℝ ds.u_norm z 1)]
    have hξ_sq : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hξ_sq] at hcs
    have hsq_le : |ξ.re * fderiv ℝ ds.u_norm z 1 + ξ.im * fderiv ℝ ds.u_norm z I| ^ 2 ≤
        ((1 / 1000 : ℝ) * Real.exp (max w.re w'.re) * ‖ξ‖) ^ 2 := by
      rw [sq_abs]
      have h1 : ε * Real.exp z.re ≤ (1 / 1000 : ℝ) * Real.exp (max w.re w'.re) := by
        nlinarith only [hε_pos, hε_milli, hexp_le, Real.exp_pos z.re, Real.exp_pos (max w.re w'.re)]
      have hgr' : fderiv ℝ ds.u_norm z 1 ^ 2 + fderiv ℝ ds.u_norm z I ^ 2 ≤
          ((1 / 1000 : ℝ) * Real.exp (max w.re w'.re)) ^ 2 := by
        have hsq1 : (ε * Real.exp z.re) ^ 2 ≤ ((1 / 1000 : ℝ) * Real.exp (max w.re w'.re)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have heq : (ε * Real.exp z.re) ^ 2 = ε ^ 2 * Real.exp z.re ^ 2 := by ring
        linarith only [hgr, hsq1, heq]
      nlinarith only [hcs, hgr', sq_nonneg ‖ξ‖]
    nlinarith only [hsq_le, abs_nonneg (ξ.re * fderiv ℝ ds.u_norm z 1 + ξ.im * fderiv ℝ ds.u_norm z I),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) * Real.exp (max w.re w'.re)) (norm_nonneg ξ)]
  have hwS : w ∈ S := ⟨hw.1, le_max_left _ _, hw.2.2.1, hw.2.2.2⟩
  have hw'S : w' ∈ S := ⟨hw'.1, le_max_right _ _, hw'.2.2.1, hw'.2.2.2⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hS_conv hwS hw'S

/-! ## 2. Ambient-frame `below_graph` theorem -/

private theorem thinSlab_side_vs_g_ambient_aux
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 100)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {q : M} (hq : q ∈ if 0 ≤ sgn * ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g.Ψ w))) :
    sgn * Y q 2 < sgn * Y (g.Ψ w) 2 := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hY_norm_emb : IsClosedEmbedding (fun p => ds.L_norm (Y p - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hw_full : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, Real.pi_pos],
     by nlinarith only [hw.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
  -- Tilt bounds on `e := sgn • ds.L_norm ![0, 0, 1]`.
  set e : Fin 3 → ℝ := sgn • ds.L_norm ![0, 0, 1]
  have he_01 : e 0 ^ 2 = (g.T ![0, 0, 1] 0) ^ 2 ∧ e 1 ^ 2 = (g.T ![0, 0, 1] 1) ^ 2 := by
    have hbase : ds.L_norm ![0, 0, 1] 0 = g.T ![0, 0, 1] 0 ∧ ds.L_norm ![0, 0, 1] 1 = g.T ![0, 0, 1] 1 := by
      rcases ds.choice with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
      · rw [hL]; exact ⟨rfl, rfl⟩
      · rw [hL]; simp [utsMgHeightFlip]
    refine ⟨?_, ?_⟩
    · simp only [e, Pi.smul_apply, smul_eq_mul, hbase.1]; rcases hsgn with rfl | rfl <;> ring
    · simp only [e, Pi.smul_apply, smul_eq_mul, hbase.2]; rcases hsgn with rfl | rfl <;> ring
  have he_xy_sq : e 0 ^ 2 + e 1 ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    rw [he_01.1, he_01.2]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have he_norm_sq : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have h1 : ‖coordinateToEuclidean (ds.L_norm ![0, 0, 1])‖ = ‖coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ :=
      orthogonal_coord_norm_eq ds.L_orth ![0, 0, 1]
    have hsq := congrArg (fun x : ℝ => x ^ 2) h1
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
      star_trivial, star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hsq' : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 =
        (ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2 + (ds.L_norm ![0, 0, 1] 2) ^ 2 := by
      dsimp [e]; rcases hsgn with rfl | rfl <;> simp
    linarith only [hsq, hsq']
  have he2_abs : 99 / 100 < |e 2| := by
    have hsq : (99 / 100 : ℝ) ^ 2 < |e 2| ^ 2 := by rw [sq_abs]; linarith only [he_xy_sq, he_norm_sq]
    nlinarith only [hsq, abs_nonneg (e 2)]
  -- Assume for contradiction `Δz := sgn * (Y q 2 - Y (g.Ψ w) 2) ≥ 0`.
  by_contra hge; push Not at hge
  set Δz : ℝ := sgn * (Y q 2 - Y (g.Ψ w) 2)
  have hΔz_nn : 0 ≤ Δz := by dsimp [Δz]; linarith only [hge]
  have hY_diff : Y q - Y (g.Ψ w) = (sgn * Δz) • (![0, 0, 1] : Fin 3 → ℝ) := by
    have h0 : Y q 0 = Y (g.Ψ w) 0 := by simpa [spatialGraphProjection] using congrArg Complex.re hproj
    have h1 : Y q 1 = Y (g.Ψ w) 1 := by simpa [spatialGraphProjection] using congrArg Complex.im hproj
    have h2 : sgn * Δz = Y q 2 - Y (g.Ψ w) 2 := by dsimp [Δz]; rw [← mul_assoc, hsgn_sq, one_mul]
    ext j; fin_cases j <;> simp [h0, h1, h2]
  set P : Fin 3 → ℝ := ds.L_norm (Y q - Y y)
  set z_q : ℂ := spatialGraphProjection 0 1 P
  set z_w : ℂ := Complex.exp w
  set ρ_q : ℝ := ‖z_q‖
  set ρ_w : ℝ := Real.exp w.re
  have hρw_eq : ‖z_w‖ = ρ_w := Complex.norm_exp w
  have hρw_pos : 0 < ρ_w := Real.exp_pos w.re
  have hP_diff : P - logarithmicGraph ds.u_norm w = Δz • e := by
    rw [← ds.mg_norm.graph w hw_full]
    dsimp only [P, e]
    rw [← map_sub, smul_smul, ← map_smul]; congr 1
    rw [mul_comm, ← hY_diff]; ext j; simp
  have hP2_eq : P 2 = ds.u_norm w + Δz * e 2 := by
    have h := congrArg (fun v : Fin 3 → ℝ => v 2) hP_diff
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, logarithmicGraph,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    linarith only [h]
  have hz_diff_norm : ‖z_q - z_w‖ ≤ Δz / 100 := by
    have hproj_diff : z_q - z_w = (Δz : ℂ) * spatialGraphProjection 0 1 e := by
      have h1 : spatialGraphProjection 0 1 (P - logarithmicGraph ds.u_norm w) =
          spatialGraphProjection 0 1 (Δz • e) := congrArg (spatialGraphProjection 0 1) hP_diff
      rw [map_sub, map_smul] at h1
      have hlg : spatialGraphProjection 0 1 (logarithmicGraph ds.u_norm w) = z_w := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, z_w]
      rw [hlg, Complex.real_smul] at h1; exact h1
    rw [hproj_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔz_nn]
    have hpe : ‖spatialGraphProjection 0 1 e‖ ≤ 1 / 100 := by
      have hsq : ‖spatialGraphProjection 0 1 e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h0 : (spatialGraphProjection 0 1 e).re = e 0 := by simp [spatialGraphProjection]
        have h1 : (spatialGraphProjection 0 1 e).im = e 1 := by simp [spatialGraphProjection]
        rw [h0, h1]; ring
      nlinarith only [hsq, he_xy_sq, norm_nonneg (spatialGraphProjection 0 1 e)]
    nlinarith only [hpe, hΔz_nn]
  have hρw_le : ρ_w ≤ ρ_q + Δz / 100 := by
    have htri := norm_sub_norm_le z_w z_q
    rw [hρw_eq, norm_sub_rev] at htri
    linarith only [htri, hz_diff_norm]
  have huw_bd : |ds.u_norm w| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * (ρ_q + Δz / 100 + s) := by
    have hρw_lo : s / 4 < ρ_w := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw_full.1
    have hρw_hi : ρ_w < R_loc / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw_full.2.1
    have h := htight.1 ρ_w ⟨hρw_lo, hρw_hi⟩ w.im ⟨hw_full.2.2.1, hw_full.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at h
    have habs : |ρ_w - s| ≤ ρ_w + s := abs_le.mpr ⟨by linarith only [hρw_pos, hs_pos], by linarith only [hρw_pos, hs_pos]⟩
    linarith only [h, habs, hρw_le]
  have hP_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 = ρ_q ^ 2 + P 2 ^ 2 := by
    have hd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = ‖coordinateToEuclidean P‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    have hzq : ρ_q ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
      dsimp only [ρ_q]; rw [Complex.sq_norm, Complex.normSq_apply]
      have h0 : z_q.re = P 0 := by simp [z_q, spatialGraphProjection]
      have h1 : z_q.im = P 1 := by simp [z_q, spatialGraphProjection]
      rw [h0, h1]; ring
    simp only [dotProduct, Fin.sum_univ_three]; linarith only [hzq]
  have hq_in_D : q ∈ base.D := by
    by_cases hL : 0 ≤ e 2
    · have hq' : q ∈ sp.U_low := by
        change q ∈ if 0 ≤ e 2 then sp.U_low else sp.U_high at hq
        rwa [ite_eq_left_iff.mpr (fun h => absurd hL h)] at hq
      exact sp.W_low_sub_D (sp.U_low_eq ▸ hq').1
    · have hq' : q ∈ sp.U_high := by
        change q ∈ if 0 ≤ e 2 then sp.U_low else sp.U_high at hq
        rwa [ite_eq_right_iff.mpr (fun h => absurd h hL)] at hq
      exact sp.W_high_sub_D (sp.U_high_eq ▸ hq').1
  have hρq_lt_out : ρ_q < base.R_out := by
    have hd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out :=
      mem_ball.mp (base.D_maps hq_in_D)
    have hρq_nn : 0 ≤ ρ_q := norm_nonneg z_q
    nlinarith only [hP_sq, sq_nonneg (P 2), hd, hρq_nn,
      dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y))]
  have hρq_lt_R4 : ρ_q < R_loc / (4 * C₂) := by linarith only [hρq_lt_out, base.R_out_mem.2, hs_pos]
  have hρq_lt_R2 : ρ_q < R_loc / (2 * C₂) := by
    linarith only [hρq_lt_R4, hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hqV : q ∈ V := base.D_cl_sub_V (subset_closure hq_in_D)
  -- Split on `0 ≤ e 2` (`U_low`) vs `e 2 < 0` (`U_high`).
  by_cases hL_nn : 0 ≤ e 2
  · have hq_Ul : q ∈ sp.U_low := by
      change q ∈ if 0 ≤ e 2 then sp.U_low else sp.U_high at hq
      rwa [ite_eq_left_iff.mpr (fun h => absurd hL_nn h)] at hq
    have he2_gt : 99 / 100 < e 2 := by rwa [abs_of_nonneg hL_nn] at he2_abs
    have hP2_le := sp.U_low_height_le q hq_Ul hq_gt
    by_cases hρq_le : ρ_q ≤ s
    · have h3sq : (3 * s) ^ 2 < ρ_q ^ 2 + P 2 ^ 2 := by
        rw [← hP_sq]
        exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hq_gt
      have hP2_neg : P 2 < -((28 / 10 : ℝ) * s) := by
        have hP2_lt2 : P 2 < 2 * s := by linarith only [hP2_le, hρq_le, hs_pos]
        nlinarith only [h3sq, hρq_le, norm_nonneg z_q, hP2_lt2, hs_pos]
      have hP2_lb : -(176 / 100 : ℝ) * s ≤ P 2 := by
        nlinarith only [hP2_eq, (abs_le.mp huw_bd).1, he2_gt, hΔz_nn, hρq_le, hs_pos]
      linarith only [hP2_neg, hP2_lb, hs_pos]
    · push Not at hρq_le
      have hΔz_ub : Δz < 4 * s + (1 / 400 : ℝ) * ρ_q := by
        nlinarith only [hP2_eq, hP2_le, (abs_le.mp huw_bd).1, he2_gt, hΔz_nn, hs_pos, hρq_le]
      have hclose_q : ‖z_q - z_w‖ < (5 / 100 : ℝ) * ρ_q := by
        linarith only [hz_diff_norm, hΔz_ub, hρq_le, hs_pos]
      have hρw_ge : (19 / 20 : ℝ) * ρ_q < ρ_w := by
        have htri := norm_sub_norm_le z_q z_w
        rw [hρw_eq] at htri; linarith only [htri, hclose_q]
      have hclose_w : ‖z_q - z_w‖ ≤ (1 / 10 : ℝ) * ‖z_w‖ := by
        rw [hρw_eq]; nlinarith only [hclose_q, hρw_ge, hρq_le, hs_pos]
      obtain ⟨w', hw'_exp, hw'_im, hw'_dist⟩ := thinSlab_exp_shift_approx hclose_w
      have hw'_re : Real.exp w'.re = ρ_q := by
        have := congrArg norm hw'_exp; simpa [Complex.norm_exp, ρ_q] using this
      have hw'_full : w' ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρq_le, hs_pos]),
         by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (hs_pos.trans hρq_le) hρq_lt_R2,
         by linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
         by nlinarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
      -- Prove `P 2 < ds.u_norm w'`!
      have hP2_lt_w' : P 2 < ds.u_norm w' := by
        by_cases h1 : w'.im ≤ g.α + 4 * Real.pi
        · have hw'_p : w' + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
            ⟨by simpa [logarithmicGraphStep] using hw'_full.1,
             by simpa [logarithmicGraphStep] using hw'_full.2.1,
             by simp [logarithmicGraphStep]; linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
             by simp [logarithmicGraphStep]; nlinarith only [h1, hN24, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
          have hexp_p : Complex.exp (w' + logarithmicGraphStep) = z_q := by
            rw [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hw'_exp]
          have hlo := sp.U_low_below_g_inner2 q hq_Ul (by linarith only [hq_gt, hs_pos]) _ hw'_p hexp_p.symm
          have hsep := ds.sep_norm w' hw'_full ⟨hw'_p.1, hw'_p.2.1, by linarith only [hw'_p.2.2.1, Real.pi_pos],
            by nlinarith only [hw'_p.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
          linarith only [hlo, hsep]
        · push Not at h1
          by_cases h2 : w'.im < g.α + 4 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ)
          · exact sp.U_low_below_g_inner2 q hq_Ul (by linarith only [hq_gt, hs_pos]) w'
              ⟨hw'_full.1, hw'_full.2.1, h1, h2⟩ hw'_exp.symm
          · push Not at h2
            let w'_m : ℂ := w' - logarithmicGraphStep
            have hw'_m_in2 : w'_m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
              ⟨by simpa [w'_m, logarithmicGraphStep] using hw'_full.1,
               by simpa [w'_m, logarithmicGraphStep] using hw'_full.2.1,
               by simp [w'_m, logarithmicGraphStep]; nlinarith only [h2, hN24, hN1, hN2, hN3, hN4, Real.pi_pos],
               by simp [w'_m, logarithmicGraphStep]; linarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, Real.pi_pos]⟩
            have hexp_m : Complex.exp w'_m = z_q := by
              rw [show w'_m = w' - 2 * Real.pi * I from rfl, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hw'_exp]
            have hlt_m := sp.U_low_below_g_inner2 q hq_Ul (by linarith only [hq_gt, hs_pos]) w'_m hw'_m_in2 hexp_m.symm
            by_contra hle_w'; push Not at hle_w'
            rcases eq_or_lt_of_le hle_w' with hEq_u | hlt_u
            · have hq_eq : q = g.Ψ w' := hY_norm_emb.injective (by
                change P = ds.L_norm (Y (g.Ψ w') - Y y)
                rw [ds.mg_norm.graph w' hw'_full]
                ext j; fin_cases j
                · simpa [z_q, spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hw'_exp.symm
                · simpa [z_q, spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hw'_exp.symm
                · simp [logarithmicGraph, hEq_u])
              exact disjoint_left.mp sp.disj_U_low_E hq_Ul (Or.inl ⟨w',
                ⟨hw'_full.1, hw'_full.2.1, by linarith only [h1, Real.pi_pos],
                 by nlinarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, hN2, hN3, hN4, Real.pi_pos]⟩, hq_eq.symm⟩)
            · have hρq_ext : ρ_q ∈ Ioo ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂) :=
                ⟨by linarith only [hρq_le, hs_pos], hρq_lt_R4.trans (by
                  have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
                  linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring])⟩
              have hθm_ext : w'_m.im ∈ Ioo (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2) :=
                ⟨by linarith only [hw'_m_in2.2.2.1, Real.pi_pos],
                 by nlinarith only [hw'_m_in2.2.2.2, hN2, hN3, hN4, Real.pi_pos]⟩
              have hproj_pol : spatialGraphProjection 0 1 P = (ρ_q : ℂ) * Complex.exp ((w'_m.im : ℂ) * I) := by
                change z_q = _; rw [← hexp_m]
                conv_lhs => rw [← Complex.re_add_im w'_m]
                rw [Complex.exp_add, ← Complex.ofReal_exp]
                have hre_m : w'_m.re = w'.re := by simp [w'_m, logarithmicGraphStep]
                rw [hre_m, hw'_re]
              have hstep_eq : (Real.log ρ_q : ℂ) + ((w'_m.im + 2 * Real.pi : ℝ) : ℂ) * I = w' := by
                apply Complex.ext
                · simp [← hw'_re]
                · simp [w'_m, logarithmicGraphStep]
              have hpol_m : (Real.log ρ_q : ℂ) + (w'_m.im : ℂ) * I = w'_m := by
                apply Complex.ext
                · simp [w'_m, logarithmicGraphStep, ← hw'_re]
                · simp
              have hq_Ψ₂ := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale ds hqV hρq_ext hθm_ext hproj_pol
                (by rw [hstep_eq]; exact hlt_u) (by rw [hpol_m]; exact hlt_m)
              exact disjoint_left.mp sp.disj_U_low_E hq_Ul (Or.inr ⟨w'_m,
                ⟨by rw [← Real.log_exp w'_m.re, show w'_m.re = w'.re by simp [w'_m, logarithmicGraphStep], hw'_re]
                    exact Real.log_lt_log (by positivity) (by linarith only [hρq_le, hs_pos]),
                 by rw [← Real.log_exp w'_m.re, show w'_m.re = w'.re by simp [w'_m, logarithmicGraphStep], hw'_re]
                    exact Real.log_lt_log (hs_pos.trans hρq_le) hρq_lt_R4,
                 by rw [ds.α₂_eq]; linarith only [hw'_m_in2.2.2.1, Real.pi_pos],
                 by rw [ds.α₂_eq]; nlinarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, show w'_m.im = w'.im - 2 * Real.pi by simp [w'_m, logarithmicGraphStep], hN3, hN4, Real.pi_pos]⟩,
                by rw [← hpol_m]; exact hq_Ψ₂.symm⟩)
      -- Contradict `P 2 < ds.u_norm w'` via MVT on `ds.u_norm` between `w` and `w'`!
      have hlip := thinSlab_u_norm_segment_lip hε_pos hε_milli ds hw_full hw'_full
      have hmax_le : Real.exp (max w.re w'.re) ≤ 2 * ρ_w := by
        rcases le_total w.re w'.re with h | h
        · rw [max_eq_right h, hw'_re]; linarith only [hρw_ge, hρq_le, hs_pos]
        · rw [max_eq_left h]; linarith only [hρw_pos]
      have hdist_le : ‖w' - w‖ ≤ 5 * (Δz / (100 * ρ_w)) := by
        have h1 : ‖z_q - z_w‖ / ‖z_w‖ ≤ Δz / (100 * ρ_w) := by
          rw [hρw_eq, div_le_div_iff₀ hρw_pos (by positivity)]
          nlinarith only [hz_diff_norm, hρw_pos]
        linarith only [hw'_dist, h1]
      have hdiff_ub : ds.u_norm w' - ds.u_norm w ≤ (1 / 10000 : ℝ) * Δz := by
        have h1 : (1 / 1000 : ℝ) * Real.exp (max w.re w'.re) * ‖w' - w‖ ≤
            (1 / 1000 : ℝ) * (2 * ρ_w) * (5 * (Δz / (100 * ρ_w))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hdist_le (norm_nonneg _) (by positivity)
        have h2 : (1 / 1000 : ℝ) * (2 * ρ_w) * (5 * (Δz / (100 * ρ_w))) = (1 / 10000 : ℝ) * Δz := by
          field_simp [hρw_pos.ne']; ring
        linarith only [(abs_le.mp hlip).2, h1, h2]
      nlinarith only [hP2_eq, hP2_lt_w', hdiff_ub, he2_gt, hΔz_nn]
  · push Not at hL_nn
    have hq_Uh : q ∈ sp.U_high := by
      change q ∈ if 0 ≤ e 2 then sp.U_low else sp.U_high at hq
      rwa [ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hL_nn))] at hq
    have he2_lt : e 2 < -(99 / 100 : ℝ) := by
      rw [abs_of_neg hL_nn] at he2_abs; linarith only [he2_abs]
    have hP2_ge := sp.U_high_height_ge q hq_Uh hq_gt
    by_cases hρq_le : ρ_q ≤ s
    · have h3sq : (3 * s) ^ 2 < ρ_q ^ 2 + P 2 ^ 2 := by
        rw [← hP_sq]
        exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hq_gt
      have hP2_pos : (28 / 10 : ℝ) * s < P 2 := by
        have hP2_gt : -(2 * s) < P 2 := by linarith only [hP2_ge, hρq_le, hs_pos]
        nlinarith only [h3sq, hρq_le, norm_nonneg z_q, hP2_gt, hs_pos]
      have hP2_ub : P 2 ≤ (176 / 100 : ℝ) * s := by
        nlinarith only [hP2_eq, (abs_le.mp huw_bd).2, he2_lt, hΔz_nn, hρq_le, hs_pos]
      linarith only [hP2_pos, hP2_ub, hs_pos]
    · push Not at hρq_le
      have hΔz_ub : Δz < 4 * s + (1 / 400 : ℝ) * ρ_q := by
        nlinarith only [hP2_eq, hP2_ge, (abs_le.mp huw_bd).2, he2_lt, hΔz_nn, hs_pos, hρq_le]
      have hclose_q : ‖z_q - z_w‖ < (5 / 100 : ℝ) * ρ_q := by
        linarith only [hz_diff_norm, hΔz_ub, hρq_le, hs_pos]
      have hρw_ge : (19 / 20 : ℝ) * ρ_q < ρ_w := by
        have htri := norm_sub_norm_le z_q z_w
        rw [hρw_eq] at htri; linarith only [htri, hclose_q]
      have hclose_w : ‖z_q - z_w‖ ≤ (1 / 10 : ℝ) * ‖z_w‖ := by
        rw [hρw_eq]; nlinarith only [hclose_q, hρw_ge, hρq_le, hs_pos]
      obtain ⟨w', hw'_exp, hw'_im, hw'_dist⟩ := thinSlab_exp_shift_approx hclose_w
      have hw'_re : Real.exp w'.re = ρ_q := by
        have := congrArg norm hw'_exp; simpa [Complex.norm_exp, ρ_q] using this
      have hw'_full : w' ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρq_le, hs_pos]),
         by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (hs_pos.trans hρq_le) hρq_lt_R2,
         by linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
         by nlinarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
      -- Prove `ds.u_norm w' < P 2`!
      have hw'_lt_P2 : ds.u_norm w' < P 2 := by
        by_cases h2 : g.α + 4 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) ≤ w'.im
        · let w'_m : ℂ := w' - logarithmicGraphStep
          have hw'_m_in2 : w'_m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
            ⟨by simpa [w'_m, logarithmicGraphStep] using hw'_full.1,
             by simpa [w'_m, logarithmicGraphStep] using hw'_full.2.1,
             by simp [w'_m, logarithmicGraphStep]; nlinarith only [h2, hN24, hN1, hN2, hN3, hN4, Real.pi_pos],
             by simp [w'_m, logarithmicGraphStep]; linarith only [(abs_lt.mp hw'_im).2, hw.2.2.2, Real.pi_pos]⟩
          have hexp_m : Complex.exp w'_m = z_q := by
            rw [show w'_m = w' - 2 * Real.pi * I from rfl, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hw'_exp]
          have hhi := sp.U_high_above_g_inner2 q hq_Uh (by linarith only [hq_gt, hs_pos]) w'_m hw'_m_in2 hexp_m.symm
          have hsep := ds.sep_norm w'_m ⟨hw'_m_in2.1, hw'_m_in2.2.1, by linarith only [hw'_m_in2.2.2.1, Real.pi_pos],
            by nlinarith only [hw'_m_in2.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩ (by simpa [w'_m] using hw'_full)
          rw [show w'_m + logarithmicGraphStep = w' by simp [w'_m]] at hsep
          linarith only [hhi, hsep]
        · push Not at h2
          by_cases h1 : g.α + 4 * Real.pi < w'.im
          · exact sp.U_high_above_g_inner2 q hq_Uh (by linarith only [hq_gt, hs_pos]) w'
              ⟨hw'_full.1, hw'_full.2.1, h1, h2⟩ hw'_exp.symm
          · push Not at h1
            have hw'_p_in2 : w' + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
              ⟨by simpa [logarithmicGraphStep] using hw'_full.1,
               by simpa [logarithmicGraphStep] using hw'_full.2.1,
               by simp [logarithmicGraphStep]; linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
               by simp [logarithmicGraphStep]; nlinarith only [h1, hN24, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
            have hexp_p : Complex.exp (w' + logarithmicGraphStep) = z_q := by
              rw [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hw'_exp]
            have hgt_p := sp.U_high_above_g_inner2 q hq_Uh (by linarith only [hq_gt, hs_pos]) _ hw'_p_in2 hexp_p.symm
            by_contra hge_w'; push Not at hge_w'
            rcases eq_or_lt_of_le hge_w' with hEq_u | hlt_u
            · have hq_eq : q = g.Ψ w' := hY_norm_emb.injective (by
                change P = ds.L_norm (Y (g.Ψ w') - Y y)
                rw [ds.mg_norm.graph w' hw'_full]
                ext j; fin_cases j
                · simpa [z_q, spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hw'_exp.symm
                · simpa [z_q, spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hw'_exp.symm
                · simp [logarithmicGraph, hEq_u])
              exact disjoint_left.mp sp.disj_U_high_E hq_Uh (Or.inl ⟨w',
                ⟨hw'_full.1, hw'_full.2.1, by linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
                 by nlinarith only [h1, hN24, hN1, hN2, Real.pi_pos]⟩, hq_eq.symm⟩)
            · have hρq_ext : ρ_q ∈ Ioo ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂) :=
                ⟨by linarith only [hρq_le, hs_pos], hρq_lt_R4.trans (by
                  have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
                  linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring])⟩
              have hθ_ext : w'.im ∈ Ioo (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2) :=
                ⟨by linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
                 by nlinarith only [h1, hN24, hN1, Real.pi_pos]⟩
              have hproj_pol : spatialGraphProjection 0 1 P = (ρ_q : ℂ) * Complex.exp ((w'.im : ℂ) * I) := by
                change z_q = _; rw [← hw'_exp]
                conv_lhs => rw [← Complex.re_add_im w']
                rw [Complex.exp_add, ← Complex.ofReal_exp, hw'_re]
              have hstep_eq : (Real.log ρ_q : ℂ) + ((w'.im + 2 * Real.pi : ℝ) : ℂ) * I = w' + logarithmicGraphStep := by
                apply Complex.ext
                · simp [logarithmicGraphStep, ← hw'_re]
                · simp [logarithmicGraphStep]
              have hpol : (Real.log ρ_q : ℂ) + (w'.im : ℂ) * I = w' := by
                apply Complex.ext
                · simp [← hw'_re]
                · simp
              have hq_Ψ₂ := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale ds hqV hρq_ext hθ_ext hproj_pol
                (by rw [hstep_eq]; exact hgt_p) (by rw [hpol]; exact hlt_u)
              exact disjoint_left.mp sp.disj_U_high_E hq_Uh (Or.inr ⟨w',
                ⟨by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρq_le, hs_pos]),
                 by rw [← Real.log_exp w'.re, hw'_re]; exact Real.log_lt_log (hs_pos.trans hρq_le) hρq_lt_R4,
                 by rw [ds.α₂_eq]; linarith only [(abs_lt.mp hw'_im).1, hw.2.2.1, Real.pi_pos],
                 by rw [ds.α₂_eq]; nlinarith only [h1, hN24, hN1, hN2, hN3, hN4, Real.pi_pos]⟩,
                by rw [← hpol]; exact hq_Ψ₂.symm⟩)
      have hlip := thinSlab_u_norm_segment_lip hε_pos hε_milli ds hw_full hw'_full
      have hmax_le : Real.exp (max w.re w'.re) ≤ 2 * ρ_w := by
        rcases le_total w.re w'.re with h | h
        · rw [max_eq_right h, hw'_re]; linarith only [hρw_ge, hρq_le, hs_pos]
        · rw [max_eq_left h]; linarith only [hρw_pos]
      have hdist_le : ‖w' - w‖ ≤ 5 * (Δz / (100 * ρ_w)) := by
        have h1 : ‖z_q - z_w‖ / ‖z_w‖ ≤ Δz / (100 * ρ_w) := by
          rw [hρw_eq, div_le_div_iff₀ hρw_pos (by positivity)]
          nlinarith only [hz_diff_norm, hρw_pos]
        linarith only [hw'_dist, h1]
      have hdiff_ub : ds.u_norm w - ds.u_norm w' ≤ (1 / 10000 : ℝ) * Δz := by
        have h1 : (1 / 1000 : ℝ) * Real.exp (max w.re w'.re) * ‖w' - w‖ ≤
            (1 / 1000 : ℝ) * (2 * ρ_w) * (5 * (Δz / (100 * ρ_w))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hdist_le (norm_nonneg _) (by positivity)
        have h2 : (1 / 1000 : ℝ) * (2 * ρ_w) * (5 * (Δz / (100 * ρ_w))) = (1 / 10000 : ℝ) * Δz := by
          field_simp [hρw_pos.ne']; ring
        linarith only [(abs_le.mp hlip).1, h1, h2]
      nlinarith only [hP2_eq, hw'_lt_P2, hdiff_ub, he2_lt, hΔz_nn]

theorem thinSlab_below_graph_ambient_3s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 100)
    {q : M} (hq : q ∈ if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g.Ψ w))) :
    Y q 2 < Y (g.Ψ w) 2 := by
  have h := thinSlab_side_vs_g_ambient_aux hp hε_pos hε_milli hN hC₂ hscale sp htilt 1 (Or.inl rfl)
    (by simpa only [one_mul] using hq) hq_gt hw hproj
  linarith only [h]

theorem thinSlab_above_graph_ambient_3s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 100)
    {q : M} (hq : q ∈ if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_high else sp.U_low)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g.Ψ w))) :
    Y (g.Ψ w) 2 < Y q 2 := by
  have he_ne : ds.L_norm ![0, 0, 1] 2 ≠ 0 := by
    have h01 : ds.L_norm ![0, 0, 1] 0 = g.T ![0, 0, 1] 0 ∧ ds.L_norm ![0, 0, 1] 1 = g.T ![0, 0, 1] 1 := by
      rcases ds.choice with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
      · rw [hL]; exact ⟨rfl, rfl⟩
      · rw [hL]; simp [utsMgHeightFlip]
    have hxy : (ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [h01.1, h01.2]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h1 : ‖coordinateToEuclidean (ds.L_norm ![0, 0, 1])‖ = ‖coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ :=
      orthogonal_coord_norm_eq ds.L_orth ![0, 0, 1]
    have hsq := congrArg (fun x : ℝ => x ^ 2) h1
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
      star_trivial, star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    intro h0; rw [h0] at hsq; nlinarith only [hsq, hxy]
  have hq' : q ∈ if 0 ≤ (-1 : ℝ) * ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high := by
    by_cases hL : 0 ≤ ds.L_norm ![0, 0, 1] 2
    · have hpos : 0 < ds.L_norm ![0, 0, 1] 2 := lt_of_le_of_ne hL he_ne.symm
      rw [ite_eq_left_iff.mpr (fun h => absurd hL h)] at hq
      rwa [ite_eq_right_iff.mpr (fun h => by linarith only [h, hpos])]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hL)] at hq
      rwa [ite_eq_left_iff.mpr (fun h => by linarith only [h, not_le.mp hL])]
  have h := thinSlab_side_vs_g_ambient_aux hp hε_pos hε_milli hN hC₂ hscale sp htilt (-1) (Or.inr rfl)
    hq' hq_gt hw hproj
  linarith only [h]

theorem thinSlab_below_graph_ambient
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 100)
    {q : M} (hq : q ∈ if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high)
    (hq_gt : 4 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g.Ψ w))) :
    Y q 2 < Y (g.Ψ w) 2 :=
  thinSlab_below_graph_ambient_3s hp hε_pos hε_milli hN hC₂ hscale sp htilt hq
    (by linarith only [hq_gt, hp.s_pos]) hw hproj

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_below_graph_ambient_3s
#print axioms TwoAxisHelicoid.thinSlab_above_graph_ambient_3s
#print axioms TwoAxisHelicoid.thinSlab_below_graph_ambient
