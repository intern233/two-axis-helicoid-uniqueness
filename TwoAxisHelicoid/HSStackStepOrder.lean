import TwoAxisHelicoid.HSStackCase2a

/-!
# Unconditional single-step sheet ordering `g₂ < g₁` (Node C5 core)

Proves `thin_slab_step_sheet_lt` unconditionally for BOTH Alt (1) and Alt (2) of
`thin_slab_lemma_III12_refined` by combining Case 1 (`step_sheet_lt_case1`), Case 2a
(`thin_slab_step_sheet_lt_case2a`), and Case 2b (`step_sheet_lt_case2b`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## Case 1: Alt (1) with horizontal separation `2 * s₁ + (32 / 10) * s₂ < ‖y₂' - y₁'‖` -/

private theorem step_sheet_lt_case1 {M : Type} [TopologicalSpace M] [T2Space M]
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
    (hscale₂ : 4 * c.C₂ * s₂ < R_loc₂)
    (hy₂_in : dist (coordinateToEuclidean (Y y₂)) 0 + R_loc₂ < 2 * r)
    (hy₂_sm : y₂ ∈ oh₁.SigmaMinus)
    (hfar : 4 * s₁ < dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)))
    (hd₀_gt : 2 * s₁ + (32 / 10) * s₂ <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖)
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
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hd₀_pos : 0 < d₀ := by linarith only [hd₀_gt, hs₁, hs₂]
  have hd₀_lt : d₀ < R_min / 8 := by
    have htri := norm_add_le (y₂' - y₀') (y₀' - y₁')
    rw [sub_add_sub_cancel, norm_sub_rev y₀' y₁'] at htri
    linarith only [htri, hy₁_R, hy₂_R]
  set e_out : ℂ := (y₂' - y₁') / (d₀ : ℂ)
  have he_out : ‖e_out‖ = 1 := by
    dsimp only [e_out]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd₀_pos.le, div_self hd₀_pos.ne']
  have he_out_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
  have hy₂₁_e : (y₂' - y₁') * e_out⁻¹ = (d₀ : ℂ) := by
    dsimp only [e_out]
    have hne : y₂' - y₁' ≠ 0 := norm_pos_iff.mp hd₀_pos
    field_simp [hne, hd₀_pos.ne']
  set w_out : ℂ := y₂' + (((21 / 10) * s₂ : ℝ) : ℂ) * e_out
  have hw_out2_eq : (w_out - y₂') * e_out⁻¹ = (((21 / 10) * s₂ : ℝ) : ℂ) := by
    dsimp only [w_out]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ he_out_ne, mul_one]
  have hw_out1_eq : (w_out - y₁') * e_out⁻¹ = ((d₀ + (21 / 10) * s₂ : ℝ) : ℂ) := by
    rw [show w_out - y₁' = (y₂' - y₁') + (w_out - y₂') by ring, add_mul, hy₂₁_e, hw_out2_eq]; push_cast; ring
  have hw_out1 : 2 * s₁ < ((w_out - y₁') * e_out⁻¹).re := by rw [hw_out1_eq, ofReal_re]; linarith only [hd₀_gt, hs₂]
  have hw_out2 : 2 * s₂ < ((w_out - y₂') * e_out⁻¹).re := by rw [hw_out2_eq, ofReal_re]; linarith only [hs₂]
  have hw_out_R : ‖w_out - y₀'‖ < (7 / 4) * R_min := by
    have htri := norm_add_le (w_out - y₂') (y₂' - y₀')
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖w_out - y₂'‖ = (21 / 10) * s₂ := by
      dsimp only [w_out]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he_out, mul_one]
    linarith only [htri, h1, hy₂_R, hs₂_R, hRmin]
  refine thin_slab_propagate_sheet_lt_wide hg₁ hg₂ hs₁ hs₂ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
    he_out he_p hw_out1 hw_out2 hw_out_R hp_low hp_high hp_dir
    hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp ?_
  intro α₁ α₂ hα11 hα12 hα21 hα22 hα1e hα2e
  let U_b : Set ℂ := ball y₂' ((31 / 10) * s₂)
  have hUb_sub : U_b ⊆ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
    intro w hw
    have hwd : ‖w - y₂'‖ < (31 / 10) * s₂ := by simpa [U_b, mem_ball, dist_eq_norm] using hw
    have hinv : exp (-((α₁ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα1e]
    have hre_ge : d₀ - (31 / 10) * s₂ < ((w - y₁') * e_out⁻¹).re := by
      have h1 : (w - y₁') * e_out⁻¹ = (d₀ : ℂ) + (w - y₂') * e_out⁻¹ := by
        rw [show w - y₁' = (y₂' - y₁') + (w - y₂') by ring, add_mul, hy₂₁_e]
      have hb : |((w - y₂') * e_out⁻¹).re| < (31 / 10) * s₂ :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]; exact hwd)
      rw [h1, add_re, ofReal_re]; linarith only [(abs_lt.mp hb).1]
    have hnorm_eq : ‖w - y₁'‖ = ‖(w - y₁') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    have htri := norm_add_le (w - y₂') (y₂' - y₁')
    rw [sub_add_sub_cancel] at htri
    exact ⟨by rw [hinv]; linarith only [hre_ge, hd₀_gt, hs₁, hs₂],
      by rw [hnorm_eq]; exact lt_of_lt_of_le (by linarith only [hre_ge, hd₀_gt, hs₂]) (Complex.re_le_norm _),
      by linarith only [htri, hwd, hd₀_lt, hs₂_R, hRout₁, hRmin]⟩
  have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα11 hα12
  let Φ₁ : ℂ → M := (g₁.Ψ ∘ hg₁.w_map) ∘ thinSlabHalfLog y₁' α₁
  let f₁ : ℂ → ℝ := fun w => Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w)
  have hy₂_not : y₂ ∉ Φ₁ '' U_b := by
    rintro ⟨w, hw, hΦw⟩
    have hξ₁ := hsh1.1 w (hUb_sub hw)
    have hwd : ‖w - y₂'‖ < (31 / 10) * s₂ := by simpa [U_b, mem_ball, dist_eq_norm] using hw
    have hnorm_ge : (1 / 10) * s₂ < ‖w - y₁'‖ := by
      have htri := norm_add_le (w - y₁') (y₂' - w)
      rw [sub_add_sub_cancel', norm_sub_rev y₂' w] at htri
      linarith only [htri, hwd, hd₀_gt, hs₁, hs₂]
    have hcurv := hg₁.mg_h.curvature _ hξ₁
    have hnorm_e : ‖exp (-((α₁ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hexp_re : Real.exp (thinSlabHalfLog y₁' α₁ w).re = ‖w - y₁'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log (lt_trans (by positivity) hnorm_ge)
    rw [hexp_re] at hcurv
    change Real.sqrt 2 * surfaceCurvatureScale Y (Φ₁ w) * ‖w - y₁'‖ ≤ 2 * (1 / 1000 + c.ε) at hcurv
    rw [hΦw, pair₂.scale_eq] at hcurv
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    have hlb : (1 / 10 : ℝ) * c.C₁ ≤ Real.sqrt 2 * (c.C₁ / s₂) * ‖w - y₁'‖ := by
      have h1 : (c.C₁ / s₂) * ((1 / 10) * s₂) ≤ (c.C₁ / s₂) * ‖w - y₁'‖ :=
        mul_le_mul_of_nonneg_left hnorm_ge.le (div_nonneg (by linarith only [hC₁]) hs₂.le)
      have h2 : (c.C₁ / s₂) * ((1 / 10) * s₂) = (1 / 10) * c.C₁ := by field_simp [hs₂.ne']
      have h3 : (c.C₁ / s₂) * ‖w - y₁'‖ ≤ Real.sqrt 2 * (c.C₁ / s₂) * ‖w - y₁'‖ := by
        have hnn : 0 ≤ (c.C₁ / s₂) * ‖w - y₁'‖ := mul_nonneg (div_nonneg (by linarith only [hC₁]) hs₂.le) (norm_nonneg _)
        nlinarith only [hsqrt1, hnn]
      linarith only [h1, h2, h3]
    linarith only [hcurv, hlb, c.hε_le_1000, hC₁]
  have hy₂_Ub : y₂' ∈ U_b := mem_ball_self (by positivity)
  have hy₂_lt : Y y₂ 2 < f₁ y₂' := by
    have hξ₁ := hsh1.1 y₂' (hUb_sub hy₂_Ub)
    have hw₁_in := hg₁.w_map_mem_inner hs₁ hξ₁
    have hgr := hsh1.2.2.2.2 y₂' (hUb_sub hy₂_Ub)
    have hproj : spatialGraphProjection 0 1 (Y y₂) =
        spatialGraphProjection 0 1 (Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ y₂')))) := by
      change y₂' = spatialGraphProjection 0 1 (Y ((g₁.Ψ ∘ hg₁.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ y₂')))
      rw [hgr, thinSlabHorizProj_euclideanGraph]
    have hbelow := oh₁.below_graph (hg₁.htilt_g.trans (by norm_num)) y₂ hy₂_sm hfar _ hw₁_in hproj
    have h2 : Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ y₂'))) 2 = f₁ y₂' := by
      simpa [euclideanGraph, f₁] using congrFun hgr 2
    rwa [h2] at hbelow
  have hy₂_comp : y₂ ∈ thinSlabExtrinsicBallComponent Y V y₂ ((31 / 10) * s₂) :=
    mem_connectedComponentIn ⟨pair₂.memV, mem_ball_self (by positivity)⟩
  have hC₂_lt := thin_slab_clopen_component_lt d isOpen_ball
    (hsh1.2.2.1.mono hUb_sub) (fun w hw => hsh1.2.2.2.1 w (hUb_sub hw))
    (fun w hw => hsh1.2.2.2.2 w (hUb_sub hw))
    (Subset.rfl : ball y₂' ((31 / 10) * s₂) ⊆ U_b)
    hy₂_comp hy₂_not hy₂_comp hy₂_lt
  have hsh2 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₂.mg_h (by positivity) hα21 hα22
  have hnorm_wout : ‖w_out - y₂'‖ = (21 / 10) * s₂ := by
    dsimp only [w_out]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he_out, mul_one]
  have hw_out_ann2 : w_out ∈ thinSlabHalfAnnulus y₂' (2 * s₂) (R_loc₂ / (4 * c.C₂)) α₂ := by
    have hinv : exp (-((α₂ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα2e]
    exact ⟨by rw [hinv, hw_out2_eq, ofReal_re]; positivity,
      by rw [hnorm_wout]; linarith only [hs₂],
      by rw [hnorm_wout]; linarith only [hs₂_R, hRout₂, hRmin]⟩
  have hξ₂ := hsh2.1 w_out hw_out_ann2
  have hξ₂_re : Real.exp (thinSlabHalfLog y₂' α₂ w_out).re = (21 / 10) * s₂ := by
    have hnorm_e : ‖exp (-((α₂ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm_wout]
    exact Real.exp_log (by positivity)
  have hq₂_C₂ := thin_slab_horiz_point_in_ball_comp hg₂ pair₂.memV hs₂ hscale₂ hy₂_in hξ₂ hξ₂_re.le
  have hlt := hC₂_lt _ hq₂_C₂
  have hgr2 := hsh2.2.2.2.2 w_out hw_out_ann2
  have hproj2 : spatialGraphProjection 0 1 (Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)))) = w_out := by
    change spatialGraphProjection 0 1 (Y ((g₂.Ψ ∘ hg₂.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) α₂ w_out))) = w_out
    rw [hgr2, thinSlabHorizProj_euclideanGraph]
  have hY2 : Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out))) 2 =
      Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_out) := by
    simpa [euclideanGraph] using congrFun hgr2 2
  rw [hproj2, hY2] at hlt
  exact hlt

/-! ## Case 2b: Alt (2) (`dist (X y₂) (X y₁) ≤ 4 * s₁`, `32 * s₂ ≤ s₁`, `y₂ ∉ Σ_{y₁, 8 * s₁}`) -/

private theorem step_sheet_lt_case2b {M : Type} [TopologicalSpace M] [T2Space M]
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
    (hscale₂ : 4 * c.C₂ * s₂ < R_loc₂)
    (hy₂_in : dist (coordinateToEuclidean (Y y₂)) 0 + R_loc₂ < 2 * r)
    (hball₂ : thinSlabIntrinsicClosedBall d y₂ (c.R₁ * s₂) ⊆
      oh₁.SigmaMinus \ (oh₁.E ∪ thinSlabExtrinsicBallComponent Y V y₁ (4 * s₁)))
    (hnear : dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) ≤ 4 * s₁)
    (h32 : 32 * s₂ ≤ s₁)
    (hy₂_not8 : y₂ ∉ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁))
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
  have hR₁ : 8 ≤ c.R₁ := c.hR₁
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hD_sq : dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) ^ 2 =
      d₀ ^ 2 + (Y y₂ 2 - Y y₁ 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le : d₀ ≤ 4 * s₁ := (norm_spatialGraphProjection_sub_le_dist (Y y₂) (Y y₁)).trans hnear
  have hdz_le : |Y y₂ 2 - Y y₁ 2| ≤ 4 * s₁ := by
    have h1 : |Y y₂ 2 - Y y₁ 2| ^ 2 ≤ (4 * s₁) ^ 2 := by
      rw [sq_abs]
      have h2 : dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) ^ 2 ≤ (4 * s₁) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hnear 2
      nlinarith only [hD_sq, h2, sq_nonneg d₀]
    exact le_of_sq_le_sq h1 (by positivity)
  have h8s₁_lt1 : 8 * s₁ < R_loc₁ / (4 * c.C₂) := by linarith only [hs₁_R, hRout₁, hRmin]
  have h8s₁_lt5 : 8 * s₁ < R_loc₁ / (5 * c.C₂) := by
    have h45 : R_loc₁ / (4 * c.C₂) = (5 / 4) * (R_loc₁ / (5 * c.C₂)) := by ring
    linarith only [hs₁_R, hRout₁, h45, hRmin]
  have h8s₁_lt2 : 8 * s₁ < R_loc₂ / (4 * c.C₂) := by linarith only [hs₁_R, hRout₂, hRmin]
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
  set r_out : ℝ := (42 / 10) * s₁ - d₀ / 2
  have hr_out_lo : (22 / 10) * s₁ ≤ r_out := by dsimp [r_out]; linarith only [hd₀_le]
  have hr_out_hi : r_out ≤ (42 / 10) * s₁ := by dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁')]
  set w_out : ℂ := y₂' + (r_out : ℂ) * e_out
  have hw_out2_eq : (w_out - y₂') * e_out⁻¹ = (r_out : ℂ) := by
    dsimp only [w_out]; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ he_out_ne, mul_one]
  have hw_out1_eq : (w_out - y₁') * e_out⁻¹ = ((d₀ + r_out : ℝ) : ℂ) := by
    rw [show w_out - y₁' = (y₂' - y₁') + (w_out - y₂') by ring, add_mul, hy₂₁_e, hw_out2_eq]; push_cast; ring
  have hw_out1 : 2 * s₁ < ((w_out - y₁') * e_out⁻¹).re := by
    rw [hw_out1_eq, ofReal_re]; dsimp [r_out]; linarith only [norm_nonneg (y₂' - y₁'), hs₁]
  have hw_out2 : 2 * s₂ < ((w_out - y₂') * e_out⁻¹).re := by
    rw [hw_out2_eq, ofReal_re]; linarith only [hr_out_lo, h32, hs₂]
  have hw_out_R : ‖w_out - y₀'‖ < (7 / 4) * R_min := by
    have htri := norm_add_le (w_out - y₂') (y₂' - y₀')
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖w_out - y₂'‖ = r_out := by
      dsimp only [w_out]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr_out_lo, hs₁]), he_out, mul_one]
    linarith only [htri, h1, hr_out_hi, hy₂_R, hs₁_R, hRmin]
  set R_in : ℝ := (11 / 10) * r_out + s₂
  have hRin_le : R_in ≤ (47 / 10) * s₁ - d₀ / 2 := by dsimp [R_in, r_out]; linarith only [h32, hs₂, norm_nonneg (y₂' - y₁')]
  have hRin_gt_s₂ : s₂ < R_in := by dsimp [R_in]; linarith only [hr_out_lo, hs₁]
  let S_dom : Set ℂ := almostFlatLogRegion (s₂ / 4) R_in g₂.α part3N
  have hS_sub_Ω : S_dom ⊆ almostFlatLogRegion (s₂ / 4) (R_loc₂ / (2 * c.C₂)) g₂.α part3N := by
    intro w hw
    have hRin_lt : R_in < R_loc₂ / (2 * c.C₂) := by
      have h2 : R_loc₂ / (2 * c.C₂) = 2 * (R_loc₂ / (4 * c.C₂)) := by ring
      linarith only [hRin_le, norm_nonneg (y₂' - y₁'), h8s₁_lt2, h2, hs₁]
    exact ⟨hw.1, lt_trans hw.2.1 (Real.log_lt_log (by linarith only [hRin_gt_s₂, hs₂]) hRin_lt), hw.2.2.1, hw.2.2.2⟩
  set W₈ : Set M := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₁)) (8 * s₁)
  have hSin_sub_W₈ : g₂.Ψ '' S_dom ⊆ W₈ := by
    rintro q ⟨w, hw, rfl⟩
    have hw_Ω := hS_sub_Ω hw
    have hre_lt : Real.exp w.re < R_in := by
      have := Real.exp_lt_exp.mpr hw.2.1; rwa [Real.exp_log (by linarith only [hRin_gt_s₂, hs₂])] at this
    have hu := ThinSlabPairGraph.height_near_center_bound g₂ hs₂ (by linarith only [hC₂]) hscale₂
      c.hε_pos c.hε_le_part3Eps hw_Ω hRin_gt_s₂.le hre_lt.le
    have hv := ThinSlabPairGraph.vertical_coord_dev_le g₂ hg₂.htilt_g hw_Ω
    have hu_le : |g₂.u w| ≤ (1 / 5) * s₁ := by linarith only [hu, hRin_le, h32, hs₂, norm_nonneg (y₂' - y₁')]
    have hv_le : |Y (g₂.Ψ w) 2 - Y y₂ 2| ≤ (1 / 4) * s₁ := by
      linarith only [hv, hu_le, hre_lt, hRin_le, norm_nonneg (y₂' - y₁'), hs₁]
    have hd2_le : dist (coordinateToEuclidean (Y (g₂.Ψ w))) (coordinateToEuclidean (Y y₂)) ≤
        Real.exp w.re + |g₂.u w| := by
      have hdsq := ThinSlabPairGraph.dist_sq_eq g₂ hw_Ω
      have hsq : dist (coordinateToEuclidean (Y (g₂.Ψ w))) (coordinateToEuclidean (Y y₂)) ^ 2 ≤
          (Real.exp w.re + |g₂.u w|) ^ 2 := by
        rw [hdsq, ← sq_abs (g₂.u w)]; nlinarith only [Real.exp_pos w.re, abs_nonneg (g₂.u w)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hhoriz1 : ‖spatialGraphProjection 0 1 (Y (g₂.Ψ w)) - y₁'‖ ≤ (49 / 10) * s₁ + d₀ / 2 := by
      have htri := norm_add_le (spatialGraphProjection 0 1 (Y (g₂.Ψ w)) - y₂') (y₂' - y₁')
      rw [sub_add_sub_cancel] at htri
      have h2 := (norm_spatialGraphProjection_sub_le_dist (Y (g₂.Ψ w)) (Y y₂)).trans hd2_le
      linarith only [htri, h2, hre_lt, hRin_le, hu_le]
    have hvert1 : |Y (g₂.Ψ w) 2 - Y y₁ 2| ≤ |Y y₂ 2 - Y y₁ 2| + (1 / 4) * s₁ := by
      have h1 := abs_add_le (Y (g₂.Ψ w) 2 - Y y₂ 2) (Y y₂ 2 - Y y₁ 2)
      rw [sub_add_sub_cancel] at h1; linarith only [h1, hv_le]
    have hsq1 : dist (coordinateToEuclidean (Y (g₂.Ψ w))) (coordinateToEuclidean (Y y₁)) ^ 2 < (8 * s₁) ^ 2 := by
      have hdsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (g₂.Ψ w)) (Q := Y y₁)
      have h1 : ‖spatialGraphProjection 0 1 (Y (g₂.Ψ w)) - y₁'‖ ^ 2 ≤ ((49 / 10) * s₁ + d₀ / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hhoriz1 2
      have h2 : (Y (g₂.Ψ w) 2 - Y y₁ 2) ^ 2 ≤ (|Y y₂ 2 - Y y₁ 2| + (1 / 4) * s₁) ^ 2 := by
        rw [← sq_abs (Y (g₂.Ψ w) 2 - Y y₁ 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hvert1 2
      have hD2 : d₀ ^ 2 + |Y y₂ 2 - Y y₁ 2| ^ 2 ≤ (4 * s₁) ^ 2 := by
        rw [sq_abs, ← hD_sq]; exact pow_le_pow_left₀ dist_nonneg hnear 2
      nlinarith only [hdsq, h1, h2, hD2, hd₀_le, hdz_le, norm_nonneg (y₂' - y₁'), abs_nonneg (Y y₂ 2 - Y y₁ 2), hs₁]
    refine ⟨(connectedComponentIn_subset _ _ (g₂.mapsTo_comp w hw_Ω)).1, mem_ball.mpr ?_⟩
    change dist (coordinateToEuclidean (Y (g₂.Ψ w))) (coordinateToEuclidean (Y y₁)) < 8 * s₁
    nlinarith only [hsq1, dist_nonneg (x := coordinateToEuclidean (Y (g₂.Ψ w))) (y := coordinateToEuclidean (Y y₁)), hs₁]
  obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g₂.near_center
  set w₀ : ℂ := (Real.log s₂ : ℂ) + (θ₀ : ℂ) * I
  have hw₀_S : w₀ ∈ S_dom := ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hs₂]),
    by simp [w₀]; exact Real.log_lt_log hs₂ hRin_gt_s₂,
    by simpa [w₀] using hθ₀1, by simpa [w₀] using hθ₀2⟩
  have hq₀_sm : g₂.Ψ w₀ ∈ oh₁.SigmaMinus :=
    (hball₂ (hdist₀.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hR₁, hs₂])))).1
  have hSin_conn : IsPreconnected (g₂.Ψ '' S_dom) :=
    (convex_almostFlatLogRegion _ _ _ _).isPreconnected.image g₂.Ψ (g₂.mg.continuous.mono hS_sub_Ω)
  have hSin_disj_8 : ∀ q ∈ g₂.Ψ '' S_dom, q ∉ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁) := by
    intro q hq hq8
    have hq₀_8 : g₂.Ψ w₀ ∈ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁) := by
      have hcomp_eq : thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁) = connectedComponentIn W₈ q :=
        connectedComponentIn_eq hq8
      rw [hcomp_eq]
      exact hSin_conn.subset_connectedComponentIn hq hSin_sub_W₈ ⟨w₀, hw₀_S, rfl⟩
    have hq₀_comp2 : g₂.Ψ w₀ ∈ thinSlabExtrinsicBallComponent Y V y₂ (3 * s₂) :=
      mem_extrinsicBallComponent_of_intrinsicEDist_lt d pair₂.memV (by positivity)
        (by have h1 : 3 * s₂ < R_loc₂ := by nlinarith only [hscale₂, hC₂, hs₂]
            linarith only [hy₂_in, h1])
        (lt_of_le_of_lt hdist₀ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs₂])))
    have hsub8 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₂)) (3 * s₂) ⊆ W₈ := by
      intro p ⟨hpV, hpb⟩
      refine ⟨hpV, mem_ball.mpr ?_⟩
      change dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y₁)) < 8 * s₁
      have htri := dist_triangle (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y₂))
        (coordinateToEuclidean (Y y₁))
      have hpb' : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y₂)) < 3 * s₂ := mem_ball.mp hpb
      linarith only [htri, hpb', hnear, h32, hs₂]
    have hy₂_self : y₂ ∈ thinSlabExtrinsicBallComponent Y V y₂ (3 * s₂) :=
      mem_connectedComponentIn ⟨pair₂.memV, mem_ball_self (by positivity)⟩
    apply hy₂_not8
    have hcomp_eq : thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁) = connectedComponentIn W₈ (g₂.Ψ w₀) :=
      connectedComponentIn_eq hq₀_8
    rw [hcomp_eq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hq₀_comp2
      ((connectedComponentIn_subset _ _).trans hsub8) hy₂_self
  have hSin_sub_sm : g₂.Ψ '' S_dom ⊆ oh₁.SigmaMinus := by
    apply thinSlab_subset_open_of_isPreconnected_disjoint_frontier hSin_conn oh₁.open_SigmaMinus
      ⟨w₀, hw₀_S, rfl⟩ hq₀_sm
    intro q hq hfr
    have hqW := hSin_sub_W₈ hq
    have hq_dist8 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₁)) < 8 * s₁ := mem_ball.mp hqW.2
    have hU_open : IsOpen (W₈ \ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁)) :=
      thin_slab_extrinsicBallComponent_compl_isOpen d y₁ (8 * s₁)
    have hq_U : q ∈ W₈ \ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁) := ⟨hqW, hSin_disj_8 q hq⟩
    rcases oh₁.frontier_sub_core q hfr (lt_trans hq_dist8 h8s₁_lt5) with hcl_g | hcl_4
    · obtain ⟨p', hp'U, hp'g⟩ := mem_closure_iff.mp hcl_g _ hU_open hq_U
      have hp'_Ehat : p' ∈ oh₁.Ehat := by
        rcases hp'g with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
        · exact oh₁.E_sub_Ehat (oh₁.graph_sub_E w₁ hw₁)
        · exact oh₁.E_sub_Ehat (oh₁.graph₂_sub_E w₂ hw₂)
      exact hp'U.2 (oh₁.Ehat_inner_sub_comp p' hp'_Ehat (mem_ball.mp hp'U.1.2))
    · obtain ⟨p', hp'U, hp'4⟩ := mem_closure_iff.mp hcl_4 _ hU_open hq_U
      have hsub48 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₁)) (4 * s₁) ⊆ W₈ :=
        fun z ⟨hzV, hzb⟩ => ⟨hzV, ball_subset_ball (by linarith only [hs₁]) hzb⟩
      exact hp'U.2 (connectedComponentIn_mono y₁ hsub48 hp'4)
  refine thin_slab_propagate_sheet_lt_wide hg₁ hg₂ hs₁ hs₂ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
    he_out he_p hw_out1 hw_out2 hw_out_R hp_low hp_high hp_dir
    hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp ?_
  intro α₁ α₂ hα11 hα12 hα21 hα22 hα1e hα2e
  have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα11 hα12
  have hsh2 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₂.mg_h (by positivity) hα21 hα22
  have hnorm1 : ‖w_out - y₁'‖ = d₀ + r_out := by
    have h1 : ‖w_out - y₁'‖ = ‖(w_out - y₁') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [h1, hw_out1_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith only [norm_nonneg (y₂' - y₁'), hr_out_lo, hs₁])]
  have hnorm2 : ‖w_out - y₂'‖ = r_out := by
    have h1 : ‖w_out - y₂'‖ = ‖(w_out - y₂') * e_out⁻¹‖ := by rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [h1, hw_out2_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr_out_lo, hs₁])]
  have hw_ann1 : w_out ∈ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
    have hinv : exp (-((α₁ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα1e]
    exact ⟨by rw [hinv, hw_out1_eq, ofReal_re]; linarith only [norm_nonneg (y₂' - y₁'), hr_out_lo, hs₁],
      by rw [hnorm1]; linarith only [norm_nonneg (y₂' - y₁'), hr_out_lo, hs₁],
      by rw [hnorm1]; dsimp [r_out]; linarith only [hd₀_le, h8s₁_lt1, hs₁]⟩
  have hw_ann2 : w_out ∈ thinSlabHalfAnnulus y₂' (2 * s₂) (R_loc₂ / (4 * c.C₂)) α₂ := by
    have hinv : exp (-((α₂ : ℂ) * I)) = e_out⁻¹ := by rw [Complex.exp_neg, hα2e]
    exact ⟨by rw [hinv, hw_out2_eq, ofReal_re]; linarith only [hr_out_lo, hs₁],
      by rw [hnorm2]; linarith only [hr_out_lo, h32, hs₂],
      by rw [hnorm2]; linarith only [hr_out_hi, h8s₁_lt2, hs₁]⟩
  have hξ₁ := hsh1.1 w_out hw_ann1
  have hξ₂ := hsh2.1 w_out hw_ann2
  have hw₁_in := hg₁.w_map_mem_inner hs₁ hξ₁
  have hw₂ := hg₂.w_map_mem_full hs₂ hξ₂
  have hre2_lt : Real.exp (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)).re < R_in := by
    have h := thin_slab_horizontal_re_bound hg₂ hs₂ hξ₂
    have hnorm_e : ‖exp (-((α₂ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξre : Real.exp (thinSlabHalfLog y₂' α₂ w_out).re = r_out := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one, hnorm2]
      exact Real.exp_log (by linarith only [hr_out_lo, hs₁])
    rw [hξre] at h; dsimp [R_in]; linarith only [h, hs₂]
  have hw₂_S : hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out) ∈ S_dom :=
    ⟨hw₂.1, by rw [← Real.exp_lt_exp, Real.exp_log (by linarith only [hRin_gt_s₂, hs₂])]; exact hre2_lt,
      hw₂.2.2.1, hw₂.2.2.2⟩
  have hq₂_sm : g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)) ∈ oh₁.SigmaMinus :=
    hSin_sub_sm ⟨_, hw₂_S, rfl⟩
  have hgr1 := hsh1.2.2.2.2 w_out hw_ann1
  have hgr2 := hsh2.2.2.2.2 w_out hw_ann2
  have hproj2 : spatialGraphProjection 0 1 (Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)))) = w_out := by
    change spatialGraphProjection 0 1 (Y ((g₂.Ψ ∘ hg₂.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) α₂ w_out))) = w_out
    rw [hgr2, thinSlabHorizProj_euclideanGraph]
  have hproj1 : spatialGraphProjection 0 1 (Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ w_out)))) = w_out := by
    change spatialGraphProjection 0 1 (Y ((g₁.Ψ ∘ hg₁.w_map) (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ w_out))) = w_out
    rw [hgr1, thinSlabHorizProj_euclideanGraph]
  have hdist_gt4 : 4 * s₁ < dist (coordinateToEuclidean (Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)))))
      (coordinateToEuclidean (Y y₁)) := by
    have h1 := norm_spatialGraphProjection_sub_le_dist (Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out)))) (Y y₁)
    rw [hproj2] at h1; change ‖w_out - y₁'‖ ≤ _ at h1
    rw [hnorm1] at h1; dsimp only [r_out] at h1; linarith only [h1, norm_nonneg (y₂' - y₁'), hs₁]
  have hbelow := oh₁.below_graph (hg₁.htilt_g.trans (by norm_num)) _ hq₂_sm hdist_gt4 _ hw₁_in (hproj2.trans hproj1.symm)
  have hY1 : Y (g₁.Ψ (hg₁.w_map (thinSlabHalfLog y₁' α₁ w_out))) 2 = Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_out) := by
    simpa [euclideanGraph] using congrFun hgr1 2
  have hY2 : Y (g₂.Ψ (hg₂.w_map (thinSlabHalfLog y₂' α₂ w_out))) 2 = Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_out) := by
    simpa [euclideanGraph] using congrFun hgr2 2
  rwa [hY1, hY2] at hbelow

/-! ## Main unconditional single-step ordering theorem -/

/-- **Unconditional single-step sheet ordering (`g₂ < g₁`)** for any stepped pair produced by
`thin_slab_lemma_III12_refined`, valid for BOTH Alt (1) and Alt (2) and ANY target angles `θ₁, θ₂`
in the wide band `[α_h + 3π/2, α_h + 2π(part3N - 5) - 3π/2]`. -/
theorem thin_slab_step_sheet_lt {M : Type} [TopologicalSpace M] [T2Space M]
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
    (hy₂_in : dist (coordinateToEuclidean (Y y₂)) 0 + R_loc₂ < 2 * r)
    (hy₂_sm : y₂ ∈ oh₁.SigmaMinus)
    (hball₂ : thinSlabIntrinsicClosedBall d y₂ (c.R₁ * s₂) ⊆
      oh₁.SigmaMinus \ (oh₁.E ∪ thinSlabExtrinsicBallComponent Y V y₁ (4 * s₁)))
    (hD_R : dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) < R_min / 2)
    (hdich : (4 * s₁ < dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) ∧
        128 * s₂ ≤ dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁))) ∨
      (dist (coordinateToEuclidean (Y y₂)) (coordinateToEuclidean (Y y₁)) ≤ 4 * s₁ ∧
        32 * s₂ ≤ s₁ ∧ y₂ ∉ thinSlabExtrinsicBallComponent Y V y₁ (8 * s₁)))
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
  rcases hdich with ⟨hfar, h128⟩ | ⟨hnear, h32, hnot8⟩
  · by_cases hd₀ : 2 * s₁ + (32 / 10) * s₂ <
        ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖
    · exact step_sheet_lt_case1 pair₂ oh₁ hg₁ hg₂ hs₁ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
        hscale₂ hy₂_in hy₂_sm hfar hd₀ he_p hp_low hp_high hp_dir
        hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp
    · push Not at hd₀
      exact thin_slab_step_sheet_lt_case2a pair₂ oh₁ hg₁ hg₂ hs₁ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
        hscale₁ hscale₂ hy₂_sm hD_R hfar h128 hd₀ he_p hp_low hp_high hp_dir
        hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp
  · exact step_sheet_lt_case2b pair₂ oh₁ hg₁ hg₂ hs₁ hRmin hy₁_R hy₂_R hs₁_R hs₂_R hRout₁ hRout₂
      hscale₂ hy₂_in hball₂ hnear h32 hnot8 he_p hp_low hp_high hp_dir
      hθ₁_lo hθ₁_hi hθ₂_lo hθ₂_hi hθ₁_exp hθ₂_exp

end TwoAxisHelicoid.HSStack
