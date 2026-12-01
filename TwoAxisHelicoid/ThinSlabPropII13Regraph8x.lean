import TwoAxisHelicoid.ThinSlabPropII13TightRegraph

/-!
# Tight horizontal re-graphing under `|u w| ≤ 8 * exp w.re` and `htilt ≤ 1 / 2000`

Exports `thinSlab_regraph_horizontal_tight_8x : ... → Nonempty (ThinSlabTightHorizData mg)`.
Used by `ThinSlabPropII13NestingBig` on the full domain `(s / 4, R_loc / (2 C₂))` where
`thinSlab_doubleSpiral_tight_height` yields `|g.u w| ≤ 1.75 s + 0.001 |ρ - s| < 8 ρ`
and `thinSlab_frame_almost_vertical` yields `htilt ≤ 1 / 2000`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

private theorem r8x_log_contraction_inverse_tight {h : ℂ → ℂ} {ρ₁ ρ₂ α θ₀ η : ℝ} {N : ℕ}
    (_hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000) (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂)
    (hN : 2 ≤ N)
    (hh_norm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖h w‖ ≤ 10 * η)
    (hh_sm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ h w)
    (hh_df : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖fderiv ℝ h w‖ ≤ 1 / 50) :
    let Ω_h := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α + θ₀ + 1 / 10 < ξ.im ∧ ξ.im < α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10}
    ∃ w_map : ℂ → ℂ,
      MapsTo w_map Ω_h (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ Ω_h, w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ) ∧
      (∀ ξ ∈ Ω_h, ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η) ∧
      (∀ ξ ∈ Ω_h, ContDiffAt ℝ ∞ w_map ξ) ∧
      (∀ w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1),
        ∃ ξ ∈ Ω_h, w_map ξ = w) := by
  classical
  intro Ω_h
  have hρ₂_pos : 0 < ρ₂ := by nlinarith only [hρ₁, hρ₁₂]
  have hlog2524 : (1 / 25 : ℝ) ≤ Real.log (25 / 24 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25)
    have h2 : Real.log (25 / 24 : ℝ) = -Real.log (24 / 25 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith only [h1, h2]
  have hΩ_open : IsOpen Ω_h :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hball_sub (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := abs_le.mp ((abs_re_le_norm _).trans hw)
    have him := abs_le.mp ((abs_im_le_norm _).trans hw)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero] at hre him
    have hlog_l : Real.log ((25 / 24 : ℝ) * ρ₁) = Real.log (25 / 24 : ℝ) + Real.log ρ₁ :=
      Real.log_mul (by norm_num) hρ₁.ne'
    have hlog_u : Real.log ((24 / 25 : ℝ) * ρ₂) = Real.log ρ₂ - Real.log (25 / 24 : ℝ) := by
      rw [show (24 / 25 : ℝ) * ρ₂ = ρ₂ / (25 / 24 : ℝ) by ring, Real.log_div hρ₂_pos.ne' (by norm_num)]
    exact ⟨by linarith only [hξ.1, hlog_l, hlog2524, hre.1],
      by linarith only [hξ.2.1, hlog_u, hlog2524, hre.2],
      by linarith only [hξ.2.2.1, him.1],
      by linarith only [hξ.2.2.2, him.2]⟩
  have hh_lip (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      LipschitzOnWith (1 / 50 : NNReal) h (closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun w hw => (hh_sm w (hball_sub ξ hξ hw)).differentiableAt (by simp))
      (fun w hw => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hh_df w (hball_sub ξ hξ hw))
      (convex_closedBall _ _)
  have hexists (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      ∃ w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50), w + (θ₀ : ℂ) * I + h w = ξ := by
    let B := closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)
    let instCompleteB : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let x0 : B := ⟨ξ - (θ₀ : ℂ) * I, mem_closedBall_self (by norm_num)⟩
    let instNonemptyB : Nonempty B := ⟨x0⟩
    let Φ : B → B := fun w =>
      ⟨ξ - (θ₀ : ℂ) * I - h w.1, by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (hh_norm w.1 (hball_sub ξ hξ w.2)).trans (by linarith only [hη])⟩
    have hcontr : ContractingWith (1 / 50 : NNReal) Φ := by
      refine ⟨by norm_num, fun x y => ?_⟩
      change edist (ξ - (θ₀ : ℂ) * I - h x.1) (ξ - (θ₀ : ℂ) * I - h y.1) ≤ (1 / 50 : NNReal) * edist x.1 y.1
      rw [edist_sub_left]; exact hh_lip ξ hξ x.2 y.2
    let w_fix : B := hcontr.fixedPoint Φ
    refine ⟨w_fix.1, w_fix.2, ?_⟩
    have hval : ξ - (θ₀ : ℂ) * I - h w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    linear_combination -hval
  let w_map : ℂ → ℂ := fun ξ => if hξ : ξ ∈ Ω_h then Classical.choose (hexists ξ hξ) else 0
  have hw_ball (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).1
  have hw_F (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).2
  have hw_mem (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
    hball_sub ξ hξ (hw_ball ξ hξ)
  have hw_close (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η := by
    have hF := hw_F ξ hξ
    rw [show w_map ξ - (ξ - (θ₀ : ℂ) * I) = -h (w_map ξ) by linear_combination hF, norm_neg]
    exact hh_norm _ (hw_mem ξ hξ)
  have hw_unique (ξ : ℂ) (hξ : ξ ∈ Ω_h) (w : ℂ)
      (hw_b : w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)) (hw_eq : w + (θ₀ : ℂ) * I + h w = ξ) :
      w_map ξ = w := by
    have hdiff : w_map ξ - w = -(h (w_map ξ) - h w) := by linear_combination hw_F ξ hξ - hw_eq
    have h1 : ‖w_map ξ - w‖ = ‖h (w_map ξ) - h w‖ := by rw [hdiff, norm_neg]
    have h2 : ‖h (w_map ξ) - h w‖ ≤ (1 / 50 : ℝ) * ‖w_map ξ - w‖ := by
      have hlip := (hh_lip ξ hξ).dist_le_mul (w_map ξ) (hw_ball ξ hξ) w hw_b
      simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hlip
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [h1, h2, norm_nonneg (w_map ξ - w)]))
  have hw_contAt (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContinuousAt w_map ξ := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open ξ hξ
    set δ' := min δ (1 / 100)
    have hlip_loc : ∀ ξ' ∈ ball ξ δ', ‖w_map ξ' - w_map ξ‖ ≤ 2 * ‖ξ' - ξ‖ := by
      intro ξ' hξ'
      have hξ'_mem : ξ' ∈ Ω_h := hδ_sub (ball_subset_ball (min_le_left _ _) hξ')
      have hξ'_ball : w_map ξ' ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hw_close ξ' hξ'_mem
        have h2 : ‖ξ' - ξ‖ < 1 / 100 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hξ').trans_le (min_le_right _ _)
        have htri := norm_add_le (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) (ξ' - ξ)
        rw [show (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) + (ξ' - ξ) = w_map ξ' - (ξ - (θ₀ : ℂ) * I) by ring] at htri
        linarith only [htri, h1, h2, hη]
      have hdiff : w_map ξ' - w_map ξ = (ξ' - ξ) - (h (w_map ξ') - h (w_map ξ)) := by
        linear_combination hw_F ξ' hξ'_mem - hw_F ξ hξ
      have hh_diff : ‖h (w_map ξ') - h (w_map ξ)‖ ≤ (1 / 50 : ℝ) * ‖w_map ξ' - w_map ξ‖ := by
        have h1 := (hh_lip ξ hξ).dist_le_mul (w_map ξ') hξ'_ball (w_map ξ) (hw_ball ξ hξ)
        simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h1
      have htri : ‖w_map ξ' - w_map ξ‖ ≤ ‖ξ' - ξ‖ + ‖h (w_map ξ') - h (w_map ξ)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      linarith only [htri, hh_diff, norm_nonneg (ξ' - ξ)]
    rw [Metric.continuousAt_iff]
    intro r hr
    refine ⟨min δ' (r / 2), lt_min (lt_min hδ_pos (by norm_num)) (by positivity), fun ξ' hξ' => ?_⟩
    rw [dist_eq_norm] at hξ' ⊢
    have h1 := hlip_loc ξ' (mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hξ' (min_le_left _ _)))
    have h2 : ‖ξ' - ξ‖ < r / 2 := lt_of_lt_of_le hξ' (min_le_right _ _)
    linarith only [h1, h2]
  have hw_sm (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContDiffAt ℝ ∞ w_map ξ := by
    let F : ℂ → ℂ := fun w => w + (θ₀ : ℂ) * I + h w
    have hF_sm : ContDiffAt ℝ ∞ F (w_map ξ) :=
      (contDiffAt_id.add contDiffAt_const).add (hh_sm _ (hw_mem ξ hξ))
    have hF_inj : Function.Injective (fderiv ℝ F (w_map ξ)) := by
      have hdh := (hh_sm _ (hw_mem ξ hξ)).differentiableAt (by simp)
      have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ h (w_map ξ)) (w_map ξ) :=
        ((hasFDerivAt_id (w_map ξ)).add_const ((θ₀ : ℂ) * I)).fun_add hdh.hasFDerivAt
      rw [hFd.fderiv, injective_iff_map_eq_zero]
      intro d hd
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at hd
      have hd_eq : d = -fderiv ℝ h (w_map ξ) d := eq_neg_of_add_eq_zero_left hd
      have h1 : ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := by
        calc ‖d‖ = ‖-fderiv ℝ h (w_map ξ) d‖ := congrArg norm hd_eq
          _ = ‖fderiv ℝ h (w_map ξ) d‖ := norm_neg _
      have h2 := (fderiv ℝ h (w_map ξ)).le_opNorm d
      have h3 := hh_df _ (hw_mem ξ hξ)
      have h4 : ‖d‖ ≤ (1 / 50 : ℝ) * ‖d‖ :=
        calc ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := h1
          _ ≤ ‖fderiv ℝ h (w_map ξ)‖ * ‖d‖ := h2
          _ ≤ (1 / 50 : ℝ) * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
      exact norm_le_zero_iff.mp (by linarith only [h4])
    have hgerm : F ∘ w_map =ᶠ[𝓝 ξ] id := by
      filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
      exact hw_F ξ' hξ'
    exact contDiffAt_of_comp_immersion hF_sm hF_inj (hw_contAt ξ hξ)
      (contDiffAt_id.congr_of_eventuallyEq hgerm)
  have hsurj : ∀ w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1),
      ∃ ξ ∈ Ω_h, w_map ξ = w := by
    intro w hw
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
    have hw_full : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
      ⟨(Real.log_lt_log hρ₁ (by linarith only [hρ₁])).trans hw.1,
       hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hρ₂_pos])),
       by linarith only [hw.2.2.1, Real.pi_pos],
       by have h2 : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hw.2.2.2
          linarith only [h2, Real.pi_pos]⟩
    set ξ : ℂ := w + (θ₀ : ℂ) * I + h w
    have hhw : ‖h w‖ ≤ 10 * η := hh_norm w hw_full
    have hre_h := abs_le.mp ((abs_re_le_norm (h w)).trans hhw)
    have him_h := abs_le.mp ((abs_im_le_norm (h w)).trans hhw)
    have hlog_lo : Real.log (25 / 24 : ℝ) + 1 / 25 ≤ Real.log (11 / 10 : ℝ) := by
      have hdiv : Real.log (11 / 10 : ℝ) - Real.log (25 / 24 : ℝ) = Real.log (132 / 125 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 132)
      have h3 : Real.log (132 / 125 : ℝ) = -Real.log (125 / 132 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith only [hdiv, h2, h3]
    have hlog_hi : Real.log (9 / 10 : ℝ) + 1 / 25 ≤ Real.log (24 / 25 : ℝ) := by
      have hdiv : Real.log (24 / 25 : ℝ) - Real.log (9 / 10 : ℝ) = Real.log (16 / 15 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
      have h3 : Real.log (16 / 15 : ℝ) = -Real.log (15 / 16 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith only [hdiv, h2, h3]
    have hξ_mem : ξ ∈ Ω_h := by
      have hξre : ξ.re = w.re + (h w).re := by simp [ξ]
      have hξim : ξ.im = w.im + θ₀ + (h w).im := by simp [ξ]
      have h1 : Real.log ((11 / 10 : ℝ) * ρ₁) = Real.log (11 / 10 : ℝ) + Real.log ρ₁ :=
        Real.log_mul (by norm_num) hρ₁.ne'
      have h2 : Real.log ((25 / 24 : ℝ) * ρ₁) = Real.log (25 / 24 : ℝ) + Real.log ρ₁ :=
        Real.log_mul (by norm_num) hρ₁.ne'
      have h3 : Real.log ((9 / 10 : ℝ) * ρ₂) = Real.log (9 / 10 : ℝ) + Real.log ρ₂ :=
        Real.log_mul (by norm_num) hρ₂_pos.ne'
      have h4 : Real.log ((24 / 25 : ℝ) * ρ₂) = Real.log (24 / 25 : ℝ) + Real.log ρ₂ :=
        Real.log_mul (by norm_num) hρ₂_pos.ne'
      have hw_hi : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hw.2.2.2
      refine ⟨by rw [hξre, h2]; linarith only [hw.1, h1, hlog_lo, hre_h.1, hη],
        by rw [hξre, h4]; linarith only [hw.2.1, h3, hlog_hi, hre_h.2, hη],
        by rw [hξim]; linarith only [hw.2.2.1, him_h.1, hη, Real.pi_gt_three],
        by rw [hξim]; linarith only [hw_hi, him_h.2, hη, Real.pi_gt_three]⟩
    refine ⟨ξ, hξ_mem, hw_unique ξ hξ_mem w ?_ rfl⟩
    rw [mem_closedBall, dist_eq_norm, show w - (ξ - (θ₀ : ℂ) * I) = -h w by dsimp only [ξ]; ring, norm_neg]
    exact hhw.trans (by linarith only [hη])
  exact ⟨w_map, hw_mem, hw_F, hw_close, hw_sm, hsurj⟩

private theorem r8x_regraph_tight_pos_det
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hdet : 0 < (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).re)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂) (hN : 6 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 8 * Real.exp w.re) :
    Nonempty (ThinSlabTightHorizData mg) := by
  set a₀ := spatialGraphProjection 0 1 (T.symm ![1, 0, 0])
  set a₁ := spatialGraphProjection 0 1 (T.symm ![0, 1, 0])
  set b := spatialGraphProjection 0 1 (T.symm ![0, 0, 1])
  let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight a₀ + Complex.imCLM.smulRight a₁
  obtain ⟨e₀, θ₀, L, he₀_norm, he₀_exp, hb_norm, hA_eq, hL_bound⟩ :=
    thin_slab_horizontal_block_deviation mg.orthogonal (by norm_num : (0 : ℝ) ≤ 1 / 2000)
      (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 1000) htilt hdet
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  set b' : ℂ := e₀⁻¹ * b
  have hb'_norm : ‖b'‖ ≤ 1 / 2000 := by
    rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]; exact hb_norm
  -- Halve `u` and double `b'` to apply `thin_slab_log_perturbation_bounds` at `η = 1 / 1000`!
  let u_half : ℂ → ℝ := fun w => (1 / 2 : ℝ) * u w
  set b'_dbl : ℂ := (2 : ℂ) * b'
  have hb'_dbl : ‖b'_dbl‖ ≤ 1 / 1000 := by
    dsimp only [b'_dbl]; rw [norm_mul, Complex.norm_ofNat]; linarith only [hb'_norm]
  have hL_bound' : ∀ z : ℂ, ‖L z‖ ≤ 6 * (1 / 1000 : ℝ) ^ 2 * ‖z‖ := fun z =>
    (hL_bound z).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg z))
  have hu_half_sm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ u_half w := fun w hw =>
    contDiffAt_const.mul (mg.smooth w hw)
  have hu_half_grad : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      fderiv ℝ u_half w 1 ^ 2 + fderiv ℝ u_half w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := by
    intro w hw
    have hdu := (mg.smooth w hw).differentiableAt (by simp)
    have hfd : fderiv ℝ u_half w = (1 / 2 : ℝ) • fderiv ℝ u w :=
      (hdu.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
    rw [hfd, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have hgr := mg.gradient w hw
    nlinarith only [hgr, sq_nonneg (fderiv ℝ u w 1), sq_nonneg (fderiv ℝ u w I)]
  have hu_half_ht : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u_half w| ≤ 4 * Real.exp w.re := by
    intro w hw
    dsimp only [u_half]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hheight w hw]
  have hpert := thin_slab_log_perturbation_bounds (u := u_half) (L := L) (b' := b'_dbl)
    hε0 hε (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl hL_bound' hb'_dbl
    hu_half_sm hu_half_grad hu_half_ht
  let E : ℂ → ℂ := fun w => (L (exp w) + (u w : ℂ) * b') * exp (-w)
  let h : ℂ → ℂ := fun w => Complex.log (1 + E w)
  have hE_eq : ∀ w : ℂ, (L (exp w) + (u_half w : ℂ) * b'_dbl) * exp (-w) = E w := fun w => by
    dsimp only [E, u_half, b'_dbl]; push_cast; ring
  have hpert_E : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      ‖E w‖ ≤ 5 * (1 / 1000 : ℝ) ∧ ‖h w‖ ≤ 10 * (1 / 1000 : ℝ) ∧ ContDiffAt ℝ ∞ h w ∧ ‖fderiv ℝ h w‖ ≤ 1 / 50 := by
    intro w hw
    have hp := hpert w hw
    have hE_fun : (fun z => (L (exp z) + (u_half z : ℂ) * b'_dbl) * exp (-z)) = E := funext hE_eq
    have hfun : (fun z => Complex.log (1 + E z)) = h := rfl
    rw [hE_fun, hfun] at hp
    exact hp
  obtain ⟨w_map, hw_mem, hw_F, hw_close, hw_sm, hsurj⟩ :=
    r8x_log_contraction_inverse_tight (h := h) (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl hρ₁ hρ₁₂ (by omega)
      (fun w hw => (hpert_E w hw).2.1) (fun w hw => (hpert_E w hw).2.2.1) (fun w hw => (hpert_E w hw).2.2.2)
  let Ω_h : Set ℂ := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
    α + θ₀ + 1 / 10 < ξ.im ∧ ξ.im < α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10}
  have hproj_exp (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
      spatialGraphProjection 0 1 (Y (Ψ w) - Y y) = exp (w + (θ₀ : ℂ) * I + h w) := by
    have hgr := congrArg T.symm (mg.graph w hw)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
    have hdecomp : logarithmicGraph u w =
        (exp w).re • ![1, 0, 0] + (exp w).im • ![0, 1, 0] + u w • ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [logarithmicGraph]
    have hproj_eq : spatialGraphProjection 0 1 (Y (Ψ w) - Y y) = A (exp w) + (u w : ℂ) * b := by
      rw [hgr, hdecomp]
      simp only [map_add, map_smul, A, a₀, a₁, b, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
    have hE := (hpert_E w hw).1
    have hslit : 1 + E w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith only [hE])
    rw [hproj_eq, hA_eq (exp w)]
    have h1 : e₀ * (exp w + L (exp w)) + (u w : ℂ) * b = e₀ * (exp w * (1 + E w)) := by
      have hb_eq : (u w : ℂ) * b = e₀ * ((u w : ℂ) * b') := by dsimp only [b']; field_simp [he₀_ne]
      rw [hb_eq, ← mul_add]; congr 1
      dsimp only [E]
      have hexp_mul : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc exp w + L (exp w) + (u w : ℂ) * b'
          = exp w * 1 + (L (exp w) + (u w : ℂ) * b') * (exp (-w) * exp w) := by rw [mul_one, mul_comm (exp (-w)), hexp_mul, mul_one]; ring
        _ = exp w * (1 + (L (exp w) + (u w : ℂ) * b') * exp (-w)) := by ring
    rw [h1, ← he₀_exp, ← Complex.exp_log (Complex.slitPlane_ne_zero hslit), ← exp_add, ← exp_add]
    congr 1; ring
  let u_h : ℂ → ℝ := fun ξ => (Y (Ψ (w_map ξ)) - Y y) 2
  have hY2_eq : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      (Y (Ψ w) - Y y) 2 = (exp w).re * (T ![0, 0, 1] 0) + (exp w).im * (T ![0, 0, 1] 1) + u w * (T ![0, 0, 1] 2) := by
    intro w hw
    have hdot : (Y (Ψ w) - Y y) ⬝ᵥ ![0, 0, 1] = T (Y (Ψ w) - Y y) ⬝ᵥ T ![0, 0, 1] := (mg.orthogonal _ _).symm
    rw [mg.graph w hw] at hdot
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      mul_one, zero_add] at hdot
    exact hdot
  have hΩ_open : IsOpen Ω_h :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hN4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 4 ≤ N)
  refine ⟨{
    α_lo := α + θ₀ + 1 / 10
    α_hi := α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10
    w_map := w_map
    u_h := u_h
    span_eq := by ring
    mapsTo_w := hw_mem
    cont_Φ := mg.continuous.comp (fun ξ hξ => (hw_sm ξ hξ).continuousAt.continuousWithinAt) hw_mem
    smooth_u := fun ξ hξ => by
      have hexp_sm : ContDiffAt ℝ ∞ Complex.exp (w_map ξ) :=
        ((analyticAt_id (𝕜 := ℂ) (z := w_map ξ)).cexp).contDiffAt.restrict_scalars ℝ
      have hsm_w : ContDiffAt ℝ ∞ (fun w : ℂ =>
          (exp w).re * (T ![0, 0, 1] 0) + (exp w).im * (T ![0, 0, 1] 1) + u w * (T ![0, 0, 1] 2)) (w_map ξ) :=
        (((Complex.reCLM.contDiff.contDiffAt.comp _ hexp_sm).mul contDiffAt_const).add
          ((Complex.imCLM.contDiff.contDiffAt.comp _ hexp_sm).mul contDiffAt_const)).add
            ((mg.smooth _ (hw_mem hξ)).mul contDiffAt_const)
      have hcomp := hsm_w.comp ξ (hw_sm ξ hξ)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
      exact hY2_eq (w_map ξ') (hw_mem hξ')
    graph_h := fun ξ hξ => by
      have hp := hproj_exp (w_map ξ) (hw_mem hξ)
      rw [hw_F ξ hξ] at hp
      ext j; fin_cases j
      · simpa [logarithmicGraph, spatialGraphProjection] using congrArg Complex.re hp
      · simpa [logarithmicGraph, spatialGraphProjection] using congrArg Complex.im hp
      · rfl
    re_close := fun ξ hξ => by
      have h1 := (abs_re_le_norm _).trans (hw_close ξ hξ)
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero] at h1
      linarith only [h1]
    w_map_inner4 := fun ξ hξ hlo hhi => by
      have h1 := (abs_im_le_norm _).trans (hw_close ξ hξ)
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at h1
      have h1' := abs_le.mp h1
      have hw := hw_mem hξ
      exact ⟨hw.1, hw.2.1, by linarith only [h1'.1, hlo],
        by rw [hN4]; linarith only [h1'.2, hhi]⟩
    surj_inner := hsurj
    surj_inner2 := fun w hre1 hre2 him1 him2 => by
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
      have hw : w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1) :=
        ⟨hre1, hre2, by linarith only [him1, Real.pi_pos], by rw [hN1]; linarith only [him2, Real.pi_pos]⟩
      obtain ⟨ξ, hξ, hEq⟩ := hsurj w hw
      have h1 := (abs_im_le_norm _).trans (hw_close ξ hξ)
      rw [hEq] at h1
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at h1
      have h1' := abs_le.mp h1
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      exact ⟨ξ, ⟨hξ.1, hξ.2.1, by linarith only [h1'.2, him1, hpi],
        by linarith only [h1'.1, him2, hpi]⟩, hEq⟩
  }⟩

/-- Tight horizontal re-graphing under `|u w| ≤ 8 * exp w.re` and `htilt ≤ 1 / 2000`. -/
theorem thinSlab_regraph_horizontal_tight_8x
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂) (hN : 6 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 8 * Real.exp w.re) :
    Nonempty (ThinSlabTightHorizData mg) := by
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set c₀ : Fin 3 → ℝ := T.symm ![1, 0, 0] with hc₀_def
  set c₁ : Fin 3 → ℝ := T.symm ![0, 1, 0] with hc₁_def
  set a₀ : ℂ := spatialGraphProjection 0 1 c₀
  set a₁ : ℂ := spatialGraphProjection 0 1 c₁
  set detA : ℝ := a₀.re * a₁.im - a₀.im * a₁.re
  have hdet_ne : detA ≠ 0 := by
    have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2; rwa [Real.sq_sqrt (by positivity)] at this
    have hc02 : c₀ 2 = v 0 := by
      have h1 : c₀ 2 = c₀ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₀_def, orthogonal_symm_dot_right mg.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hc12 : c₁ 2 = v 1 := by
      have h1 : c₁ 2 = c₁ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₁_def, orthogonal_symm_dot_right mg.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hR := orthogonal_symm mg.orthogonal
    have h00 := hR ![1, 0, 0] ![1, 0, 0]; have h11 := hR ![0, 1, 0] ![0, 1, 0]; have h01 := hR ![1, 0, 0] ![0, 1, 0]
    rw [← hc₀_def] at h00 h01; rw [← hc₁_def] at h11 h01
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc02, hc12] at h00 h11 h01
    have hsq : detA ^ 2 = 1 - (v 0 ^ 2 + v 1 ^ 2) := by
      change (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 = _
      have hlag : (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 =
          (c₀ 0 ^ 2 + c₀ 1 ^ 2) * (c₁ 0 ^ 2 + c₁ 1 ^ 2) - (c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1) ^ 2 := by ring
      have s0 : c₀ 0 ^ 2 + c₀ 1 ^ 2 = 1 - v 0 ^ 2 := by nlinarith only [h00]
      have s1 : c₁ 0 ^ 2 + c₁ 1 ^ 2 = 1 - v 1 ^ 2 := by nlinarith only [h11]
      have s01 : c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1 = -v 0 * v 1 := by linarith only [h01]
      rw [hlag, s0, s1, s01]; ring
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; nlinarith only [hsq, hsin_sq]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have mg' := almostFlatMultigraph_conj_reflect mg
    have htilt' : Real.sqrt (((T.trans utsHorizontalReflect) ![0, 0, 1] 0) ^ 2 +
        ((T.trans utsHorizontalReflect) ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
      simpa only [ContinuousLinearEquiv.trans_apply, utsHorizontalReflect_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, neg_sq] using htilt
    have hdet' : 0 < (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).re := by
      have hc0' : (T.trans utsHorizontalReflect).symm ![1, 0, 0] = c₀ := by
        change T.symm (utsHorizontalReflect.symm ![1, 0, 0]) = c₀
        have : utsHorizontalReflect.symm ![1, 0, 0] = ![1, 0, 0] := by ext j; fin_cases j <;> simp [utsHorizontalReflect]
        rw [this]
      have hc1' : (T.trans utsHorizontalReflect).symm ![0, 1, 0] = -c₁ := by
        change T.symm (utsHorizontalReflect.symm ![0, 1, 0]) = -c₁
        have : utsHorizontalReflect.symm ![0, 1, 0] = -![0, 1, 0] := by ext j; fin_cases j <;> simp [utsHorizontalReflect]
        rw [this, map_neg]
      rw [hc0', hc1']
      change a₀.re * (-a₁.im) - a₀.im * (-a₁.re) > 0
      linarith only [hneg]
    have hheight' : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (-(α + 2 * Real.pi * (N : ℝ))) N,
        |u ((starRingEnd ℂ) w)| ≤ 8 * Real.exp w.re := by
      intro w hw
      have hconj : (starRingEnd ℂ) w ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
        ⟨by simpa using hw.1, by simpa using hw.2.1,
         by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
      simpa using hheight _ hconj
    obtain ⟨th'⟩ := r8x_regraph_tight_pos_det mg' hε0 hε htilt' hdet' hρ₁ hρ₁₂ hN hheight'
    have hN4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 4 ≤ N)
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
    refine ⟨{
      α_lo := th'.α_lo
      α_hi := th'.α_hi
      w_map := fun ξ => (starRingEnd ℂ) (th'.w_map ξ)
      u_h := th'.u_h
      span_eq := th'.span_eq
      mapsTo_w := fun ξ hξ => by
        have hw := th'.mapsTo_w hξ
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
      cont_Φ := th'.cont_Φ
      smooth_u := th'.smooth_u
      graph_h := th'.graph_h
      re_close := fun ξ hξ => by simpa using th'.re_close ξ hξ
      w_map_inner4 := fun ξ hξ hlo hhi => by
        have hw := th'.w_map_inner4 ξ hξ hlo hhi
        have him2 : (th'.w_map ξ).im < -(α + 2 * Real.pi * (N : ℝ)) + 4 * Real.pi + 2 * Real.pi * ((N : ℝ) - 4) := by
          simpa [hN4] using hw.2.2.2
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; linarith only [him2],
          by simp only [conj_im]; rw [hN4]; linarith only [hw.2.2.1]⟩
      surj_inner := fun w hw => by
        have hw_im2 : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hN1] using hw.2.2.2
        have hwc : (starRingEnd ℂ) w ∈
            almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (-(α + 2 * Real.pi * (N : ℝ)) + Real.pi) (N - 1) :=
          ⟨by simpa using hw.1, by simpa using hw.2.1,
           by simp only [conj_im]; linarith only [hw_im2],
           by simp only [conj_im]; rw [hN1]; linarith only [hw.2.2.1]⟩
        obtain ⟨ξ, hξ, hEq⟩ := th'.surj_inner ((starRingEnd ℂ) w) hwc
        exact ⟨ξ, hξ, by simp [hEq]⟩
      surj_inner2 := fun w hre1 hre2 him1 him2 => by
        obtain ⟨ξ, hξ, hEq⟩ := th'.surj_inner2 ((starRingEnd ℂ) w)
          (by simpa using hre1) (by simpa using hre2)
          (by simp only [conj_im]; linarith only [him2])
          (by simp only [conj_im]; linarith only [him1])
        exact ⟨ξ, hξ, by simp [hEq]⟩
    }⟩
  · exact r8x_regraph_tight_pos_det mg hε0 hε htilt hpos hρ₁ hρ₁₂ hN hheight

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_regraph_horizontal_tight_8x
