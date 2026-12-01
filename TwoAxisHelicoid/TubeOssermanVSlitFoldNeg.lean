import TwoAxisHelicoid.TubeOssermanVSlitFoldPos

/-!
# Fold factorization for negative-angle tame double-point arcs

Proves Case 1b (`vslit_exch_fold_nonconst_neg`): when `vslitRotTheta θ t₂ s₀ < 0`
at some `s₀ ∈ (0, t₂)`, the exchange competitor `vslitExchV` admits a bi-Lipschitz
fold chart in open Quadrant 2 around `τ₂ s₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

section FoldCasesNeg

/-- **Case 1b (`θt s₀ < 0`):** fold chart in open Quadrant 2 around `τ₂ s₀`. -/
theorem vslit_exch_fold_nonconst_neg {M : Type*} {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    {t₁ t₂ r_surg : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {wrot : ℂ} {ρ R α : ℝ}
    {u : ℂ → M}
    (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂)
    (tame : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R)
    (doubleU : ∀ s ∈ Icc 0 t₁, u (γ s) = u (γ' s))
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (hwexp : exp ((α : ℂ) * I) = wrot)
    (ht₂ : 0 < t₂) (ht₂le : t₂ ≤ t₁) (_hr_surg : 0 < r_surg)
    (hr_ρ : r_surg < ρ) (hr_R : 3 * t₂ < R) (hr_ball : 6 * t₂ < r_surg)
    (hζ_R : ∀ z ∈ closedBall z₀ r_surg, ζ z ∈ closedBall (0 : ℂ) R)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |vslitRotTheta θ t₂ s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 t₂) (hθneg : vslitRotTheta θ t₂ s₀ < 0) :
    ∃ (p : ℂ) (ρ₀ : ℝ) (ψf φf : ℂ → ℂ) (Kψ : ℝ≥0),
      0 < ρ₀ ∧ 0 < Kψ ∧
      closedBall p ρ₀ ⊆ ball z₀ r_surg ∧
      (LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
        (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧
        ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀) ∧
      ∀ z ∈ closedBall p ρ₀,
        vslitExchV u ζ ψ θ wrot α t₂ R z =
          if 0 ≤ (ψf z).im then u (τ₁ (s₀ + ψf z)) else u (τ₂ (s₀ + ψf z)) := by
  obtain ⟨rot, hrot_def⟩ : ∃ c : ℂ, c = vslitExchRot θ t₂ := ⟨_, rfl⟩
  obtain ⟨rotInv, hrotInv_def⟩ : ∃ c : ℂ, c = vslitExchRotInv θ t₂ := ⟨_, rfl⟩
  obtain ⟨θt, hθt_def⟩ : ∃ f : ℝ → ℝ, f = vslitRotTheta θ t₂ := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀_def⟩ : ∃ f : ℂ → M, f = vslitExchU0 u ψ θ t₂ R := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ f : ℂ → ℂ, f = vslitExchF ζ θ α t₂ := ⟨_, rfl⟩
  have hrot_mul : rot * rotInv = 1 := by
    rw [hrot_def, hrotInv_def, vslitExchRot, vslitExchRotInv, ← Complex.exp_add]; simp
  have hrotInv_mul : rotInv * rot = 1 := by rw [mul_comm, hrot_mul]
  have hrotn : ‖rot‖ = 1 := by
    rw [hrot_def, vslitExchRot, show -((θ t₂ : ℝ) : ℂ) * I = ((-θ t₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hrotInvn : ‖rotInv‖ = 1 := by
    rw [hrotInv_def, vslitExchRotInv]; exact Complex.norm_exp_ofReal_mul_I (θ t₂)
  have hwn : ‖wrot‖ = 1 := by rw [← hwexp, Complex.norm_exp_ofReal_mul_I]
  have hwrot0 : wrot ≠ 0 := by intro h; rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwinvn : ‖wrot⁻¹‖ = 1 := by rw [norm_inv, hwn, inv_one]
  have hF_apply : ∀ z, F z = vslitRotScaleInv α t₂ (rot * ζ z) := fun z => by
    rw [hF_def, vslitExchF, ← hrot_def]
  obtain ⟨Ks, hKs⟩ := vslit_rot_scale_lipschitz hα0 hα2 ht₂
  obtain ⟨Ki, hKi⟩ := vslit_rot_scaleInv_lipschitz hα0 hα2 ht₂
  obtain ⟨qInv, hqInv_spec, hqInv_left, hqInv_lip⟩ := vslit_exch_quarter_inv
  -- Target point `w₀` in open Quadrant 2 ∩ `ball 0 1`
  obtain ⟨lam₀, hlam₀⟩ : ∃ c : ℂ, c = wrot * ((s₀ : ℂ) * exp (((θt s₀ : ℝ) : ℂ) * I)) := ⟨_, rfl⟩
  have hθneg' : θt s₀ < 0 := by rw [hθt_def]; exact hθneg
  have hθ₀_gt : -(α / 4) < θt s₀ := by
    have h1 := (hsmall s₀ hs₀.1.le).trans_le (min_le_left _ _)
    rw [← hθt_def] at h1
    exact (abs_lt.mp h1).1
  obtain ⟨β₀, hβ₀⟩ : ∃ x : ℝ, x = Real.pi + Real.pi / α * θt s₀ := ⟨_, rfl⟩
  have hβ₀_gt : 3 * Real.pi / 4 < β₀ := by
    rw [hβ₀]
    have h1 := mul_lt_mul_of_pos_left hθ₀_gt (div_pos Real.pi_pos hα0)
    rw [mul_neg, vslit_rot_div_mul_div_four hα0.ne'] at h1
    linarith only [h1]
  have hβ₀_lt : β₀ < Real.pi := by
    rw [hβ₀]
    have h1 := mul_neg_of_pos_of_neg (div_pos Real.pi_pos hα0) hθneg'
    linarith only [h1]
  obtain ⟨w₀, hw₀⟩ : ∃ c : ℂ, c = ((s₀ / t₂ : ℝ) : ℂ) * exp ((β₀ : ℂ) * I) := ⟨_, rfl⟩
  have hw₀_re : w₀.re < 0 := by
    rw [hw₀, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos β₀ < 0 := by
      have h1 : 0 < Real.cos (Real.pi - β₀) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ₀_lt, Real.pi_pos], by linarith only [hβ₀_gt, Real.pi_pos]⟩
      rw [Real.cos_pi_sub] at h1; linarith only [h1]
    exact mul_neg_of_pos_of_neg (div_pos hs₀.1 ht₂) hcos
  have hw₀_im : 0 < w₀.im := by
    rw [hw₀, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (div_pos hs₀.1 ht₂)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hβ₀_gt, Real.pi_pos]) hβ₀_lt)
  have hw₀_norm : ‖w₀‖ = s₀ / t₂ := by
    rw [hw₀, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs₀.1.le ht₂.le)]
  have hw₀_lt1 : ‖w₀‖ < 1 := by rw [hw₀_norm, div_lt_one ht₂]; exact hs₀.2
  have hw₀_scale : vslitRotScale α t₂ w₀ = lam₀ := by
    have harg : Complex.arg w₀ = β₀ := by
      rw [hw₀]
      exact vslit_chart_arg_of_polar (div_pos hs₀.1 ht₂) (by linarith only [hβ₀_gt, Real.pi_pos]) hβ₀_lt.le
    rw [vslitRotScale, vslit_chart_sector_upper α hw₀_im.le, hw₀_norm, harg, hβ₀,
      vslit_rot_div_mul_pi_add hα0.ne', hlam₀,
      show ((α + θt s₀ : ℝ) : ℂ) * I = (α : ℂ) * I + (θt s₀ : ℂ) * I by push_cast; ring,
      Complex.exp_add, hwexp]
    have htC : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂.ne'
    push_cast; field_simp [htC]
  -- Preimage `sstar` in open Quadrant 2 of `w₀` under `tubeVSlitBranch (-conj)`
  let q2 : ℂ → ℂ := fun z => -conj z
  have hq2_invol : ∀ z, q2 (q2 z) = z := tube_vslit_invol_negConj
  have hq2_re : ∀ z, (q2 z).re = -z.re := fun z => by simp [q2]
  have hq2_im : ∀ z, (q2 z).im = z.im := fun z => by simp [q2]
  obtain ⟨sstar, hsstar⟩ : ∃ c : ℂ, c = q2 (qInv (q2 w₀)) := ⟨_, rfl⟩
  have hqw₀_re : 0 < (q2 w₀).re := by rw [hq2_re]; linarith only [hw₀_re]
  have hqw₀_im : 0 < (q2 w₀).im := by rw [hq2_im]; exact hw₀_im
  obtain ⟨ht_re, ht_im, ht_eq⟩ := hqInv_spec (q2 w₀) hqw₀_re hqw₀_im
  have hsstar_re : sstar.re < 0 := by rw [hsstar, hq2_re]; linarith only [ht_re]
  have hsstar_im : 0 < sstar.im := by rw [hsstar, hq2_im]; exact ht_im
  have hsstar_eq : tubeVSlitBranch q2 sstar = w₀ := by
    rw [tubeVSlitBranch, hsstar, hq2_invol, ht_eq, hq2_invol]
  have hsstar_lt3 : ‖sstar‖ < 3 := by
    have hnorm : ‖sstar‖ = ‖qInv (q2 w₀)‖ := by rw [hsstar]; simp [q2]
    rw [hnorm]
    by_contra hge
    have hfix := tube_vslit_quarter_of_three_le ⟨ht_re.le, ht_im.le⟩ (not_lt.mp hge)
    rw [ht_eq] at hfix
    have hnq : ‖q2 w₀‖ = ‖w₀‖ := by simp [q2]
    linarith only [congrArg norm hfix, not_lt.mp hge, hw₀_lt1, hnq]
  -- Base point `p ∈ ball z₀ r_surg`
  obtain ⟨p, hp⟩ : ∃ c : ℂ, c = ψ (rotInv * vslitRotScale α t₂ sstar) := ⟨_, rfl⟩
  have hp_lam_norm : ‖rotInv * vslitRotScale α t₂ sstar‖ < 3 * t₂ := by
    rw [norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hsstar_lt3]
  have hp_lam_R : rotInv * vslitRotScale α t₂ sstar ∈ closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (hp_lam_norm.le.trans hr_R.le)
  have hp_ball : p ∈ ball z₀ r_surg := by
    rw [mem_ball, dist_eq_norm, hp]
    exact (tame.inverseNear _ hp_lam_R).trans_lt (by linarith only [hp_lam_norm, hr_ball])
  have hFp : F p = sstar := by
    rw [hF_apply, hp, tame.inverseRight _ hp_lam_R, ← mul_assoc, hrot_mul, one_mul,
      vslit_rot_scale_left_inv hα0 hα2 ht₂]
  -- Local inverse of `τ₂` at `s₀`
  have hs₀_real : ((s₀ : ℂ)).re = s₀ := Complex.ofReal_re s₀
  have hτ₂_sm := datum.chart_smooth (s₀ : ℂ) (by rw [hs₀_real]; exact hs₀.1)
    (by rw [hs₀_real]; exact hs₀.2.trans_le ht₂le)
  obtain ⟨τ₂Inv, δ₁, δ₂, Kτ, hδ₁, hδ₂, hτInv_at, hτ₂_lip, hτInv_lip, hτInv_left, hτInv_right⟩ :=
    vslit_exch_local_bilipschitz_of_contDiffAt hτ₂_sm.2.1 hτ₂_sm.2.2.2
  have hτ₂_s₀ : τ₂ (s₀ : ℂ) = ψ (rotInv * lam₀) := by
    rw [(datum.chart_real s₀).2, tame.arc' s₀, branchPolar, hlam₀]
    congr 1
    rw [hθt_def, vslit_rot_theta_of_le θ hs₀.2.le]
    have hexp : rotInv * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I) = exp ((θ s₀ : ℂ) * I) := by
      rw [hrotInv_def, vslitExchRotInv, ← Complex.exp_add]; congr 1; push_cast; ring
    calc wrot * ((s₀ : ℂ) * exp ((θ s₀ : ℂ) * I))
        = wrot * ((s₀ : ℂ) * (rotInv * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I))) := by rw [hexp]
      _ = rotInv * (wrot * ((s₀ : ℂ) * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I))) := by ring
  -- Local chart `ψ₀` and inverse `φ₀`
  obtain ⟨Qmap, hQmap_def⟩ : ∃ f : ℂ → ℂ,
      f = fun z => ψ (rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F z))) := ⟨_, rfl⟩
  obtain ⟨ψ₀, hψ₀_def⟩ : ∃ f : ℂ → ℂ, f = fun z => τ₂Inv (Qmap z) - (s₀ : ℂ) := ⟨_, rfl⟩
  obtain ⟨φ₀, hφ₀_def⟩ : ∃ f : ℂ → ℂ, f = fun y =>
      ψ (rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + y))))))) := ⟨_, rfl⟩
  have hQp : Qmap p = τ₂ (s₀ : ℂ) := by
    rw [hQmap_def]; dsimp only; rw [hFp, hsstar_eq, hw₀_scale, hτ₂_s₀]
  have hψ₀p : ψ₀ p = 0 := by rw [hψ₀_def]; dsimp only; rw [hQp, hτInv_at, sub_self]
  have hφ₀0 : φ₀ 0 = p := by
    rw [hφ₀_def]; dsimp only
    rw [add_zero, hF_apply, hτ₂_s₀]
    have hlamR : rotInv * lam₀ ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, hlam₀, norm_mul, hwn, one_mul,
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs₀.1.le]
      linarith only [hs₀.2, ht₂, hr_R]
    rw [tame.inverseRight _ hlamR, ← mul_assoc, hrot_mul, one_mul, ← hw₀_scale,
      vslit_rot_scale_left_inv hα0 hα2 ht₂, ← hsstar, ← hp]
  -- Radii and Lipschitz bounds
  have hdist_p : 0 < r_surg - dist p z₀ := sub_pos.mpr (mem_ball.mp hp_ball)
  obtain ⟨η_s, hη_s_def⟩ : ∃ x : ℝ, x = min (-sstar.re) (min sstar.im (3 - ‖sstar‖)) / 2 := ⟨_, rfl⟩
  have hη_s : 0 < η_s := by
    rw [hη_s_def]; exact half_pos (lt_min (neg_pos.mpr hsstar_re)
      (lt_min hsstar_im (sub_pos.mpr hsstar_lt3)))
  have hη_re : η_s < -sstar.re := by
    have h1 : η_s ≤ -sstar.re / 2 := by
      rw [hη_s_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [h1, hsstar_re]
  have hη_im : η_s < sstar.im := by
    have h1 : η_s ≤ sstar.im / 2 := by
      rw [hη_s_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith only [h1, hsstar_im]
  have hη_3 : η_s < 3 - ‖sstar‖ := by
    have h1 : η_s ≤ (3 - ‖sstar‖) / 2 := by
      rw [hη_s_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith only [h1, hsstar_lt3]
  obtain ⟨η_w, hη_w_def⟩ : ∃ x : ℝ, x = min (-w₀.re) (min w₀.im (1 - ‖w₀‖)) / 2 := ⟨_, rfl⟩
  have hη_w : 0 < η_w := by
    rw [hη_w_def]; exact half_pos (lt_min (neg_pos.mpr hw₀_re)
      (lt_min hw₀_im (sub_pos.mpr hw₀_lt1)))
  have hηw_re : η_w < -w₀.re := by
    have h1 : η_w ≤ -w₀.re / 2 := by
      rw [hη_w_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [h1, hw₀_re]
  have hηw_im : η_w < w₀.im := by
    have h1 : η_w ≤ w₀.im / 2 := by
      rw [hη_w_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith only [h1, hw₀_im]
  have hηw_1 : η_w < 1 - ‖w₀‖ := by
    have h1 : η_w ≤ (1 - ‖w₀‖) / 2 := by
      rw [hη_w_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith only [h1, hw₀_lt1]
  obtain ⟨KF, hKF_def⟩ : ∃ K : ℝ≥0, K = Ki * (3 / 2 : ℝ≥0) := ⟨_, rfl⟩
  have hF_lip : LipschitzOnWith KF F (closedBall z₀ r_surg) := by
    rw [hKF_def]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have haρ : a ∈ ball z₀ ρ := (closedBall_subset_ball hr_ρ) ha
    have hbρ : b ∈ ball z₀ ρ := (closedBall_subset_ball hr_ρ) hb
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, hF_apply, hF_apply]
    have h1 := hKi.dist_le_mul (rot * ζ a) (rot * ζ b)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hrotn, one_mul] at h1
    have h2 := (tame.root_dist haρ hbρ).1
    have h32 : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
    rw [h32, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Ki.coe_nonneg)
  obtain ⟨ρ₁, hρ₁_def⟩ : ∃ r : ℝ, r = min ((r_surg - dist p z₀) / 2)
    (min (η_s / ((KF : ℝ) + 1))
      (min (η_w / (3 * ((KF : ℝ) + 1)))
        (min (δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1))
          (min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) /
            ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1))))) := ⟨_, rfl⟩
  have hρ₁ : 0 < ρ₁ := by
    rw [hρ₁_def]
    exact lt_min (half_pos hdist_p) (lt_min (div_pos hη_s (by positivity))
      (lt_min (div_pos hη_w (by positivity))
        (lt_min (div_pos hδ₂ (by positivity))
          (div_pos (lt_min (half_pos hs₀.1) (lt_min (half_pos (sub_pos.mpr hs₀.2))
            (lt_min (half_pos (neg_pos.mpr hθneg')) (by positivity)))) (by positivity)))))
  have hρ₁_1 : ρ₁ ≤ (r_surg - dist p z₀) / 2 := by rw [hρ₁_def]; exact min_le_left _ _
  have hρ₁_2 : ρ₁ ≤ η_s / ((KF : ℝ) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁_3 : ρ₁ ≤ η_w / (3 * ((KF : ℝ) + 1)) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₁_4 : ρ₁ ≤ δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ₁_5 : ρ₁ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) /
      ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub_surg : closedBall p ρ₁ ⊆ ball z₀ r_surg := by
    intro z hz
    rw [mem_ball]
    have h1 : dist z p ≤ (r_surg - dist p z₀) / 2 := (mem_closedBall.mp hz).trans hρ₁_1
    linarith only [h1, hdist_p, dist_triangle z p z₀]
  have hF_near : ∀ z ∈ closedBall p ρ₁,
      ‖F z - sstar‖ ≤ η_s ∧ (F z).re < 0 ∧ 0 < (F z).im ∧ ‖F z‖ < 3 := by
    intro z hz
    have hd := hF_lip.dist_le_mul z (ball_subset_closedBall (hsub_surg hz))
      p (ball_subset_closedBall hp_ball)
    rw [hFp, dist_eq_norm, dist_eq_norm] at hd
    have hzρ : ‖z - p‖ ≤ η_s / ((KF : ℝ) + 1) := (mem_closedBall_iff_norm.mp hz).trans hρ₁_2
    have hle : ‖F z - sstar‖ ≤ η_s := by
      have h1 : (KF : ℝ) * (η_s / ((KF : ℝ) + 1)) ≤ η_s := by
        calc (KF : ℝ) * (η_s / ((KF : ℝ) + 1))
            ≤ ((KF : ℝ) + 1) * (η_s / ((KF : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
          _ = η_s := mul_div_cancel₀ _ (by positivity)
      exact hd.trans ((mul_le_mul_of_nonneg_left hzρ KF.coe_nonneg).trans h1)
    have hre_d := Complex.abs_re_le_norm (F z - sstar)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (F z - sstar)
    rw [Complex.sub_im] at him_d
    have hn_d := norm_sub_norm_le (F z) sstar
    refine ⟨hle, by linarith only [(abs_le.mp (hre_d.trans hle)).2, hη_re],
      by linarith only [(abs_le.mp (him_d.trans hle)).1, hη_im],
      by linarith only [hn_d, hle, hη_3]⟩
  have hW_near : ∀ z ∈ closedBall p ρ₁,
      ‖tubeVSlitBranch q2 (F z) - w₀‖ ≤ η_w ∧
      (tubeVSlitBranch q2 (F z)).re < 0 ∧ 0 < (tubeVSlitBranch q2 (F z)).im ∧
      ‖tubeVSlitBranch q2 (F z)‖ < 1 := by
    intro z hz
    obtain ⟨_, hre, him, _⟩ := hF_near z hz
    have hq := tube_vslit_branch_lipschitz tube_vslit_iso_negConj
      (s := F z) (s' := sstar) ⟨by rw [hq2_re]; linarith only [hre], by rw [hq2_im]; exact him.le⟩
      ⟨by rw [hq2_re]; linarith only [hsstar_re], by rw [hq2_im]; exact hsstar_im.le⟩
    rw [hsstar_eq] at hq
    have hd := hF_lip.dist_le_mul z (ball_subset_closedBall (hsub_surg hz))
      p (ball_subset_closedBall hp_ball)
    rw [hFp, dist_eq_norm, dist_eq_norm] at hd
    have hzρ : ‖z - p‖ ≤ η_w / (3 * ((KF : ℝ) + 1)) := (mem_closedBall_iff_norm.mp hz).trans hρ₁_3
    have hle : ‖tubeVSlitBranch q2 (F z) - w₀‖ ≤ η_w := by
      have h1 : 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1))) ≤ η_w := by
        calc 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1)))
            ≤ 3 * ((KF : ℝ) + 1) * (η_w / (3 * ((KF : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
          _ = η_w := mul_div_cancel₀ _ (by positivity)
      calc ‖tubeVSlitBranch q2 (F z) - w₀‖ ≤ 3 * ‖F z - sstar‖ := hq
        _ ≤ 3 * ((KF : ℝ) * ‖z - p‖) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ = 3 * (KF : ℝ) * ‖z - p‖ := by ring
        _ ≤ 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hzρ (by positivity)
        _ ≤ η_w := h1
    have hre_d := Complex.abs_re_le_norm (tubeVSlitBranch q2 (F z) - w₀)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (tubeVSlitBranch q2 (F z) - w₀)
    rw [Complex.sub_im] at him_d
    have hn_d := norm_sub_norm_le (tubeVSlitBranch q2 (F z)) w₀
    refine ⟨hle, by linarith only [(abs_le.mp (hre_d.trans hle)).2, hηw_re],
      by linarith only [(abs_le.mp (him_d.trans hle)).1, hηw_im],
      by linarith only [hn_d, hle, hηw_1]⟩
  have hQ_lip : LipschitzOnWith (2 * Ks * (3 * KF)) Qmap (closedBall p ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨_, har, hai, _⟩ := hF_near a ha
    obtain ⟨_, hbr, hbi, _⟩ := hF_near b hb
    obtain ⟨_, _, _, haw⟩ := hW_near a ha
    obtain ⟨_, _, _, hbw⟩ := hW_near b hb
    have haR : rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F a)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, haw]
    have hbR : rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F b)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hbw]
    rw [dist_eq_norm, dist_eq_norm, hQmap_def]
    dsimp only
    have h1 := tame.inverse_dist haR hbR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := hKs.dist_le_mul (tubeVSlitBranch q2 (F a)) (tubeVSlitBranch q2 (F b))
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := tube_vslit_branch_lipschitz tube_vslit_iso_negConj (s := F a) (s' := F b)
      ⟨by rw [hq2_re]; linarith only [har], by rw [hq2_im]; exact hai.le⟩
      ⟨by rw [hq2_re]; linarith only [hbr], by rw [hq2_im]; exact hbi.le⟩
    have h4 := hF_lip.dist_le_mul a (ball_subset_closedBall (hsub_surg ha))
      b (ball_subset_closedBall (hsub_surg hb))
    rw [dist_eq_norm, dist_eq_norm] at h4
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc ‖ψ (rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F a))) -
          ψ (rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F b)))‖
        ≤ 2 * ‖vslitRotScale α t₂ (tubeVSlitBranch q2 (F a)) -
            vslitRotScale α t₂ (tubeVSlitBranch q2 (F b))‖ := h1
      _ ≤ 2 * ((Ks : ℝ) * ‖tubeVSlitBranch q2 (F a) - tubeVSlitBranch q2 (F b)‖) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (3 * ‖F a - F b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (3 * ((KF : ℝ) * ‖a - b‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ = 2 * (Ks : ℝ) * (3 * (KF : ℝ)) * ‖a - b‖ := by ring
  have hQ_mem : ∀ z ∈ closedBall p ρ₁, Qmap z ∈ closedBall (τ₂ (s₀ : ℂ)) δ₂ := by
    intro z hz
    rw [mem_closedBall, ← hQp]
    have hd := hQ_lip.dist_le_mul z hz p (mem_closedBall_self hρ₁.le)
    have hzρ : dist z p ≤ δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) :=
      (mem_closedBall.mp hz).trans hρ₁_4
    have hcoeff : ((2 * Ks * (3 * KF) : ℝ≥0) : ℝ) ≤ 6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]; nlinarith only [Ks.coe_nonneg, KF.coe_nonneg]
    calc dist (Qmap z) (Qmap p)
        ≤ ((2 * Ks * (3 * KF) : ℝ≥0) : ℝ) * dist z p := hd
      _ ≤ (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) * (δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1)) :=
          mul_le_mul hcoeff hzρ dist_nonneg (by positivity)
      _ = δ₂ := mul_div_cancel₀ _ (by positivity)
  have hψ₀_lip : LipschitzOnWith (Kτ * (2 * Ks * (3 * KF))) ψ₀ (closedBall p ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm, hψ₀_def]
    dsimp only
    rw [sub_sub_sub_cancel_right]
    have h1 := hτInv_lip.dist_le_mul (Qmap a) (hQ_mem a ha) (Qmap b) (hQ_mem b hb)
    have h2 := hQ_lip.dist_le_mul a ha b hb
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    rw [NNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Kτ.coe_nonneg)
  have hτ₂_at_mem : ∀ y : ℂ, ‖y‖ ≤ min δ₁ (min (s₀ / 2) ((t₂ - s₀) / 2)) →
      τ₂ ((s₀ : ℂ) + y) ∈ ball z₀ r_surg := by
    intro y hy
    have hre : 0 < ((s₀ : ℂ) + y).re ∧ ((s₀ : ℂ) + y).re < t₂ := by
      have hre_d := Complex.abs_re_le_norm y
      have hy_s0 : ‖y‖ ≤ s₀ / 2 := hy.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hy_t2 : ‖y‖ ≤ (t₂ - s₀) / 2 := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
      simp only [Complex.add_re, Complex.ofReal_re]
      exact ⟨by linarith only [(abs_le.mp (hre_d.trans hy_s0)).1, hs₀.1],
        by linarith only [(abs_le.mp (hre_d.trans hy_t2)).2, hs₀.2]⟩
    have hnear := (datum.chart_near ((s₀ : ℂ) + y) hre.1 (hre.2.trans_le ht₂le)).2
    rw [mem_ball]
    linarith only [hnear, hre.2, hr_ball, ht₂]
  obtain ⟨δ_y, hδ_y_def⟩ : ∃ x : ℝ, x = min δ₁ (min (s₀ / 2) (min ((t₂ - s₀) / 2)
    (min (η_w / ((KF : ℝ) * (Kτ : ℝ) + 1)) (ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1))))) := ⟨_, rfl⟩
  have hδ_y : 0 < δ_y := by
    rw [hδ_y_def]
    exact lt_min hδ₁ (lt_min (half_pos hs₀.1) (lt_min (half_pos (sub_pos.mpr hs₀.2))
      (lt_min (div_pos hη_w (by positivity)) (div_pos hρ₁ (by positivity)))))
  have hδ_y_1 : δ_y ≤ δ₁ := by rw [hδ_y_def]; exact min_le_left _ _
  have hδ_y_sub : δ_y ≤ min δ₁ (min (s₀ / 2) ((t₂ - s₀) / 2)) := by
    rw [hδ_y_def]; exact min_le_min le_rfl (min_le_min le_rfl (min_le_left _ _))
  have hδ_y_η : δ_y ≤ η_w / ((KF : ℝ) * (Kτ : ℝ) + 1) := by
    rw [hδ_y_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_y_ρ : δ_y ≤ ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) := by
    rw [hδ_y_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hFτ_near : ∀ y ∈ closedBall (0 : ℂ) δ_y,
      ‖F (τ₂ ((s₀ : ℂ) + y)) - w₀‖ ≤ η_w ∧
      (F (τ₂ ((s₀ : ℂ) + y))).re < 0 ∧
      0 < (F (τ₂ ((s₀ : ℂ) + y))).im := by
    intro y hy
    have hyn : ‖y‖ ≤ δ_y := mem_closedBall_zero_iff.mp hy
    have hyτ : (s₀ : ℂ) + y ∈ closedBall (s₀ : ℂ) δ₁ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hyn.trans hδ_y_1
    have hmem := hτ₂_at_mem y (hyn.trans hδ_y_sub)
    have hmem0 : τ₂ (s₀ : ℂ) ∈ ball z₀ r_surg := by
      have h0 := hτ₂_at_mem 0 (by
        rw [norm_zero]
        exact le_min hδ₁.le (le_min (half_pos hs₀.1).le (half_pos (sub_pos.mpr hs₀.2)).le))
      simpa using h0
    have hF0 : F (τ₂ (s₀ : ℂ)) = w₀ := by
      rw [hF_apply, hτ₂_s₀]
      have hlamR : rotInv * lam₀ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, hlam₀, norm_mul, hwn, one_mul,
          norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs₀.1.le]
        linarith only [hs₀.2, ht₂, hr_R]
      rw [tame.inverseRight _ hlamR, ← mul_assoc, hrot_mul, one_mul, ← hw₀_scale,
        vslit_rot_scale_left_inv hα0 hα2 ht₂]
    have h1 := hF_lip.dist_le_mul (τ₂ ((s₀ : ℂ) + y)) (ball_subset_closedBall hmem)
      (τ₂ (s₀ : ℂ)) (ball_subset_closedBall hmem0)
    have h2 := hτ₂_lip.dist_le_mul ((s₀ : ℂ) + y) hyτ (s₀ : ℂ) (mem_closedBall_self hδ₁.le)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h2
    rw [hF0, dist_eq_norm, dist_eq_norm] at h1
    have hy_η : ‖y‖ ≤ η_w / ((KF : ℝ) * (Kτ : ℝ) + 1) := hyn.trans hδ_y_η
    have hle : ‖F (τ₂ ((s₀ : ℂ) + y)) - w₀‖ ≤ η_w := by
      calc ‖F (τ₂ ((s₀ : ℂ) + y)) - w₀‖ ≤ (KF : ℝ) * ‖τ₂ ((s₀ : ℂ) + y) - τ₂ (s₀ : ℂ)‖ := h1
        _ ≤ (KF : ℝ) * ((Kτ : ℝ) * ‖y‖) := mul_le_mul_of_nonneg_left h2 KF.coe_nonneg
        _ = (KF : ℝ) * (Kτ : ℝ) * ‖y‖ := by ring
        _ ≤ ((KF : ℝ) * (Kτ : ℝ) + 1) * (η_w / ((KF : ℝ) * (Kτ : ℝ) + 1)) :=
            mul_le_mul (by linarith only) hy_η (norm_nonneg _) (by positivity)
        _ = η_w := mul_div_cancel₀ _ (by positivity)
    have hre_d := Complex.abs_re_le_norm (F (τ₂ ((s₀ : ℂ) + y)) - w₀)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (F (τ₂ ((s₀ : ℂ) + y)) - w₀)
    rw [Complex.sub_im] at him_d
    exact ⟨hle, by linarith only [(abs_le.mp (hre_d.trans hle)).2, hηw_re],
      by linarith only [(abs_le.mp (him_d.trans hle)).1, hηw_im]⟩
  have hφ₀_lip : LipschitzOnWith (2 * Ks * 4 * KF * Kτ) φ₀ (closedBall 0 δ_y) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨hanw, har, hai⟩ := hFτ_near a ha
    obtain ⟨hbnw, hbr, hbi⟩ := hFτ_near b hb
    have hqa : 0 < (q2 (F (τ₂ ((s₀ : ℂ) + a)))).re ∧ 0 < (q2 (F (τ₂ ((s₀ : ℂ) + a)))).im :=
      ⟨by rw [hq2_re]; linarith only [har], by rw [hq2_im]; exact hai⟩
    have hqb : 0 < (q2 (F (τ₂ ((s₀ : ℂ) + b)))).re ∧ 0 < (q2 (F (τ₂ ((s₀ : ℂ) + b)))).im :=
      ⟨by rw [hq2_re]; linarith only [hbr], by rw [hq2_im]; exact hbi⟩
    have haq : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a)))))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ hqa.1 hqa.2
      have h1 : ‖F (τ₂ ((s₀ : ℂ) + a))‖ < 1 :=
        by linarith only [norm_sub_norm_le (F (τ₂ ((s₀ : ℂ) + a))) w₀, hanw, hηw_1]
      have hnorm : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a)))))‖ =
          ‖qInv (q2 (F (τ₂ ((s₀ : ℂ) + a))))‖ := by simp [q2]
      rw [hnorm]
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      have hnq : ‖q2 (F (τ₂ ((s₀ : ℂ) + a)))‖ = ‖F (τ₂ ((s₀ : ℂ) + a))‖ := by simp [q2]
      linarith only [congrArg norm hfix, not_lt.mp hge, h1, hnq]
    have hbq : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b)))))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ hqb.1 hqb.2
      have h1 : ‖F (τ₂ ((s₀ : ℂ) + b))‖ < 1 :=
        by linarith only [norm_sub_norm_le (F (τ₂ ((s₀ : ℂ) + b))) w₀, hbnw, hηw_1]
      have hnorm : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b)))))‖ =
          ‖qInv (q2 (F (τ₂ ((s₀ : ℂ) + b))))‖ := by simp [q2]
      rw [hnorm]
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      have hnq : ‖q2 (F (τ₂ ((s₀ : ℂ) + b)))‖ = ‖F (τ₂ ((s₀ : ℂ) + b))‖ := by simp [q2]
      linarith only [congrArg norm hfix, not_lt.mp hge, h1, hnq]
    have haR : rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a)))))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, haq]
    have hbR : rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b)))))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hbq]
    rw [dist_eq_norm, dist_eq_norm, hφ₀_def]
    dsimp only
    have h1 := tame.inverse_dist haR hbR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := hKs.dist_le_mul (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a))))))
      (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b))))))
    rw [dist_eq_norm, dist_eq_norm, tube_vslit_iso_negConj] at h2
    have h3 := hqInv_lip.dist_le_mul _ hqa _ hqb
    rw [dist_eq_norm, dist_eq_norm, tube_vslit_iso_negConj, NNReal.coe_ofNat] at h3
    have ha_surg := hτ₂_at_mem a ((mem_closedBall_zero_iff.mp ha).trans hδ_y_sub)
    have hb_surg := hτ₂_at_mem b ((mem_closedBall_zero_iff.mp hb).trans hδ_y_sub)
    have h4 := hF_lip.dist_le_mul _ (ball_subset_closedBall ha_surg) _ (ball_subset_closedBall hb_surg)
    rw [dist_eq_norm, dist_eq_norm] at h4
    have h5 := hτ₂_lip.dist_le_mul ((s₀ : ℂ) + a)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp ha).trans hδ_y_1)
      ((s₀ : ℂ) + b)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp hb).trans hδ_y_1)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at h5
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc ‖ψ (rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a))))))) -
          ψ (rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b)))))))‖
        ≤ 2 * ‖vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + a)))))) -
            vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + b))))))‖ := h1
      _ ≤ 2 * ((Ks : ℝ) * ‖qInv (q2 (F (τ₂ ((s₀ : ℂ) + a)))) -
            qInv (q2 (F (τ₂ ((s₀ : ℂ) + b))))‖) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ‖F (τ₂ ((s₀ : ℂ) + a)) - F (τ₂ ((s₀ : ℂ) + b))‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ((KF : ℝ) * ‖τ₂ ((s₀ : ℂ) + a) - τ₂ ((s₀ : ℂ) + b)‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ((KF : ℝ) * ((Kτ : ℝ) * ‖a - b‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 KF.coe_nonneg)
              (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ = 2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) * ‖a - b‖ := by ring
  have hleft : ∀ z ∈ closedBall p ρ₁, φ₀ (ψ₀ z) = z := by
    intro z hz
    obtain ⟨_, hFre, hFim, _⟩ := hF_near z hz
    obtain ⟨_, _, _, hWn⟩ := hW_near z hz
    have hQm := hQ_mem z hz
    have hτright := (hτInv_right (Qmap z) hQm).2
    rw [hφ₀_def, hψ₀_def]; dsimp only
    rw [add_sub_cancel, hτright]
    have hRmem : rotInv * vslitRotScale α t₂ (tubeVSlitBranch q2 (F z)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hWn]
    rw [hF_apply, hQmap_def]; dsimp only
    rw [tame.inverseRight _ hRmem, ← mul_assoc, hrot_mul, one_mul,
      vslit_rot_scale_left_inv hα0 hα2 ht₂, tubeVSlitBranch, hq2_invol,
      hqInv_left (q2 (F z)) (by rw [hq2_re]; linarith only [hFre]) (by rw [hq2_im]; exact hFim),
      hq2_invol, hF_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂, ← mul_assoc, hrotInv_mul, one_mul]
    exact tame.inverse_left ((closedBall_subset_ball hr_ρ) (ball_subset_closedBall (hsub_surg hz)))
      (hζ_R z (ball_subset_closedBall (hsub_surg hz)))
  have hright : ∀ y ∈ closedBall (0 : ℂ) δ_y, φ₀ y ∈ closedBall p ρ₁ ∧ ψ₀ (φ₀ y) = y := by
    intro y hy
    have hmem_p : φ₀ y ∈ closedBall p ρ₁ := by
      rw [mem_closedBall, ← hφ₀0]
      have hd := hφ₀_lip.dist_le_mul y hy 0 (mem_closedBall_self hδ_y.le)
      rw [dist_zero_right] at hd
      have hyρ : ‖y‖ ≤ ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) :=
        (mem_closedBall_zero_iff.mp hy).trans hδ_y_ρ
      have hcoeff : ((2 * Ks * 4 * KF * Kτ : ℝ≥0) : ℝ) ≤
          2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1 := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat]; linarith only
      calc dist (φ₀ y) (φ₀ 0) ≤ ((2 * Ks * 4 * KF * Kτ : ℝ≥0) : ℝ) * ‖y‖ := hd
        _ ≤ (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) *
            (ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1)) :=
            mul_le_mul hcoeff hyρ (norm_nonneg _) (by positivity)
        _ = ρ₁ := mul_div_cancel₀ _ (by positivity)
    refine ⟨hmem_p, ?_⟩
    obtain ⟨hnw, hre, him⟩ := hFτ_near y hy
    have hq_pos : 0 < (q2 (F (τ₂ ((s₀ : ℂ) + y)))).re ∧ 0 < (q2 (F (τ₂ ((s₀ : ℂ) + y)))).im :=
      ⟨by rw [hq2_re]; linarith only [hre], by rw [hq2_im]; exact him⟩
    have hq_lt3 : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + y)))))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ hq_pos.1 hq_pos.2
      have h1 : ‖F (τ₂ ((s₀ : ℂ) + y))‖ < 1 :=
        by linarith only [norm_sub_norm_le (F (τ₂ ((s₀ : ℂ) + y))) w₀, hnw, hηw_1]
      have hnorm : ‖q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + y)))))‖ =
          ‖qInv (q2 (F (τ₂ ((s₀ : ℂ) + y))))‖ := by simp [q2]
      rw [hnorm]
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      have hnq : ‖q2 (F (τ₂ ((s₀ : ℂ) + y)))‖ = ‖F (τ₂ ((s₀ : ℂ) + y))‖ := by simp [q2]
      linarith only [congrArg norm hfix, not_lt.mp hge, h1, hnq]
    have hR1 : rotInv * vslitRotScale α t₂ (q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + y)))))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hq_lt3]
    have hFφ : F (φ₀ y) = q2 (qInv (q2 (F (τ₂ ((s₀ : ℂ) + y))))) := by
      rw [hF_apply, hφ₀_def]; dsimp only
      rw [tame.inverseRight _ hR1, ← mul_assoc, hrot_mul, one_mul,
        vslit_rot_scale_left_inv hα0 hα2 ht₂]
    have hQφ : Qmap (φ₀ y) = τ₂ ((s₀ : ℂ) + y) := by
      rw [hQmap_def]; dsimp only
      rw [hFφ, tubeVSlitBranch, hq2_invol, (hqInv_spec _ hq_pos.1 hq_pos.2).2.2, hq2_invol,
        hF_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂, ← mul_assoc, hrotInv_mul, one_mul]
      have hmem := hτ₂_at_mem y ((mem_closedBall_zero_iff.mp hy).trans hδ_y_sub)
      exact tame.inverse_left ((closedBall_subset_ball hr_ρ) (ball_subset_closedBall hmem))
        (hζ_R _ (ball_subset_closedBall hmem))
    rw [hψ₀_def]; dsimp only
    rw [hQφ, hτInv_left ((s₀ : ℂ) + y) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hy).trans hδ_y_1), add_sub_cancel_left]
  obtain ⟨ρ₀, ψf, φf, Kψ, hρ₀pos, hρ₀le, hψfeq, hψfLip, hφfLip, hψfp, hleft', hsurj'⟩ :=
    vslit_chart_local_bilipschitz hρ₁ hδ_y hψ₀p hφ₀0 hψ₀_lip hφ₀_lip hleft hright
  have hKψ_pos : 0 < Kψ := by
    by_contra h0
    have hK0 : Kψ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hz : p + (ρ₀ : ℂ) ∈ closedBall p ρ₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hρ₀pos.le]
    have h1 := hψfLip.dist_le_mul (p + (ρ₀ : ℂ)) p
    rw [hK0, NNReal.coe_zero, zero_mul] at h1
    have h3 := congrArg φf (dist_le_zero.mp h1)
    rw [hleft' _ hz, hleft' p (mem_closedBall_self hρ₀pos.le)] at h3
    exact hρ₀pos.ne' (Complex.ofReal_eq_zero.mp (add_left_cancel (h3.trans (add_zero p).symm)))
  refine ⟨p, ρ₀, ψf, φf, Kψ, hρ₀pos, hKψ_pos,
    (closedBall_subset_closedBall hρ₀le).trans hsub_surg,
    ⟨hψfLip, hφfLip, hψfp, hleft', hsurj'⟩, fun z hz => ?_⟩
  have hz1 : z ∈ closedBall p ρ₁ := closedBall_subset_closedBall hρ₀le hz
  have hψeq : ψf z = ψ₀ z := hψfeq z hz
  obtain ⟨_, hFre, hFim, _⟩ := hF_near z hz1
  obtain ⟨_, hWre, hWim, hWn⟩ := hW_near z hz1
  obtain ⟨w, hw⟩ : ∃ c : ℂ, c = tubeVSlitBranch q2 (F z) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ c : ℂ, c = ψ₀ z := ⟨_, rfl⟩
  rw [← hw] at hWre hWim hWn
  have hyn : ‖y‖ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) := by
    rw [hy]
    have hd := hψ₀_lip.dist_le_mul z hz1 p (mem_closedBall_self hρ₁.le)
    rw [dist_eq_norm, dist_eq_norm, hψ₀p, sub_zero] at hd
    have hzρ : ‖z - p‖ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) /
        ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) :=
      (mem_closedBall_iff_norm.mp hz1).trans hρ₁_5
    have hcoeff : ((Kτ * (2 * Ks * (3 * KF)) : ℝ≥0) : ℝ) ≤
        (Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]; nlinarith only [Kτ.coe_nonneg, Ks.coe_nonneg, KF.coe_nonneg]
    calc ‖ψ₀ z‖ ≤ ((Kτ * (2 * Ks * (3 * KF)) : ℝ≥0) : ℝ) * ‖z - p‖ := hd
      _ ≤ ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) *
          (min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) /
            ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1)) :=
          mul_le_mul hcoeff hzρ (norm_nonneg _) (by positivity)
      _ = min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (-(θt s₀) / 2) (α / 8))) :=
          mul_div_cancel₀ _ (by positivity)
  have hsy_re_pos : 0 < ((s₀ : ℂ) + y).re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm y).trans (hyn.trans (min_le_left _ _)))).1
    rw [Complex.add_re, Complex.ofReal_re]; linarith only [h1, hs₀.1]
  have hsy_re_lt : ((s₀ : ℂ) + y).re < t₂ := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm y).trans
      (hyn.trans ((min_le_right _ _).trans (min_le_left _ _))))).2
    rw [Complex.add_re, Complex.ofReal_re]; linarith only [h1, hs₀.2]
  have hy_im_small : |y.im| ≤ α / 8 :=
    (Complex.abs_im_le_norm y).trans
      (hyn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hQ_eq_τ : Qmap z = τ₂ ((s₀ : ℂ) + y) := by
    rw [hy, hψ₀_def]; dsimp only; rw [add_sub_cancel]
    exact (hτInv_right (Qmap z) (hQ_mem z hz1)).2.symm
  have hlam1_R : rotInv * vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hr_R, hWn]
  have hpol_R : wrot * polarChart θ ((s₀ : ℂ) + y) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hwn, one_mul, polarChart_norm θ hsy_re_pos.le]
    linarith only [hsy_re_lt, ht₂, hr_R]
  have hsc_eq : vslitRotScale α t₂ w = rot * (wrot * polarChart θ ((s₀ : ℂ) + y)) := by
    have h1 : ψ (rotInv * vslitRotScale α t₂ w) = ψ (wrot * polarChart θ ((s₀ : ℂ) + y)) := by
      rw [← tame.chart', ← hQ_eq_τ, hQmap_def, hw]
    have h2 := congrArg ζ h1
    rw [tame.inverseRight _ hlam1_R, tame.inverseRight _ hpol_R] at h2
    have h3 := congrArg (rot * ·) h2
    rwa [← mul_assoc, hrot_mul, one_mul] at h3
  have hrad_eq : t₂ * ‖w‖ = ((s₀ : ℂ) + y).re := by
    have h1 := congrArg norm hsc_eq
    rwa [vslit_rot_scale_norm α ht₂.le, norm_mul, hrotn, one_mul, norm_mul, hwn, one_mul,
      polarChart_norm θ hsy_re_pos.le] at h1
  have hsc_polar_R : vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hr_R, hWn]
  have hsc_winv_R : wrot⁻¹ * vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hwinvn, one_mul, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hr_R, hWn]
  have hrot_pol : rot * (wrot * polarChart θ ((s₀ : ℂ) + y)) =
      (((s₀ : ℂ) + y).re : ℂ) * exp (((α + θt ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I) := by
    rw [polarChart, branchPolar, hθt_def, vslit_rot_theta_of_le θ hsy_re_lt.le]
    have him_eq : ((s₀ : ℂ) + y).im = y.im := by simp
    rw [him_eq, ← hwexp, hrot_def, vslitExchRot]
    have hexp : exp (-((θ t₂ : ℝ) : ℂ) * I) * (exp ((α : ℂ) * I) *
        exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I)) =
        exp (((α + (θ ((s₀ : ℂ) + y).re - θ t₂) + y.im : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc exp (-((θ t₂ : ℝ) : ℂ) * I) * (exp ((α : ℂ) * I) *
          ((((s₀ : ℂ) + y).re : ℂ) * exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I)))
        = (((s₀ : ℂ) + y).re : ℂ) * (exp (-((θ t₂ : ℝ) : ℂ) * I) *
            (exp ((α : ℂ) * I) * exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I))) := by ring
      _ = (((s₀ : ℂ) + y).re : ℂ) *
            exp (((α + (θ ((s₀ : ℂ) + y).re - θ t₂) + y.im : ℝ) : ℂ) * I) := by rw [hexp]
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; rw [h, Complex.zero_im] at hWim; linarith only [hWim])
  have harg_eq : α / Real.pi * Complex.arg w = α + θt (t₂ * ‖w‖) + y.im := by
    have h1 := hsc_eq.trans hrot_pol
    rw [vslitRotScale, vslit_chart_sector_upper α hWim.le] at h1
    have hradC : (((s₀ : ℂ) + y).re : ℂ) ≠ 0 := by exact_mod_cast hsy_re_pos.ne'
    have h1' : (((s₀ : ℂ) + y).re : ℂ) * exp (((α / Real.pi * Complex.arg w : ℝ) : ℂ) * I) =
        (((s₀ : ℂ) + y).re : ℂ) * exp (((α + θt ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I) := by
      rw [← hrad_eq] at *
      simpa [mul_assoc, Complex.ofReal_mul] using h1
    have hexp := mul_left_cancel₀ hradC h1'
    have harg_hi : Complex.arg w < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_
      have h0 := (Complex.arg_eq_pi_iff.mp h).2; linarith only [h0, hWim]
    have harg_gt : Real.pi / 2 < Complex.arg w := by
      by_contra hle
      have hle' : Complex.arg w ≤ Real.pi / 2 := not_lt.mp hle
      have hcos : 0 ≤ Real.cos (Complex.arg w) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Complex.arg_nonneg_iff.mpr hWim.le, Real.pi_pos], hle'⟩
      have hre_nn : 0 ≤ w.re := by
        have h0 := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h0
        rw [← h0]; exact mul_nonneg hnw_pos.le hcos
      linarith only [hre_nn, hWre]
    have hφ1_lo : α / 2 < α / Real.pi * Complex.arg w := by
      have h := mul_lt_mul_of_pos_left harg_gt (div_pos hα0 Real.pi_pos)
      rwa [div_mul_div_cancel₀ Real.pi_ne_zero] at h
    have hφ1_hi : α / Real.pi * Complex.arg w < α := by
      have h := mul_lt_mul_of_pos_left harg_hi (div_pos hα0 Real.pi_pos)
      rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h
    have hθb := (hsmall _ hsy_re_pos.le).trans_le (min_le_left _ _)
    rw [← hθt_def] at hθb
    have hdiff : |α / Real.pi * Complex.arg w - (α + θt ((s₀ : ℂ) + y).re + y.im)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith only [hφ1_lo, hφ1_hi, (abs_lt.mp hθb).1, (abs_lt.mp hθb).2,
        (abs_le.mp hy_im_small).1, (abs_le.mp hy_im_small).2, hα0, hα2]
    rw [hrad_eq]
    exact vslit_exch_exp_eq_of_abs_sub_lt hexp hdiff
  have hgUp_val : vslitRotGUp α θt t₂ w = -(‖w‖ * Real.sin (Real.pi / α * y.im)) := by
    rw [vslit_rot_gUp_polar]
    have hmul := congrArg (Real.pi / α * ·) harg_eq
    rw [vslit_rot_div_mul_inv_div Real.pi_ne_zero hα0.ne', mul_add, mul_add,
      div_mul_cancel₀ _ hα0.ne'] at hmul
    have harg_sub : Complex.arg w - Real.pi / α * θt (t₂ * ‖w‖) = Real.pi / α * y.im + Real.pi := by
      linarith only [hmul]
    rw [harg_sub, Real.sin_add_pi, mul_neg]
  have hangle_b : |Real.pi / α * y.im| ≤ Real.pi / 8 := by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
    have h := mul_le_mul_of_nonneg_left hy_im_small (div_pos Real.pi_pos hα0).le
    rwa [div_mul_div_cancel₀ hα0.ne'] at h
  have hv_eq : vslitExchV u ζ ψ θ wrot α t₂ R z = vslitRotWUp U₀ wrot α θt t₂ w := by
    rw [vslitExchV, ← hU₀_def, ← hθt_def, ← hF_def, vslitRotComp, vslitChartHalfGlue]
    rw [ite_eq_left hFim.le, tubeVSlitModel, ite_eq_right (not_le.mpr hFre), ite_eq_left hFim.le,
      hw, tubeVSlitBranch]
  rw [hv_eq, hψeq, ← hy]
  have hU₀_id : U₀ (vslitRotScale α t₂ w) = u (τ₂ ((s₀ : ℂ) + y)) := by
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hsc_polar_R, hsc_eq, ← mul_assoc, hrotInv_mul,
      one_mul, ← tame.chart']
  have hU₀_inv : U₀ (wrot⁻¹ * vslitRotScale α t₂ w) = u (τ₁ ((s₀ : ℂ) + y)) := by
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hsc_winv_R, hsc_eq]
    have hrew : rotInv * (wrot⁻¹ * (rot * (wrot * polarChart θ ((s₀ : ℂ) + y)))) =
        polarChart θ ((s₀ : ℂ) + y) := by
      calc rotInv * (wrot⁻¹ * (rot * (wrot * polarChart θ ((s₀ : ℂ) + y))))
          = (rotInv * rot) * ((wrot⁻¹ * wrot) * polarChart θ ((s₀ : ℂ) + y)) := by ring
        _ = polarChart θ ((s₀ : ℂ) + y) := by rw [hrotInv_mul, inv_mul_cancel₀ hwrot0, one_mul, one_mul]
    rw [hrew, ← tame.chart]
  rcases lt_trichotomy y.im 0 with hyneg | hy0 | hypos
  · have hgpos : 0 < vslitRotGUp α θt t₂ w := by
      rw [hgUp_val]
      have hsin : Real.sin (Real.pi / α * y.im) < 0 := by
        have h1 := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < -(Real.pi / α * y.im) by
            have hneg := mul_neg_of_pos_of_neg (div_pos Real.pi_pos hα0) hyneg; linarith only [hneg])
          (by linarith only [(abs_le.mp hangle_b).1, Real.pi_pos])
        rw [Real.sin_neg] at h1; linarith only [h1]
      nlinarith only [hnw_pos, hsin]
    rw [ite_eq_right (not_le.mpr hyneg), vslitRotWUp, ite_eq_right (fun h => not_lt.mpr hgpos.le h.2),
      hU₀_id]
  · have hg0 : vslitRotGUp α θt t₂ w = 0 := by rw [hgUp_val, hy0, mul_zero, Real.sin_zero, mul_zero, neg_zero]
    rw [ite_eq_left hy0.ge, vslitRotWUp, ite_eq_right (fun h => by linarith only [hg0, h.2]), hU₀_id]
    have hsy_real : (s₀ : ℂ) + y = (((s₀ : ℂ) + y).re : ℂ) := by
      apply Complex.ext <;> simp [hy0]
    rw [hsy_real, (datum.chart_real _).2, (datum.chart_real _).1]
    exact (doubleU _ ⟨hsy_re_pos.le, hsy_re_lt.le.trans ht₂le⟩).symm
  · have hgneg : vslitRotGUp α θt t₂ w < 0 := by
      rw [hgUp_val]
      have hsin : 0 < Real.sin (Real.pi / α * y.im) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos Real.pi_pos hα0) hypos)
          (by linarith only [(abs_le.mp hangle_b).2, Real.pi_pos])
      nlinarith only [hnw_pos, hsin]
    rw [ite_eq_left hypos.le, vslitRotWUp, ite_eq_left ⟨hWn.le, hgneg⟩,
      ite_eq_right (not_le.mpr hWre), hU₀_inv]

end FoldCasesNeg

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vslit_exch_fold_nonconst_neg
