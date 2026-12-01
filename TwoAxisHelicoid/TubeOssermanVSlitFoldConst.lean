import TwoAxisHelicoid.TubeOssermanVSlitFoldNeg

/-!
# Fold factorization for constant-angle tame double-point arcs

Proves Case 2 (`vslit_exch_fold_const`): when `vslitRotTheta θ t₂ ≡ 0` on `(0, t₂)`,
the exchange competitor `vslitExchV` admits a bi-Lipschitz fold chart centered at
`s₀ = t₂ / 2` along the explicit seam map `vslitChartSeam`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

section FoldCasesConst

/-- **Case 2 (`θt ≡ 0` on `(0, t₂)`):** explicit seam fold chart at `s₀ = t₂ / 2` along `vslitChartSeam`. -/
theorem vslit_exch_fold_const {M : Type*} {z₀ : ℂ}
    {t₁ t₂ r_surg : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {wrot : ℂ} {ρ R α : ℝ}
    {u : ℂ → M}
    (tame : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R)
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (hwexp : exp ((α : ℂ) * I) = wrot)
    (ht₂ : 0 < t₂) (_hr_surg : 0 < r_surg)
    (hr_ρ : r_surg < ρ) (hr_R : 3 * t₂ < R) (hr_ball : 6 * t₂ < r_surg)
    (hζ_R : ∀ z ∈ closedBall z₀ r_surg, ζ z ∈ closedBall (0 : ℂ) R)
    (hconst : ∀ s ∈ Ioo 0 t₂, vslitRotTheta θ t₂ s = 0) :
    ∃ (p : ℂ) (ρ₀ : ℝ) (ψf φf : ℂ → ℂ) (Kψ : ℝ≥0),
      0 < ρ₀ ∧ 0 < Kψ ∧
      closedBall p ρ₀ ⊆ ball z₀ r_surg ∧
      (LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
        (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧
        ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀) ∧
      ∀ z ∈ closedBall p ρ₀,
        vslitExchV u ζ ψ θ wrot α t₂ R z =
          if 0 ≤ (ψf z).im then u (τ₁ (((t₂ / 2 : ℝ) : ℂ) + ψf z))
          else u (τ₂ (((t₂ / 2 : ℝ) : ℂ) + ψf z)) := by
  obtain ⟨rot, hrot_def⟩ : ∃ c : ℂ, c = vslitExchRot θ t₂ := ⟨_, rfl⟩
  obtain ⟨rotInv, hrotInv_def⟩ : ∃ c : ℂ, c = vslitExchRotInv θ t₂ := ⟨_, rfl⟩
  obtain ⟨θt, hθt_def⟩ : ∃ f : ℝ → ℝ, f = vslitRotTheta θ t₂ := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀_def⟩ : ∃ f : ℂ → M, f = vslitExchU0 u ψ θ t₂ R := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ f : ℂ → ℂ, f = vslitExchF ζ θ α t₂ := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ x : ℝ, x = t₂ / 2 := ⟨_, rfl⟩
  have hrot_mul : rot * rotInv = 1 := by
    rw [hrot_def, hrotInv_def, vslitExchRot, vslitExchRotInv, ← Complex.exp_add]; simp
  have hrotInv_mul : rotInv * rot = 1 := by rw [mul_comm, hrot_mul]
  have hrotn : ‖rot‖ = 1 := by
    rw [hrot_def, vslitExchRot, show -((θ t₂ : ℝ) : ℂ) * I = ((-θ t₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hrotInvn : ‖rotInv‖ = 1 := by
    rw [hrotInv_def, vslitExchRotInv]; exact Complex.norm_exp_ofReal_mul_I (θ t₂)
  have hF_apply : ∀ z, F z = vslitRotScaleInv α t₂ (rot * ζ z) := fun z => by
    rw [hF_def, vslitExchF, ← hrot_def]
  obtain ⟨Ks, hKs⟩ := vslit_rot_scale_lipschitz hα0 hα2 ht₂
  obtain ⟨Ki, hKi⟩ := vslit_rot_scaleInv_lipschitz hα0 hα2 ht₂
  obtain ⟨sstar, hsstar⟩ : ∃ c : ℂ, c = ((1 / 2 : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hsstar_norm : ‖sstar‖ = 1 / 2 := by
    rw [hsstar, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  obtain ⟨p, hp⟩ : ∃ c : ℂ, c = ψ (rotInv * vslitRotScale α t₂ sstar) := ⟨_, rfl⟩
  have hp_lam_R : rotInv * vslitRotScale α t₂ sstar ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le,
      hsstar_norm]
    linarith only [ht₂, hr_R]
  have hp_ball : p ∈ ball z₀ r_surg := by
    rw [mem_ball, dist_eq_norm, hp]
    have h1 := tame.inverseNear _ hp_lam_R
    rw [norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le, hsstar_norm] at h1
    linarith only [h1, ht₂, hr_ball]
  have hFp : F p = sstar := by
    rw [hF_apply, hp, tame.inverseRight _ hp_lam_R, ← mul_assoc, hrot_mul, one_mul,
      vslit_rot_scale_left_inv hα0 hα2 ht₂]
  -- Explicit polar-to-straightening chart `zC` and its inverse `zCInv`
  obtain ⟨zC, hzC_def⟩ : ∃ f : ℂ → ℂ,
      f = fun w => ((t₂ * ‖w‖ : ℝ) : ℂ) + ((α / Real.pi * Complex.arg w : ℝ) : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨zCInv, hzCInv_def⟩ : ∃ f : ℂ → ℂ, f = fun y =>
      ((((s₀ + y.re) / t₂ : ℝ) : ℂ) * exp (((Real.pi / α * y.im : ℝ) : ℂ) * I)) := ⟨_, rfl⟩
  obtain ⟨ψ₀, hψ₀_def⟩ : ∃ f : ℂ → ℂ, f = fun z => zC (vslitChartSeam (F z)) - (s₀ : ℂ) := ⟨_, rfl⟩
  obtain ⟨φ₀, hφ₀_def⟩ : ∃ f : ℂ → ℂ,
      f = fun y => ψ (rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv y))) := ⟨_, rfl⟩
  have hzC_half : zC ((1 / 2 : ℝ) : ℂ) = (s₀ : ℂ) := by
    rw [hzC_def]; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
      Complex.ofReal_zero, zero_mul, add_zero, hs₀]
    push_cast; ring
  have hzCInv_0 : zCInv 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [hzCInv_def]; dsimp only
    rw [Complex.zero_re, Complex.zero_im, add_zero, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, hs₀, div_div_cancel_left' ht₂.ne']
    push_cast; ring
  have hψ₀p : ψ₀ p = 0 := by
    rw [hψ₀_def]; dsimp only; rw [hFp, hsstar, vslit_chart_seam_at_center, hzC_half, sub_self]
  have hφ₀0 : φ₀ 0 = p := by
    rw [hφ₀_def]; dsimp only; rw [hzCInv_0, vslit_chart_seamInv_at_center, ← hsstar, ← hp]
  -- Lipschitz of `F` on `closedBall z₀ r_surg`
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
  -- `zC` is Lipschitz on `closedBall (1/2) (1/4)`
  obtain ⟨KzC, hKzC_def⟩ : ∃ K : ℝ≥0, K = Real.toNNReal (t₂ + 2 * α) := ⟨_, rfl⟩
  have hzC_lip : LipschitzOnWith KzC zC (closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4)) := by
    rw [hKzC_def]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hmem : ∀ w ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4), 1 / 4 ≤ ‖w‖ ∧ 0 < w.re := by
      intro w hw
      have hd : ‖w - (1 / 2 : ℝ)‖ ≤ 1 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hw
      have hre_d := Complex.abs_re_le_norm (w - (1 / 2 : ℝ))
      simp only [Complex.sub_re, Complex.ofReal_re] at hre_d
      have hre : 1 / 4 ≤ w.re := by linarith only [(abs_le.mp (hre_d.trans hd)).1]
      exact ⟨hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w)), by linarith only [hre]⟩
    obtain ⟨han, hare⟩ := hmem a ha
    obtain ⟨hbn, hbre⟩ := hmem b hb
    have harg := vslit_chart_arg_sub_le (by norm_num : (0 : ℝ) < 1 / 4) han hbn hare hbre
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), hzC_def]
    dsimp only
    have hsub : ((t₂ * ‖a‖ : ℝ) : ℂ) + ((α / Real.pi * Complex.arg a : ℝ) : ℂ) * I -
        (((t₂ * ‖b‖ : ℝ) : ℂ) + ((α / Real.pi * Complex.arg b : ℝ) : ℂ) * I) =
        ((t₂ * (‖a‖ - ‖b‖) : ℝ) : ℂ) +
          ((α / Real.pi * (Complex.arg a - Complex.arg b) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hsub]
    have htri := norm_add_le ((t₂ * (‖a‖ - ‖b‖) : ℝ) : ℂ)
      (((α / Real.pi * (Complex.arg a - Complex.arg b) : ℝ) : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos ht₂, abs_mul, abs_of_pos (div_pos hα0 Real.pi_pos)] at htri
    have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    have h2 : α / Real.pi * (Real.pi / (2 * (1 / 4))) = 2 * α := by
      field_simp [Real.pi_ne_zero]; ring
    calc ‖((t₂ * (‖a‖ - ‖b‖) : ℝ) : ℂ) +
          ((α / Real.pi * (Complex.arg a - Complex.arg b) : ℝ) : ℂ) * I‖
        ≤ t₂ * |‖a‖ - ‖b‖| + α / Real.pi * |Complex.arg a - Complex.arg b| := htri
      _ ≤ t₂ * ‖a - b‖ + α / Real.pi * (Real.pi / (2 * (1 / 4)) * ‖a - b‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ht₂.le)
            (mul_le_mul_of_nonneg_left harg (div_pos hα0 Real.pi_pos).le)
      _ = (t₂ + 2 * α) * ‖a - b‖ := by rw [← mul_assoc, h2]; ring
  -- `zCInv` is Lipschitz on `closedBall 0 δ_y`
  obtain ⟨δ_y, hδ_y_def⟩ : ∃ r : ℝ, r = min (t₂ / 8) (α / (8 * Real.pi)) := ⟨_, rfl⟩
  have hδ_y_pos : 0 < δ_y := by rw [hδ_y_def]; exact lt_min (by positivity) (by positivity)
  have hδ_y_1 : δ_y ≤ t₂ / 8 := by rw [hδ_y_def]; exact min_le_left _ _
  have hδ_y_2 : δ_y ≤ α / (8 * Real.pi) := by rw [hδ_y_def]; exact min_le_right _ _
  obtain ⟨KzCI, hKzCI_def⟩ : ∃ K : ℝ≥0, K = Real.toNNReal (t₂⁻¹ + Real.pi / α) := ⟨_, rfl⟩
  have hzCInv_lip : LipschitzOnWith KzCI zCInv (closedBall 0 δ_y) := by
    rw [hKzCI_def]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hb_re : |b.re| ≤ t₂ / 8 :=
      (Complex.abs_re_le_norm b).trans ((mem_closedBall_zero_iff.mp hb).trans hδ_y_1)
    have hb_rad : |(s₀ + b.re) / t₂| ≤ 1 := by
      rw [abs_le]
      have h1 : -t₂ ≤ s₀ + b.re := by linarith only [(abs_le.mp hb_re).1, hs₀, ht₂]
      have h2 : s₀ + b.re ≤ t₂ := by linarith only [(abs_le.mp hb_re).2, hs₀, ht₂]
      exact ⟨(le_div_iff₀ ht₂).mpr (by linarith only [h1]), (div_le_iff₀ ht₂).mpr (by linarith only [h2])⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), hzCInv_def]
    dsimp only
    set ra : ℝ := (s₀ + a.re) / t₂
    set rb : ℝ := (s₀ + b.re) / t₂
    set φa : ℝ := Real.pi / α * a.im
    set φb : ℝ := Real.pi / α * b.im
    have hsplit : (ra : ℂ) * exp ((φa : ℂ) * I) - (rb : ℂ) * exp ((φb : ℂ) * I) =
        ((ra - rb : ℝ) : ℂ) * exp ((φa : ℂ) * I) +
          (rb : ℂ) * (exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I)) := by push_cast; ring
    rw [hsplit]
    have htri := norm_add_le (((ra - rb : ℝ) : ℂ) * exp ((φa : ℂ) * I))
      ((rb : ℂ) * (exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I)))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have h1 : |ra - rb| ≤ t₂⁻¹ * ‖a - b‖ := by
      rw [show ra - rb = (a - b).re / t₂ by simp [ra, rb]; ring, abs_div, abs_of_pos ht₂,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a - b)) (inv_nonneg.mpr ht₂.le)
    have h2 : ‖exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I)‖ ≤ Real.pi / α * ‖a - b‖ := by
      have hexp_lip : ‖exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I)‖ ≤ |φa - φb| := by
        set t : ℝ := φa - φb
        have hf : exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I) =
            exp ((φb : ℂ) * I) * (exp ((t : ℂ) * I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast [t]; ring
        rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hsq : ‖exp ((t : ℂ) * I) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
          have hcs := Real.sin_sq_add_cos_sq t
          have hcs2 := Real.sin_sq_add_cos_sq (t / 2)
          have hct : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
            have h2 := Real.cos_two_mul (t / 2)
            rw [show 2 * (t / 2) = t by ring] at h2; exact h2
          nlinarith only [hcs, hcs2, hct]
        have hle_sq : ‖exp ((t : ℂ) * I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
          rw [hsq, ← sq_abs (2 * Real.sin (t / 2))]
          have hs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
          have h2s : |2 * Real.sin (t / 2)| ≤ |t| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hs]
          nlinarith only [h2s, abs_nonneg (2 * Real.sin (t / 2)), abs_nonneg t]
        nlinarith only [hle_sq, norm_nonneg (exp ((t : ℂ) * I) - 1), abs_nonneg t]
      have hφ : |φa - φb| ≤ Real.pi / α * ‖a - b‖ := by
        rw [show φa - φb = Real.pi / α * (a - b).im by simp [φa, φb]; ring, abs_mul,
          abs_of_pos (div_pos Real.pi_pos hα0)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (a - b)) (div_pos Real.pi_pos hα0).le
      exact hexp_lip.trans hφ
    have h3 : |rb| * ‖exp ((φa : ℂ) * I) - exp ((φb : ℂ) * I)‖ ≤ Real.pi / α * ‖a - b‖ :=
      (mul_le_mul hb_rad h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith only [htri, h1, h3]
  have hzCInv_mem : ∀ y ∈ closedBall (0 : ℂ) δ_y, zCInv y ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4) := by
    intro y hy
    rw [mem_closedBall, ← hzCInv_0]
    have hd := hzCInv_lip.dist_le_mul y hy 0 (mem_closedBall_self hδ_y_pos.le)
    rw [dist_zero_right, hKzCI_def, Real.coe_toNNReal _ (by positivity)] at hd
    have hy1 : ‖y‖ ≤ t₂ / 8 := (mem_closedBall_zero_iff.mp hy).trans hδ_y_1
    have hy2 : ‖y‖ ≤ α / (8 * Real.pi) := (mem_closedBall_zero_iff.mp hy).trans hδ_y_2
    have h1 : t₂⁻¹ * ‖y‖ ≤ 1 / 8 := by
      calc t₂⁻¹ * ‖y‖ ≤ t₂⁻¹ * (t₂ / 8) := mul_le_mul_of_nonneg_left hy1 (inv_nonneg.mpr ht₂.le)
        _ = (t₂⁻¹ * t₂) / 8 := by ring
        _ = 1 / 8 := by rw [inv_mul_cancel₀ ht₂.ne']
    have h2 : Real.pi / α * ‖y‖ ≤ 1 / 8 := by
      calc Real.pi / α * ‖y‖ ≤ Real.pi / α * (α / (8 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hy2 (div_pos Real.pi_pos hα0).le
        _ = 1 / 8 := by field_simp [hα0.ne', Real.pi_ne_zero]
    rw [add_mul] at hd
    linarith only [hd, h1, h2]
  -- Choose `ρ₁` around `p` so `F z ∈ closedBall sstar (1/8)` and `vslitChartSeam (F z) ∈ closedBall (1/2) (1/4)`
  have hdist_p : 0 < r_surg - dist p z₀ := sub_pos.mpr (mem_ball.mp hp_ball)
  obtain ⟨ρ₁, hρ₁_def⟩ : ∃ r : ℝ, r = min ((r_surg - dist p z₀) / 2) ((1 / 8) / ((KF : ℝ) + 1)) := ⟨_, rfl⟩
  have hρ₁ : 0 < ρ₁ := by rw [hρ₁_def]; exact lt_min (half_pos hdist_p) (div_pos (by norm_num) (by positivity))
  have hρ₁_1 : ρ₁ ≤ (r_surg - dist p z₀) / 2 := by rw [hρ₁_def]; exact min_le_left _ _
  have hρ₁_2 : ρ₁ ≤ (1 / 8) / ((KF : ℝ) + 1) := by rw [hρ₁_def]; exact min_le_right _ _
  have hsub_surg : closedBall p ρ₁ ⊆ ball z₀ r_surg := by
    intro z hz
    rw [mem_ball]
    have h1 : dist z p ≤ (r_surg - dist p z₀) / 2 := (mem_closedBall.mp hz).trans hρ₁_1
    linarith only [h1, hdist_p, dist_triangle z p z₀]
  have hF_in_8 : ∀ z ∈ closedBall p ρ₁, F z ∈ closedBall sstar (1 / 8) := by
    intro z hz
    rw [mem_closedBall, ← hFp]
    have hd := hF_lip.dist_le_mul z (ball_subset_closedBall (hsub_surg hz))
      p (ball_subset_closedBall hp_ball)
    have hzρ : dist z p ≤ (1 / 8) / ((KF : ℝ) + 1) := (mem_closedBall.mp hz).trans hρ₁_2
    calc dist (F z) (F p) ≤ (KF : ℝ) * dist z p := hd
      _ ≤ ((KF : ℝ) + 1) * ((1 / 8) / ((KF : ℝ) + 1)) :=
          mul_le_mul (by linarith only) hzρ dist_nonneg (by positivity)
      _ = 1 / 8 := mul_div_cancel₀ _ (by positivity)
  have hF_in_4 : ∀ z ∈ closedBall p ρ₁, F z ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4) := fun z hz => by
    rw [← hsstar]; exact closedBall_subset_closedBall (by norm_num) (hF_in_8 z hz)
  have hSeam_mem : ∀ z ∈ closedBall p ρ₁, vslitChartSeam (F z) ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4) := by
    intro z hz
    rw [mem_closedBall, ← vslit_chart_seam_at_center, ← hsstar]
    have hd := vslit_chart_seam_lipschitz.dist_le_mul (F z) (hF_in_4 z hz) (((1 / 2 : ℝ) : ℂ) * I)
      (mem_closedBall_self (by norm_num))
    rw [NNReal.coe_ofNat, ← hsstar] at hd
    have h8 : dist (F z) sstar ≤ 1 / 8 := mem_closedBall.mp (hF_in_8 z hz)
    linarith only [hd, h8]
  have hψ₀_lip : LipschitzOnWith (KzC * (2 * KF)) ψ₀ (closedBall p ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm, hψ₀_def]
    dsimp only
    rw [sub_sub_sub_cancel_right]
    have h1 := hzC_lip.dist_le_mul _ (hSeam_mem a ha) _ (hSeam_mem b hb)
    have h2 := vslit_chart_seam_lipschitz.dist_le_mul (F a) (hF_in_4 a ha) (F b) (hF_in_4 b hb)
    have h3 := hF_lip.dist_le_mul a (ball_subset_closedBall (hsub_surg ha))
      b (ball_subset_closedBall (hsub_surg hb))
    rw [dist_eq_norm, dist_eq_norm] at h1 h2 h3
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc ‖zC (vslitChartSeam (F a)) - zC (vslitChartSeam (F b))‖
        ≤ (KzC : ℝ) * ‖vslitChartSeam (F a) - vslitChartSeam (F b)‖ := h1
      _ ≤ (KzC : ℝ) * (2 * ‖F a - F b‖) :=
          mul_le_mul_of_nonneg_left h2 KzC.coe_nonneg
      _ ≤ (KzC : ℝ) * (2 * ((KF : ℝ) * ‖a - b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) KzC.coe_nonneg
      _ = (KzC : ℝ) * (2 * (KF : ℝ)) * ‖a - b‖ := by ring
  -- Shrink `δ_y'` so `φ₀ '' closedBall 0 δ_y' ⊆ closedBall p ρ₁`
  obtain ⟨Kφ, hKφ_def⟩ : ∃ K : ℝ≥0, K = 2 * Ks * 2 * KzCI := ⟨_, rfl⟩
  have hφ₀_lip : LipschitzOnWith Kφ φ₀ (closedBall 0 δ_y) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have haS : vslitChartSeamInv (zCInv a) ∈ closedBall sstar (1 / 2) := by
      rw [mem_closedBall, hsstar, ← vslit_chart_seamInv_at_center]
      have h := vslit_chart_seamInv_lipschitz.dist_le_mul _ (hzCInv_mem a ha) _
        (mem_closedBall_self (by norm_num))
      rw [NNReal.coe_ofNat] at h
      have h1 : dist (zCInv a) ((1 / 2 : ℝ) : ℂ) ≤ 1 / 4 := mem_closedBall.mp (hzCInv_mem a ha)
      linarith only [h, h1]
    have hbS : vslitChartSeamInv (zCInv b) ∈ closedBall sstar (1 / 2) := by
      rw [mem_closedBall, hsstar, ← vslit_chart_seamInv_at_center]
      have h := vslit_chart_seamInv_lipschitz.dist_le_mul _ (hzCInv_mem b hb) _
        (mem_closedBall_self (by norm_num))
      rw [NNReal.coe_ofNat] at h
      have h1 : dist (zCInv b) ((1 / 2 : ℝ) : ℂ) ≤ 1 / 4 := mem_closedBall.mp (hzCInv_mem b hb)
      linarith only [h, h1]
    have haR : rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv a)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      have h1 := norm_sub_norm_le (vslitChartSeamInv (zCInv a)) sstar
      have h2 : ‖vslitChartSeamInv (zCInv a) - sstar‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp haS
      rw [hsstar_norm] at h1
      nlinarith only [ht₂, hr_R, h1, h2]
    have hbR : rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv b)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      have h1 := norm_sub_norm_le (vslitChartSeamInv (zCInv b)) sstar
      have h2 : ‖vslitChartSeamInv (zCInv b) - sstar‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hbS
      rw [hsstar_norm] at h1
      nlinarith only [ht₂, hr_R, h1, h2]
    rw [dist_eq_norm, dist_eq_norm, hφ₀_def]
    dsimp only
    have h1 := tame.inverse_dist haR hbR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := hKs.dist_le_mul (vslitChartSeamInv (zCInv a)) (vslitChartSeamInv (zCInv b))
    have h3 := vslit_chart_seamInv_lipschitz.dist_le_mul _ (hzCInv_mem a ha) _ (hzCInv_mem b hb)
    have h4 := hzCInv_lip.dist_le_mul a ha b hb
    rw [dist_eq_norm, dist_eq_norm] at h2 h3 h4
    rw [hKφ_def]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc ‖ψ (rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv a))) -
          ψ (rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv b)))‖
        ≤ 2 * ‖vslitRotScale α t₂ (vslitChartSeamInv (zCInv a)) -
            vslitRotScale α t₂ (vslitChartSeamInv (zCInv b))‖ := h1
      _ ≤ 2 * ((Ks : ℝ) * ‖vslitChartSeamInv (zCInv a) - vslitChartSeamInv (zCInv b)‖) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (2 * ‖zCInv a - zCInv b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (2 * ((KzCI : ℝ) * ‖a - b‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ = 2 * (Ks : ℝ) * 2 * (KzCI : ℝ) * ‖a - b‖ := by ring
  obtain ⟨δ_y', hδ_y'_def⟩ : ∃ r : ℝ, r = min δ_y (ρ₁ / ((Kφ : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ_y' : 0 < δ_y' := by rw [hδ_y'_def]; exact lt_min hδ_y_pos (div_pos hρ₁ (by positivity))
  have hδ_y'_1 : δ_y' ≤ δ_y := by rw [hδ_y'_def]; exact min_le_left _ _
  have hδ_y'_2 : δ_y' ≤ ρ₁ / ((Kφ : ℝ) + 1) := by rw [hδ_y'_def]; exact min_le_right _ _
  -- Left and right inverses between `ψ₀` and `φ₀`
  have hleft : ∀ z ∈ closedBall p ρ₁, φ₀ (ψ₀ z) = z := by
    intro z hz
    have hF4 : F z ∈ closedBall sstar (1 / 4) :=
      closedBall_subset_closedBall (by norm_num) (hF_in_8 z hz)
    have hzc : zCInv (ψ₀ z) = vslitChartSeam (F z) := by
      rw [hzCInv_def, hψ₀_def, hzC_def]; dsimp only
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_I_im,
        zero_add, sub_zero]
      rw [add_sub_cancel, mul_div_cancel_left₀ _ ht₂.ne',
        vslit_rot_div_mul_inv_div Real.pi_ne_zero hα0.ne']
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [hφ₀_def]; dsimp only
    rw [hzc, vslit_chart_seam_left_inv (by rwa [← hsstar]), hF_apply,
      vslit_rot_scale_right_inv hα0 hα2 ht₂, ← mul_assoc, hrotInv_mul, one_mul]
    exact tame.inverse_left ((closedBall_subset_ball hr_ρ) (ball_subset_closedBall (hsub_surg hz)))
      (hζ_R z (ball_subset_closedBall (hsub_surg hz)))
  have hright : ∀ y ∈ closedBall (0 : ℂ) δ_y', φ₀ y ∈ closedBall p ρ₁ ∧ ψ₀ (φ₀ y) = y := by
    intro y hy
    have hy_orig : y ∈ closedBall (0 : ℂ) δ_y :=
      closedBall_subset_closedBall hδ_y'_1 hy
    have hmem_p : φ₀ y ∈ closedBall p ρ₁ := by
      rw [mem_closedBall, ← hφ₀0]
      have hd := hφ₀_lip.dist_le_mul y hy_orig 0 (mem_closedBall_self hδ_y_pos.le)
      rw [dist_zero_right] at hd
      have hyρ : ‖y‖ ≤ ρ₁ / ((Kφ : ℝ) + 1) :=
        (mem_closedBall_zero_iff.mp hy).trans hδ_y'_2
      calc dist (φ₀ y) (φ₀ 0) ≤ (Kφ : ℝ) * ‖y‖ := hd
        _ ≤ ((Kφ : ℝ) + 1) * (ρ₁ / ((Kφ : ℝ) + 1)) :=
            mul_le_mul (by linarith only) hyρ (norm_nonneg _) (by positivity)
        _ = ρ₁ := mul_div_cancel₀ _ (by positivity)
    refine ⟨hmem_p, ?_⟩
    have hzy := hzCInv_mem y hy_orig
    have hS4 : vslitChartSeamInv (zCInv y) ∈ closedBall sstar (1 / 2) := by
      rw [mem_closedBall, hsstar, ← vslit_chart_seamInv_at_center]
      have h := vslit_chart_seamInv_lipschitz.dist_le_mul _ hzy _ (mem_closedBall_self (by norm_num))
      rw [NNReal.coe_ofNat] at h
      linarith only [h, mem_closedBall.mp hzy]
    have hR1 : rotInv * vslitRotScale α t₂ (vslitChartSeamInv (zCInv y)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      have h1 := norm_sub_norm_le (vslitChartSeamInv (zCInv y)) sstar
      have h2 : ‖vslitChartSeamInv (zCInv y) - sstar‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hS4
      rw [hsstar_norm] at h1
      nlinarith only [ht₂, hr_R, h1, h2]
    have hFφ : F (φ₀ y) = vslitChartSeamInv (zCInv y) := by
      rw [hF_apply, hφ₀_def]; dsimp only
      rw [tame.inverseRight _ hR1, ← mul_assoc, hrot_mul, one_mul,
        vslit_rot_scale_left_inv hα0 hα2 ht₂]
    rw [hψ₀_def]; dsimp only
    rw [hFφ, vslit_chart_seam_right_inv hzy]
    have hy_re : |y.re| ≤ t₂ / 8 :=
      (Complex.abs_re_le_norm y).trans ((mem_closedBall_zero_iff.mp hy_orig).trans hδ_y_1)
    have hy_im : |y.im| ≤ α / (8 * Real.pi) :=
      (Complex.abs_im_le_norm y).trans ((mem_closedBall_zero_iff.mp hy_orig).trans hδ_y_2)
    have hrad_pos : 0 < (s₀ + y.re) / t₂ :=
      div_pos (by linarith only [(abs_le.mp hy_re).1, hs₀, ht₂]) ht₂
    have hφ_b : |Real.pi / α * y.im| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
      calc Real.pi / α * |y.im| ≤ Real.pi / α * (α / (8 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hy_im (div_pos Real.pi_pos hα0).le
        _ = 1 / 8 := by field_simp [hα0.ne', Real.pi_ne_zero]
    have hnorm_zC : ‖zCInv y‖ = (s₀ + y.re) / t₂ := by
      rw [hzCInv_def]; dsimp only
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hrad_pos.le]
    have harg_zC : Complex.arg (zCInv y) = Real.pi / α * y.im := by
      rw [hzCInv_def]; dsimp only
      exact vslit_chart_arg_of_polar hrad_pos
        (by linarith only [(abs_le.mp hφ_b).1, Real.pi_gt_three])
        (by linarith only [(abs_le.mp hφ_b).2, Real.pi_gt_three])
    rw [hzC_def]; dsimp only
    rw [hnorm_zC, harg_zC, mul_div_cancel₀ _ ht₂.ne',
      vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero]
    apply Complex.ext <;> simp
  obtain ⟨ρ₀, ψf, φf, Kψ, hρ₀pos, hρ₀le, hψfeq, hψfLip, hφfLip, hψfp, hleft', hsurj'⟩ :=
    vslit_chart_local_bilipschitz hρ₁ hδ_y' hψ₀p hφ₀0 hψ₀_lip
      (hφ₀_lip.mono (closedBall_subset_closedBall hδ_y'_1)) hleft hright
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
  have hF4 : F z ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4) := by
    rw [← hsstar]; exact closedBall_subset_closedBall (by norm_num) (hF_in_8 z hz1)
  have hSm := hSeam_mem z hz1
  obtain ⟨_, _, hFim⟩ := vslit_chart_seam_double_re_pos hF4
  obtain ⟨hSre, _, _, hSim_iff⟩ := vslit_chart_seam_props hF4
  obtain ⟨w₁, hw₁⟩ : ∃ c : ℂ, c = vslitChartSeam (F z) := ⟨_, rfl⟩
  rw [← hw₁] at hSm hSre hSim_iff
  have hw₁_norm_lo : 1 / 4 ≤ ‖w₁‖ := by
    have hd : ‖w₁ - (1 / 2 : ℝ)‖ ≤ 1 / 4 := mem_closedBall_iff_norm.mp hSm
    have h1 := norm_sub_norm_le ((1 / 2 : ℝ) : ℂ) w₁
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith only [hd, h1]
  have hw₁_norm_hi : ‖w₁‖ ≤ 3 / 4 := by
    have hd : ‖w₁ - (1 / 2 : ℝ)‖ ≤ 1 / 4 := mem_closedBall_iff_norm.mp hSm
    have h1 := norm_add_le (w₁ - (1 / 2 : ℝ)) ((1 / 2 : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith only [hd, h1]
  have ht₂w₁_mem : t₂ * ‖w₁‖ ∈ Ioo 0 t₂ :=
    ⟨mul_pos ht₂ (by linarith only [hw₁_norm_lo]), by nlinarith only [ht₂, hw₁_norm_hi]⟩
  have hθ_w₁ : θt (t₂ * ‖w₁‖) = 0 := by rw [hθt_def]; exact hconst _ ht₂w₁_mem
  have hθ_eq : θ (t₂ * ‖w₁‖) = θ t₂ := by
    have h1 := hθ_w₁
    rw [hθt_def, vslit_rot_theta_of_le θ ht₂w₁_mem.2.le] at h1
    linarith only [h1]
  obtain ⟨y, hy⟩ : ∃ c : ℂ, c = ψ₀ z := ⟨_, rfl⟩
  have hsy_eq : (s₀ : ℂ) + y = zC w₁ := by rw [hy, hψ₀_def, hw₁]; dsimp only; rw [add_sub_cancel]
  have hsy_re : ((s₀ : ℂ) + y).re = t₂ * ‖w₁‖ := by rw [hsy_eq, hzC_def]; simp
  have hsy_im : ((s₀ : ℂ) + y).im = α / Real.pi * Complex.arg w₁ := by rw [hsy_eq, hzC_def]; simp
  have hy_im_eq : y.im = α / Real.pi * Complex.arg w₁ := by
    have h1 := hsy_im; rwa [Complex.add_im, Complex.ofReal_im, zero_add] at h1
  have hpol_eq : polarChart θ ((s₀ : ℂ) + y) =
      rotInv * ((t₂ * ‖w₁‖ : ℝ) * exp (((α / Real.pi * Complex.arg w₁ : ℝ) : ℂ) * I)) := by
    rw [polarChart, branchPolar, hsy_re, hsy_im, hθ_eq, hrotInv_def, vslitExchRotInv]
    rw [show ((θ t₂ + α / Real.pi * Complex.arg w₁ : ℝ) : ℂ) * I =
      (θ t₂ : ℂ) * I + ((α / Real.pi * Complex.arg w₁ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    push_cast; ring
  have hy_im_iff : 0 ≤ y.im ↔ 0 ≤ (F z).re := by
    rw [hy_im_eq, mul_nonneg_iff_of_pos_left (div_pos hα0 Real.pi_pos),
      Complex.arg_nonneg_iff, hSim_iff]
  have hv_model : vslitExchV u ζ ψ θ wrot α t₂ R z = vslitRotWUp U₀ wrot α θt t₂ (tubeVSlitModel (F z)) := by
    rw [vslitExchV, ← hU₀_def, ← hθt_def, ← hF_def, vslitRotComp, vslitChartHalfGlue]
    rw [ite_eq_left (by linarith only [hFim])]
  rw [hv_model, vslit_chart_seam_eq_model hF4, ← hw₁, hψeq, ← hy, ← hs₀]
  by_cases hre : 0 ≤ (F z).re
  · have hyim : 0 ≤ y.im := hy_im_iff.mpr hre
    have hw₁im : 0 ≤ w₁.im := hSim_iff.mpr hre
    have hg : vslitRotGUp α θt t₂ w₁ = w₁.im := by
      unfold vslitRotGUp; rw [hθ_w₁]; simp
    have hscR : vslitRotScale α t₂ w₁ ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hw₁_norm_hi]
    rw [ite_eq_left hre, ite_eq_left hyim, vslitRotWUp,
      ite_eq_right (fun h => not_lt.mpr (by rw [hg]; exact hw₁im) h.2)]
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hscR, vslitRotScale,
      vslit_chart_sector_upper α hw₁im, tame.chart, hpol_eq]
    congr 2; push_cast; ring
  · have hyim : ¬ 0 ≤ y.im := fun h => hre (hy_im_iff.mp h)
    have hw₁im : w₁.im < 0 := not_le.mp fun h => hre (hSim_iff.mp h)
    have hneg_im : 0 < (-w₁).im := by simp; linarith only [hw₁im]
    have hg : vslitRotGUp α θt t₂ (-w₁) = (-w₁).im := by
      unfold vslitRotGUp; rw [norm_neg, hθ_w₁]; simp
    have hscR : vslitRotScale α t₂ (-w₁) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, vslit_rot_scale_norm α ht₂.le, norm_neg]
      nlinarith only [ht₂, hr_R, hw₁_norm_hi]
    have harg_neg : Complex.arg (-w₁) = Complex.arg w₁ + Real.pi := by
      have ha1 : |Complex.arg w₁| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hSre)
      have ha_neg : Complex.arg w₁ < 0 := Complex.arg_neg_iff.mpr hw₁im
      have hpol : -w₁ = (‖w₁‖ : ℂ) * exp (((Complex.arg w₁ + Real.pi : ℝ) : ℂ) * I) := by
        rw [show ((Complex.arg w₁ + Real.pi : ℝ) : ℂ) * I =
            (Complex.arg w₁ : ℂ) * I + Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg,
          Complex.norm_mul_exp_arg_mul_I]
      rw [hpol]
      exact vslit_chart_arg_of_polar (by linarith only [hw₁_norm_lo])
        (by linarith only [(abs_lt.mp ha1).1, Real.pi_pos])
        (by linarith only [ha_neg])
    rw [ite_eq_right hre, ite_eq_right hyim, vslitRotWUp,
      ite_eq_right (fun h => not_lt.mpr (by rw [hg]; exact hneg_im.le) h.2)]
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hscR, vslitRotScale,
      vslit_chart_sector_upper α hneg_im.le, norm_neg, harg_neg,
      mul_add, div_mul_cancel₀ _ Real.pi_ne_zero,
      show ((α / Real.pi * Complex.arg w₁ + α : ℝ) : ℂ) * I =
        ((α / Real.pi * Complex.arg w₁ : ℝ) : ℂ) * I + (α : ℂ) * I by push_cast; ring,
      Complex.exp_add, hwexp, tame.chart', hpol_eq]
    congr 2; push_cast; ring

end FoldCasesConst

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vslit_exch_fold_const
