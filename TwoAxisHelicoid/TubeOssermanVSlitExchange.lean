import TwoAxisHelicoid.TubeOssermanVSlitFoldConst

/-!
# V-slit exchange competitor on a general tame double-point arc

Assembles `tube_vslit_exchange_competitor` from `TwoAxisHelicoid/TubeOssermanVSlitLipschitz.lean`,
`TwoAxisHelicoid/TubeOssermanVSlitFoldPos.lean`, `TwoAxisHelicoid/TubeOssermanVSlitFoldNeg.lean`,
and `TwoAxisHelicoid/TubeOssermanVSlitFoldConst.lean`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

/-! ### Main V-slit exchange theorem -/

section MainExchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

/-- **Non-degenerate equal-area V-slit exchange competitor on a tame double-point arc.**
Produces every non-`FoldModel` hypothesis required by `fold_rounding_competitor` and
`tube_morrey_lip_fold_contradiction` directly from `OssermanArcDatum` + `tube_arc_tame_datum`. -/
theorem tube_vslit_exchange_competitor
    (gL gA : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {K : ℝ≥0}
    (huL : ∀ z z', riemannianEDistOf gL (u z) (u z') ≤ (K : ℝ≥0∞) * edist z z')
    (huA : ∀ z z', riemannianEDistOf gA (u z) (u z') ≤ (K : ℝ≥0∞) * edist z z')
    {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {wrot : ℂ} {ρ R : ℝ}
    (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂)
    (tame : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R)
    (doubleU : ∀ s ∈ Icc 0 t₁, u (γ s) = u (γ' s)) :
    ∃ (r_surg : ℝ) (v : ℂ → M) (L₀ : ℝ≥0) (s₀ : ℝ) (p : ℂ) (ρ₀ : ℝ) (ψf φf : ℂ → ℂ) (Kψ : ℝ≥0),
      0 < r_surg ∧ ‖z₀‖ + r_surg < 1 ∧
      (∀ z ∈ closedBall z₀ r_surg, ∀ z' ∈ closedBall z₀ r_surg,
        riemannianEDistOf gL (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z') ∧
      (∀ z ∈ sphere z₀ r_surg, v z = u z) ∧
      (∀ z ∈ closedBall z₀ r_surg, ∃ w ∈ closedBall z₀ r_surg, v z = u w) ∧
      riemannianArea gA v (closedBall z₀ r_surg) = riemannianArea gA u (closedBall z₀ r_surg) ∧
      s₀ ∈ Ioo 0 t₁ ∧ γ s₀ ∈ ball (0 : ℂ) 1 ∧ γ' s₀ ∈ ball (0 : ℂ) 1 ∧
      0 < ρ₀ ∧ 0 < Kψ ∧ closedBall p ρ₀ ⊆ ball z₀ r_surg ∧
      (LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
        (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧
        ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀) ∧
      ∀ z ∈ closedBall p ρ₀,
        v z = if 0 ≤ (ψf z).im then u (τ₁ (s₀ + ψf z)) else u (τ₂ (s₀ + ψf z)) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = vslitChartAngle wrot := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact vslit_chart_angle_pos tame.rotation tame.unit
  have hα2 : α < 2 * Real.pi := by rw [hα]; exact vslit_chart_angle_lt tame.rotation tame.unit
  have hwexp : exp ((α : ℂ) * I) = wrot := by rw [hα]; exact vslit_chart_angle_exp tame.unit
  have hρ_pos : 0 < ρ := by linarith only [tame.positiveR, tame.rootRadius]
  -- Surgery radius `r_surg`
  obtain ⟨r_surg, hr_surg_def⟩ : ∃ x : ℝ, x = min ((1 - ‖z₀‖) / 2) (min (ρ / 2) (R / 2)) := ⟨_, rfl⟩
  have hr_surg : 0 < r_surg := by
    rw [hr_surg_def]
    exact lt_min (half_pos (sub_pos.mpr hz₀_lt)) (lt_min (half_pos hρ_pos) (half_pos tame.positiveR))
  have hbr : ‖z₀‖ + r_surg < 1 := by
    have h1 : r_surg ≤ (1 - ‖z₀‖) / 2 := by rw [hr_surg_def]; exact min_le_left _ _
    linarith only [h1, hz₀_lt]
  have hr_ρ : r_surg < ρ := by
    have h1 : r_surg ≤ ρ / 2 := by rw [hr_surg_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, hρ_pos]
  have hr_R2 : r_surg ≤ R / 2 := by
    rw [hr_surg_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hζ_R : ∀ z ∈ closedBall z₀ r_surg, ζ z ∈ closedBall (0 : ℂ) R := by
    intro z hz
    have h1 := (tame.root_dist ((closedBall_subset_ball hr_ρ) hz) (mem_ball_self hρ_pos)).1
    rw [tame.rootZero, sub_zero] at h1
    rw [mem_closedBall_zero_iff]
    have h2 : ‖z - z₀‖ ≤ r_surg := mem_closedBall_iff_norm.mp hz
    linarith only [h1, h2, hr_R2, tame.positiveR]
  -- Choose `t₂ ∈ (0, t₁]` small enough for all bounds
  obtain ⟨Kθ, hKθ⟩ := tame.angleTame
  obtain ⟨Kθ', hKθ'_def⟩ : ∃ x : ℝ, x = max Kθ 0 := ⟨_, rfl⟩
  have hKθ'_nn : 0 ≤ Kθ' := by rw [hKθ'_def]; exact le_max_right _ _
  have hKθ'_ge : Kθ ≤ Kθ' := by rw [hKθ'_def]; exact le_max_left _ _
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ x : ℝ, x = min (α / 4) ((2 * Real.pi - α) / 4) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀_def]; exact lt_min (by positivity) (div_pos (sub_pos.mpr hα2) (by norm_num))
  obtain ⟨t₂, ht₂_def⟩ : ∃ x : ℝ, x = min t₁ (min (r_surg / 7) (δ₀ / (2 * Kθ' + 1))) := ⟨_, rfl⟩
  have ht₂ : 0 < t₂ := by
    rw [ht₂_def]
    exact lt_min datum.positive (lt_min (div_pos hr_surg (by norm_num)) (div_pos hδ₀ (by positivity)))
  have ht₂le : t₂ ≤ t₁ := by rw [ht₂_def]; exact min_le_left _ _
  have ht₂_7 : t₂ ≤ r_surg / 7 := by rw [ht₂_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ht₂_δ : t₂ ≤ δ₀ / (2 * Kθ' + 1) := by rw [ht₂_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h6t₂ : 6 * t₂ < r_surg := by linarith only [ht₂_7, hr_surg]
  have h3t₂_half : 3 * t₂ < r_surg / 2 := by linarith only [ht₂_7, hr_surg]
  have h3t₂_R : 3 * t₂ < R := by linarith only [h3t₂_half, hr_R2, tame.positiveR]
  -- Angle shift `θt := vslitRotTheta θ t₂` and top-level defs `rot`, `rotInv`, `U₀`, `F`, `v`
  obtain ⟨rot, hrot_def⟩ : ∃ c : ℂ, c = vslitExchRot θ t₂ := ⟨_, rfl⟩
  obtain ⟨rotInv, hrotInv_def⟩ : ∃ c : ℂ, c = vslitExchRotInv θ t₂ := ⟨_, rfl⟩
  obtain ⟨θt, hθt_def⟩ : ∃ f : ℝ → ℝ, f = vslitRotTheta θ t₂ := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀_def⟩ : ∃ f : ℂ → M, f = vslitExchU0 u ψ θ t₂ R := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ f : ℂ → ℂ, f = vslitExchF ζ θ α t₂ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ f : ℂ → M, f = vslitExchV u ζ ψ θ wrot α t₂ R := ⟨_, rfl⟩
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
  have hU₀_apply : ∀ lam, U₀ lam = u (ψ (rotInv * vslitExchRetract R lam)) := fun lam => by
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
  have hv_apply : ∀ z, v z = vslitRotComp U₀ wrot α θt t₂ (F z) := fun z => by
    rw [hv_def, vslitExchV, ← hU₀_def, ← hθt_def, ← hF_def]
  have hv_comp : v = vslitRotComp U₀ wrot α θt t₂ ∘ F := funext hv_apply
  have hθcont : ContinuousOn θt (Ici 0) := by
    rw [hθt_def]
    exact vslit_rot_theta_continuousOn ht₂ (tame.angleCont.mono (Icc_subset_Icc_right ht₂le))
  have hθend : ∀ s : ℝ, t₂ ≤ s → θt s = 0 := fun s hs => by
    rw [hθt_def]; exact vslit_rot_theta_of_ge θ hs
  have hsmall : ∀ s : ℝ, 0 ≤ s → |θt s| < min (α / 4) ((2 * Real.pi - α) / 4) := by
    intro s hs
    rw [← hδ₀_def]
    by_cases hst : s ≤ t₂
    · rw [hθt_def, vslit_rot_theta_of_le θ hst]
      have h1 : |θ s - θ 0| ≤ Kθ' * s :=
        (hKθ s ⟨hs, hst.trans ht₂le⟩).trans (mul_le_mul_of_nonneg_right hKθ'_ge hs)
      have h2 : |θ t₂ - θ 0| ≤ Kθ' * t₂ :=
        (hKθ t₂ ⟨ht₂.le, ht₂le⟩).trans (mul_le_mul_of_nonneg_right hKθ'_ge ht₂.le)
      have h3 : |θ s - θ t₂| ≤ |θ s - θ 0| + |θ t₂ - θ 0| := by
        have htri := abs_sub_le (θ s) (θ 0) (θ t₂)
        rwa [abs_sub_comm (θ 0) (θ t₂)] at htri
      have h4 : Kθ' * s ≤ Kθ' * t₂ := mul_le_mul_of_nonneg_left hst hKθ'_nn
      have h5 : (2 * Kθ' + 1) * t₂ ≤ δ₀ := by
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kθ' + 1)).mp ht₂_δ
        linarith only [hmul]
      linarith only [h1, h2, h3, h4, h5, ht₂]
    · rw [hθt_def, vslit_rot_theta_of_ge θ (le_of_not_ge hst), abs_zero]; exact hδ₀
  have hsmall_raw : ∀ s : ℝ, 0 ≤ s → |vslitRotTheta θ t₂ s| < min (α / 4) ((2 * Real.pi - α) / 4) := by
    rw [← hθt_def]; exact hsmall
  -- `U₀` is globally Lipschitz in both `gL` and `gA`
  have hU₀_lip : ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M),
      (∀ z z', riemannianEDistOf g (u z) (u z') ≤ (K : ℝ≥0∞) * edist z z') →
      ∀ x y, riemannianEDistOf g (U₀ x) (U₀ y) ≤ ((K * 2 : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro g hg x y
    have hxR : rotInv * vslitExchRetract R x ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul]
      exact mem_closedBall_zero_iff.mp (vslit_exch_retract_mem tame.positiveR x)
    have hyR : rotInv * vslitExchRetract R y ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul]
      exact mem_closedBall_zero_iff.mp (vslit_exch_retract_mem tame.positiveR y)
    have h1 := tame.inverse_dist hxR hyR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := (vslit_exch_retract_lipschitz tame.positiveR).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h2
    have h3 : edist (ψ (rotInv * vslitExchRetract R x)) (ψ (rotInv * vslitExchRetract R y)) ≤
        (2 : ℝ≥0∞) * edist x y := by
      have hn : ‖ψ (rotInv * vslitExchRetract R x) - ψ (rotInv * vslitExchRetract R y)‖ ≤
          ((2 : ℝ≥0) : ℝ) * ‖x - y‖ := by
        rw [NNReal.coe_ofNat]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      exact_mod_cast tube_vslit_edist_of_norm hn
    rw [hU₀_apply, hU₀_apply]
    calc riemannianEDistOf g (u (ψ (rotInv * vslitExchRetract R x)))
          (u (ψ (rotInv * vslitExchRetract R y)))
        ≤ (K : ℝ≥0∞) * edist (ψ (rotInv * vslitExchRetract R x))
            (ψ (rotInv * vslitExchRetract R y)) := hg _ _
      _ ≤ (K : ℝ≥0∞) * ((2 : ℝ≥0∞) * edist x y) := by gcongr
      _ = ((K * 2 : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
  have hdouble : ∀ s ∈ Icc 0 t₂, U₀ ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) =
      U₀ (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))) := by
    intro s hs
    have h1R : (s : ℂ) * exp (((θt s : ℝ) : ℂ) * I) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hs.1]
      linarith only [hs.2, ht₂, h3t₂_R]
    have h2R : wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, tame.unit, one_mul]
      exact mem_closedBall_zero_iff.mp h1R
    have hexp : rotInv * exp (((θt s : ℝ) : ℂ) * I) = exp ((θ s : ℂ) * I) := by
      rw [hrotInv_def, vslitExchRotInv, hθt_def, vslit_rot_theta_of_le θ hs.2, ← Complex.exp_add]
      congr 1; push_cast; ring
    have he1 : rotInv * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I)) = branchPolar s (θ s) := by
      rw [branchPolar, ← hexp]; ring
    have he2 : rotInv * (wrot * ((s : ℂ) * exp (((θt s : ℝ) : ℂ) * I))) =
        wrot * branchPolar s (θ s) := by
      rw [branchPolar, ← hexp]; ring
    rw [hU₀_apply, hU₀_apply, vslit_exch_retract_of_mem tame.positiveR h1R,
      vslit_exch_retract_of_mem tame.positiveR h2R, he1, he2, ← tame.arc s, ← tame.arc' s]
    exact doubleU s ⟨hs.1, hs.2.trans ht₂le⟩
  obtain ⟨Ks, hKs⟩ := vslit_rot_scale_lipschitz hα0 hα2 ht₂
  obtain ⟨Ki, hKi⟩ := vslit_rot_scaleInv_lipschitz hα0 hα2 ht₂
  -- `F` is Lipschitz on `closedBall z₀ r_surg`
  have hF_lip : LipschitzOnWith (Ki * (3 / 2 : ℝ≥0)) F (closedBall z₀ r_surg) := by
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
  -- `v` is Lipschitz on `closedBall z₀ r_surg` in `gL`
  have hcompLipL := vslit_rot_comp_lipschitz gL (hU₀_lip gL huL) hα0 hα2 ht₂ hwexp tame.unit
    hθcont hθend hsmall hdouble hKs
  obtain ⟨L₀, hL₀_def⟩ : ∃ L : ℝ≥0, L = ((K * 2) * Ks * 3) * (Ki * (3 / 2 : ℝ≥0)) := ⟨_, rfl⟩
  have hvL : ∀ z ∈ closedBall z₀ r_surg, ∀ z' ∈ closedBall z₀ r_surg,
      riemannianEDistOf gL (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z' := by
    intro z hz z' hz'
    rw [hv_apply, hv_apply]
    calc riemannianEDistOf gL (vslitRotComp U₀ wrot α θt t₂ (F z))
          (vslitRotComp U₀ wrot α θt t₂ (F z'))
        ≤ ((((K * 2) * Ks) * 3 : ℝ≥0) : ℝ≥0∞) * edist (F z) (F z') := hcompLipL (F z) (F z')
      _ ≤ ((((K * 2) * Ks) * 3 : ℝ≥0) : ℝ≥0∞) * (((Ki * (3 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * edist z z') := by
          gcongr; exact hF_lip hz hz'
      _ = (L₀ : ℝ≥0∞) * edist z z' := by rw [hL₀_def]; push_cast; ring
  -- Helper: where `3 * t₂ ≤ ‖ζ z‖`, `v z = u z`
  have hv_eq_u : ∀ z ∈ closedBall z₀ r_surg, 3 * t₂ ≤ ‖ζ z‖ → v z = u z := by
    intro z hz h3
    have hF3 : 3 ≤ ‖F z‖ := by
      rw [hF_apply, vslit_rot_scaleInv_norm α ht₂.le, norm_mul, hrotn, one_mul, le_div_iff₀ ht₂]
      linarith only [h3]
    rw [hv_apply, vslit_rot_comp_of_three_le hF3, hF_apply, hU₀_apply,
      vslit_rot_scale_right_inv hα0 hα2 ht₂]
    have hR : rot * ζ z ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotn, one_mul]
      exact mem_closedBall_zero_iff.mp (hζ_R z hz)
    rw [vslit_exch_retract_of_mem tame.positiveR hR, ← mul_assoc, hrotInv_mul, one_mul,
      tame.inverse_left ((closedBall_subset_ball hr_ρ) hz) (hζ_R z hz)]
  -- Boundary agreement on `sphere z₀ r_surg`
  have heq : ∀ z ∈ sphere z₀ r_surg, v z = u z := by
    intro z hz
    have h1 := (tame.root_dist ((closedBall_subset_ball hr_ρ) (sphere_subset_closedBall hz))
      (mem_ball_self hρ_pos)).2
    rw [tame.rootZero, sub_zero, show ‖z - z₀‖ = r_surg by rwa [mem_sphere, dist_eq_norm] at hz] at h1
    exact hv_eq_u z (sphere_subset_closedBall hz) (by linarith only [h1, h3t₂_half])
  -- Image stays inside `u '' closedBall z₀ r_surg`
  have himage : ∀ z ∈ closedBall z₀ r_surg, ∃ w ∈ closedBall z₀ r_surg, v z = u w := by
    intro z hz
    by_cases h3 : 3 * t₂ ≤ ‖ζ z‖
    · exact ⟨z, hz, hv_eq_u z hz h3⟩
    · have hF3 : F z ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff, hF_apply, vslit_rot_scaleInv_norm α ht₂.le, norm_mul, hrotn,
          one_mul, div_le_iff₀ ht₂]
        linarith only [not_le.mp h3]
      obtain ⟨lam, hlam, hvlam⟩ := vslit_rot_comp_image (U₀ := U₀) (θt := θt) ht₂ tame.unit hF3
      have hlamR : lam ∈ closedBall (0 : ℂ) R :=
        closedBall_subset_closedBall h3t₂_R.le hlam
      have hrlamR : rotInv * lam ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul]
        exact mem_closedBall_zero_iff.mp hlamR
      refine ⟨ψ (rotInv * lam), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have h1 := tame.inverseNear _ hrlamR
        rw [norm_mul, hrotInvn, one_mul] at h1
        linarith only [h1, mem_closedBall_zero_iff.mp hlam, h6t₂]
      · rw [hv_apply, hvlam, hU₀_apply, vslit_exch_retract_of_mem tame.positiveR hlamR]
  -- Exact area equality on `closedBall z₀ r_surg` in `gA`
  have hsameArea : riemannianArea gA v (closedBall z₀ r_surg) =
      riemannianArea gA u (closedBall z₀ r_surg) := by
    have hnullArc := vslit_exch_null_arc datum tame ht₂ ht₂le
    rw [← hθt_def] at hnullArc
    have hrotArea := vslit_rot_comp_area gA (hU₀_lip gA huA) hα0 hα2 ht₂ hwexp tame.unit
      hθcont hθend hsmall hdouble hnullArc
    have hcompLipA := vslit_rot_comp_lipschitz gA (hU₀_lip gA huA) hα0 hα2 ht₂ hwexp tame.unit
      hθcont hθend hsmall hdouble hKs
    set Ωin : Set ℂ := {z ∈ ball z₀ r_surg | ‖ζ z‖ < 3 * t₂}
    set Ωout : Set ℂ := {z ∈ ball z₀ r_surg | 3 * t₂ < ‖ζ z‖}
    have hζcont : ContinuousOn ζ (ball z₀ ρ) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := (3 / 2 : ℝ≥0)) fun a ha b hb => ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm, show ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 by norm_num]
      exact (tame.root_dist ha hb).1
    have hζcont_ball : ContinuousOn (fun z => ‖ζ z‖) (ball z₀ r_surg) :=
      continuous_norm.comp_continuousOn (hζcont.mono (ball_subset_ball hr_ρ.le))
    have hΩin_open : IsOpen Ωin :=
      hζcont_ball.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hΩout_open : IsOpen Ωout :=
      hζcont_ball.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    -- Nullity of the separating level set `{z ∈ ball z₀ r_surg | ‖ζ z‖ = 3 * t₂}`
    have hnullSep : volume {z ∈ ball z₀ r_surg | ‖ζ z‖ = 3 * t₂} = 0 := by
      have hsub : {z ∈ ball z₀ r_surg | ‖ζ z‖ = 3 * t₂} ⊆
          (fun w => ψ (vslitExchRetract R w)) '' sphere (0 : ℂ) (3 * t₂) := by
        rintro z ⟨hzb, hzn⟩
        refine ⟨ζ z, mem_sphere_zero_iff_norm.mpr hzn, ?_⟩
        dsimp only
        rw [vslit_exch_retract_of_mem tame.positiveR (hζ_R z (ball_subset_closedBall hzb))]
        exact tame.inverse_left ((ball_subset_ball hr_ρ.le) hzb) (hζ_R z (ball_subset_closedBall hzb))
      have hψretLip : LipschitzWith 2 (fun w => ψ (vslitExchRetract R w)) := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
        have h1 := tame.inverse_dist (vslit_exch_retract_mem tame.positiveR a)
          (vslit_exch_retract_mem tame.positiveR b)
        have h2 := (vslit_exch_retract_lipschitz tame.positiveR).dist_le_mul a b
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      exact measure_mono_null hsub
        (volume_image_eq_zero_of_lipschitz hψretLip (Measure.addHaar_sphere volume 0 (3 * t₂)))
    have haeSplit : ball z₀ r_surg =ᵐ[volume] Ωin ∪ Ωout := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnullSep] with z hz
      constructor
      · intro hzb
        have hne : ‖ζ z‖ ≠ 3 * t₂ := fun h => hz ⟨hzb, h⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hzb, hlt⟩
        · exact Or.inr ⟨hzb, hgt⟩
      · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint Ωin Ωout := Set.disjoint_left.mpr fun z h1 h2 => by linarith only [h1.2, h2.2]
    -- `F` maps `Ωin` bi-Lipschitzly onto `ball 0 3`
    have hF_img : F '' Ωin = ball (0 : ℂ) 3 := by
      ext s
      constructor
      · rintro ⟨z, ⟨_, hzn⟩, rfl⟩
        rw [mem_ball_zero_iff, hF_apply, vslit_rot_scaleInv_norm α ht₂.le, norm_mul, hrotn,
          one_mul, div_lt_iff₀ ht₂]
        linarith only [hzn]
      · intro hs
        have hsn : ‖s‖ < 3 := mem_ball_zero_iff.mp hs
        set lam : ℂ := vslitRotScale α t₂ s
        have hlamn : ‖lam‖ < 3 * t₂ := by
          rw [vslit_rot_scale_norm α ht₂.le]; nlinarith only [ht₂, hsn]
        have hrlamR : rotInv * lam ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul]; linarith only [hlamn, h3t₂_R]
        refine ⟨ψ (rotInv * lam), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have h1 := tame.inverseNear _ hrlamR
          rw [norm_mul, hrotInvn, one_mul] at h1
          linarith only [h1, hlamn, h6t₂]
        · rw [tame.inverseRight _ hrlamR, norm_mul, hrotInvn, one_mul]; exact hlamn
        · rw [hF_apply, tame.inverseRight _ hrlamR, ← mul_assoc, hrot_mul, one_mul,
            vslit_rot_scale_left_inv hα0 hα2 ht₂]
    have hF_rev : ∀ x ∈ Ωin, ∀ y ∈ Ωin,
        edist x y ≤ ((2 * Ks : ℝ≥0) : ℝ≥0∞) * edist (F x) (F y) := by
      intro x hx y hy
      have hxρ : x ∈ ball z₀ ρ := (ball_subset_ball hr_ρ.le) hx.1
      have hyρ : y ∈ ball z₀ ρ := (ball_subset_ball hr_ρ.le) hy.1
      have h1 := (tame.root_dist hxρ hyρ).2
      have hsc : ∀ z, vslitRotScale α t₂ (F z) = rot * ζ z := fun z => by
        rw [hF_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂]
      have h2 := hKs.dist_le_mul (F x) (F y)
      rw [dist_eq_norm, dist_eq_norm, hsc, hsc, ← mul_sub, norm_mul, hrotn, one_mul] at h2
      have hnorm : ‖x - y‖ ≤ ((2 * Ks : ℝ≥0) : ℝ) * ‖F x - F y‖ := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      exact_mod_cast tube_vslit_edist_of_norm hnorm
    -- Transport area of `v` and `u` on `Ωin` to `ball 0 3`
    have hArea_v_in : riemannianArea gA v Ωin =
        riemannianArea gA (vslitRotComp U₀ wrot α θt t₂) (ball 0 3) := by
      rw [hv_comp]
      have h := riemannianArea_precomp_on gA hcompLipA hΩin_open
        (hF_lip.mono (fun z hz => ball_subset_closedBall hz.1)) hF_rev
      rwa [hF_img] at h
    have hUsLipA : ∀ x y, riemannianEDistOf gA ((U₀ ∘ vslitRotScale α t₂) x)
        ((U₀ ∘ vslitRotScale α t₂) y) ≤ (((K * 2) * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by
      intro x y
      calc riemannianEDistOf gA (U₀ (vslitRotScale α t₂ x)) (U₀ (vslitRotScale α t₂ y))
          ≤ ((K * 2 : ℝ≥0) : ℝ≥0∞) * edist (vslitRotScale α t₂ x) (vslitRotScale α t₂ y) :=
            hU₀_lip gA huA _ _
        _ ≤ ((K * 2 : ℝ≥0) : ℝ≥0∞) * ((Ks : ℝ≥0∞) * edist x y) := by gcongr; exact hKs x y
        _ = (((K * 2) * Ks : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; ring
    have hu_eq_UsF : ∀ z ∈ Ωin, u z = (U₀ ∘ vslitRotScale α t₂) (F z) := by
      intro z hz
      dsimp only [Function.comp_apply]
      rw [hF_apply, hU₀_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂]
      have hR : rot * ζ z ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, hrotn, one_mul]; linarith only [hz.2, h3t₂_R]
      rw [vslit_exch_retract_of_mem tame.positiveR hR, ← mul_assoc, hrotInv_mul, one_mul,
        tame.inverse_left ((ball_subset_ball hr_ρ.le) hz.1) (hζ_R z (ball_subset_closedBall hz.1))]
    have hArea_u_in : riemannianArea gA u Ωin =
        riemannianArea gA (U₀ ∘ vslitRotScale α t₂) (ball 0 3) := by
      rw [riemannianArea_congr_on_open gA hΩin_open hu_eq_UsF]
      have h := riemannianArea_precomp_on gA hUsLipA hΩin_open
        (hF_lip.mono (fun z hz => ball_subset_closedBall hz.1)) hF_rev
      rwa [hF_img] at h
    have hArea_in_eq : riemannianArea gA v Ωin = riemannianArea gA u Ωin := by
      rw [hArea_v_in, hArea_u_in, ← riemannianArea_closedBall_eq_ball,
        ← riemannianArea_closedBall_eq_ball, hrotArea]
    have hArea_out_eq : riemannianArea gA v Ωout = riemannianArea gA u Ωout :=
      riemannianArea_congr_on_open gA hΩout_open fun z hz =>
        hv_eq_u z (ball_subset_closedBall hz.1) hz.2.le
    -- Integrability on `ball z₀ r_surg` via global extension of `v` (using `vslitExchRetract` on `z - z₀`)
    let vExt : ℂ → M := fun z => v (z₀ + vslitExchRetract r_surg (z - z₀))
    have hvExt_eq : ∀ z ∈ ball z₀ r_surg, vExt z = v z := by
      intro z hz
      dsimp only [vExt]
      have hsub : z - z₀ ∈ closedBall (0 : ℂ) r_surg :=
        mem_closedBall_zero_iff.mpr (mem_closedBall_iff_norm.mp (ball_subset_closedBall hz))
      rw [vslit_exch_retract_of_mem hr_surg hsub, add_sub_cancel]
    have hvExt_lip : ∀ x y, riemannianEDistOf gA (vExt x) (vExt y) ≤ (L₀ : ℝ≥0∞) * edist x y := by
      intro x y
      have hx : z₀ + vslitExchRetract r_surg (x - z₀) ∈ closedBall z₀ r_surg := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp (vslit_exch_retract_mem hr_surg (x - z₀))
      have hy : z₀ + vslitExchRetract r_surg (y - z₀) ∈ closedBall z₀ r_surg := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp (vslit_exch_retract_mem hr_surg (y - z₀))
      have hret : edist (z₀ + vslitExchRetract r_surg (x - z₀))
          (z₀ + vslitExchRetract r_surg (y - z₀)) ≤ edist x y := by
        have h1 := (vslit_exch_retract_lipschitz hr_surg) (x - z₀) (y - z₀)
        rw [ENNReal.coe_one, one_mul] at h1
        simpa only [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right] using h1
      dsimp only [vExt]
      rw [hv_apply, hv_apply]
      calc riemannianEDistOf gA (vslitRotComp U₀ wrot α θt t₂ (F (z₀ + vslitExchRetract r_surg (x - z₀))))
            (vslitRotComp U₀ wrot α θt t₂ (F (z₀ + vslitExchRetract r_surg (y - z₀))))
          ≤ ((((K * 2) * Ks) * 3 : ℝ≥0) : ℝ≥0∞) *
              edist (F (z₀ + vslitExchRetract r_surg (x - z₀)))
                (F (z₀ + vslitExchRetract r_surg (y - z₀))) := hcompLipA _ _
        _ ≤ ((((K * 2) * Ks) * 3 : ℝ≥0) : ℝ≥0∞) *
              (((Ki * (3 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) *
                edist (z₀ + vslitExchRetract r_surg (x - z₀))
                  (z₀ + vslitExchRetract r_surg (y - z₀))) := by gcongr; exact hF_lip hx hy
        _ ≤ ((((K * 2) * Ks) * 3 : ℝ≥0) : ℝ≥0∞) *
              (((Ki * (3 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * edist x y) := by gcongr
        _ = (L₀ : ℝ≥0∞) * edist x y := by rw [hL₀_def]; push_cast; ring
    have hfin : IsFiniteMeasure (volume.restrict (ball z₀ r_surg)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hIvExt := integrableOn_riemannianAreaDensity_of_lipschitz gA hvExt_lip (ball z₀ r_surg)
    have hIu := integrableOn_riemannianAreaDensity_of_lipschitz gA huA (ball z₀ r_surg)
    have hArea_v_ext : riemannianArea gA v (ball z₀ r_surg) =
        riemannianArea gA vExt (ball z₀ r_surg) :=
      riemannianArea_congr_on_open gA isOpen_ball fun z hz => (hvExt_eq z hz).symm
    have hArea_v_in_ext : riemannianArea gA vExt Ωin = riemannianArea gA v Ωin :=
      riemannianArea_congr_on_open gA hΩin_open fun z hz => hvExt_eq z hz.1
    have hArea_v_out_ext : riemannianArea gA vExt Ωout = riemannianArea gA v Ωout :=
      riemannianArea_congr_on_open gA hΩout_open fun z hz => hvExt_eq z hz.1
    rw [riemannianArea_closedBall_eq_ball, riemannianArea_closedBall_eq_ball, hArea_v_ext]
    unfold riemannianArea
    rw [setIntegral_congr_set haeSplit, setIntegral_union hdisj hΩout_open.measurableSet
      (hIvExt.mono_set fun _ h => h.1) (hIvExt.mono_set fun _ h => h.1)]
    rw [setIntegral_congr_set haeSplit, setIntegral_union hdisj hΩout_open.measurableSet
      (hIu.mono_set fun _ h => h.1) (hIu.mono_set fun _ h => h.1)]
    change riemannianArea gA vExt Ωin + riemannianArea gA vExt Ωout =
      riemannianArea gA u Ωin + riemannianArea gA u Ωout
    rw [hArea_v_in_ext, hArea_v_out_ext, hArea_in_eq, hArea_out_eq]
  -- Helper: any `s₀ ∈ Ioo 0 t₂` satisfies `s₀ ∈ Ioo 0 t₁`, `γ s₀ ∈ ball 0 1`, `γ' s₀ ∈ ball 0 1`
  have hs₀_in_disk : ∀ s₀ ∈ Ioo 0 t₂, s₀ ∈ Ioo 0 t₁ ∧ γ s₀ ∈ ball (0 : ℂ) 1 ∧ γ' s₀ ∈ ball (0 : ℂ) 1 := by
    intro s₀ hs₀
    have h1 : s₀ ∈ Ioo 0 t₁ := ⟨hs₀.1, hs₀.2.trans_le ht₂le⟩
    obtain ⟨hmem, hmemw, hn, hnw⟩ := tame.polar_mem ⟨h1.1.le, h1.2.le⟩
    have hγn : ‖γ s₀ - z₀‖ ≤ 2 * s₀ := by
      rw [tame.arc s₀]; simpa only [hn] using tame.inverseNear _ hmem
    have hγ'n : ‖γ' s₀ - z₀‖ ≤ 2 * s₀ := by
      rw [tame.arc' s₀]; simpa only [hnw] using tame.inverseNear _ hmemw
    refine ⟨h1, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have htri := norm_add_le (γ s₀ - z₀) z₀
      rw [sub_add_cancel] at htri
      linarith only [htri, hγn, hs₀.2, h6t₂, hbr, ht₂]
    · rw [mem_ball_zero_iff]
      have htri := norm_add_le (γ' s₀ - z₀) z₀
      rw [sub_add_cancel] at htri
      linarith only [htri, hγ'n, hs₀.2, h6t₂, hbr, ht₂]
  -- Split into Case 1 (`∃ s₀ ∈ Ioo 0 t₂, θt s₀ ≠ 0`) and Case 2 (`∀ s ∈ Ioo 0 t₂, θt s = 0`)
  by_cases hnonconst : ∃ s₀ ∈ Ioo 0 t₂, vslitRotTheta θ t₂ s₀ ≠ 0
  · obtain ⟨s₀, hs₀, hne⟩ := hnonconst
    obtain ⟨hs₀1, hγin, hγ'in⟩ := hs₀_in_disk s₀ hs₀
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨p, ρ₀, ψf, φf, Kψ, hρ₀, hKψ, hinside, hchart, hfold⟩ :=
        vslit_exch_fold_nonconst_neg datum tame doubleU hα0 hα2 hwexp ht₂ ht₂le hr_surg hr_ρ
          h3t₂_R h6t₂ hζ_R hsmall_raw hs₀ hneg
      rw [← hv_def] at hfold
      exact ⟨r_surg, v, L₀, s₀, p, ρ₀, ψf, φf, Kψ, hr_surg, hbr, hvL, heq, himage, hsameArea,
        hs₀1, hγin, hγ'in, hρ₀, hKψ, hinside, hchart, hfold⟩
    · obtain ⟨p, ρ₀, ψf, φf, Kψ, hρ₀, hKψ, hinside, hchart, hfold⟩ :=
        vslit_exch_fold_nonconst_pos datum tame hα0 hα2 hwexp ht₂ ht₂le hr_surg hr_ρ
          h3t₂_R h6t₂ hζ_R hsmall_raw hs₀ hpos
      rw [← hv_def] at hfold
      exact ⟨r_surg, v, L₀, s₀, p, ρ₀, ψf, φf, Kψ, hr_surg, hbr, hvL, heq, himage, hsameArea,
        hs₀1, hγin, hγ'in, hρ₀, hKψ, hinside, hchart, hfold⟩
  · have hconst : ∀ s ∈ Ioo 0 t₂, vslitRotTheta θ t₂ s = 0 :=
      fun s hs => by_contra fun hne => hnonconst ⟨s, hs, hne⟩
    have hs₀ : t₂ / 2 ∈ Ioo 0 t₂ := ⟨half_pos ht₂, half_lt_self ht₂⟩
    obtain ⟨hs₀1, hγin, hγ'in⟩ := hs₀_in_disk (t₂ / 2) hs₀
    obtain ⟨p, ρ₀, ψf, φf, Kψ, hρ₀, hKψ, hinside, hchart, hfold⟩ :=
      vslit_exch_fold_const tame hα0 hα2 hwexp ht₂ hr_surg hr_ρ h3t₂_R h6t₂ hζ_R hconst
    rw [← hv_def] at hfold
    exact ⟨r_surg, v, L₀, t₂ / 2, p, ρ₀, ψf, φf, Kψ, hr_surg, hbr, hvL, heq, himage, hsameArea,
      hs₀1, hγin, hγ'in, hρ₀, hKψ, hinside, hchart, hfold⟩

end MainExchange

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_vslit_exchange_competitor
