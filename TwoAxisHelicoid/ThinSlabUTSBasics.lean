import TwoAxisHelicoid.ThinSlabOuterSlope
import TwoAxisHelicoid.UTSMinimalGraphFlip

/-!
# Thin-slab UTS basics (slope normal, orthogonal helpers, height linear growth)

Lightweight shared utilities for the thin-slab UTS adapter (`ThinSlabUTSAdapter`) and
re-graphing modules (`ThinSlabUTSRegraph`, `ThinSlabUTSGlobalRegraph`):

* `utsSlopeUnitNormal` and its exact 1-Lipschitz bound `utsSlopeUnitNormal_lip`.
* `almostFlatMultigraph_utsMgSlope_le`, `almostFlatMultigraph_flip_sign`, and orthogonal helpers.
* `thin_slab_horizontal_graph_normal_tilt_le`: normal tilt bound from tangent orthogonality.
* `thin_slab_multigraph_height_linear_bound`: `|u w| ≤ 4 * exp w.re` from near-axis height and
  small slope.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-- The upward unit normal associated to a Cartesian graph slope `V = u_x + i u_y`. -/
def utsSlopeUnitNormal (V : ℂ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (1 + ‖V‖ ^ 2)) • ![-V.re, -V.im, 1]

theorem utsSlopeUnitNormal_dot_self (V : ℂ) :
    utsSlopeUnitNormal V ⬝ᵥ utsSlopeUnitNormal V = 1 := by
  unfold utsSlopeUnitNormal
  have hpos : 0 < 1 + ‖V‖ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ‖V‖ ^ 2) ^ 2 = 1 + ‖V‖ ^ 2 := Real.sq_sqrt hpos.le
  have hnorm : V.re ^ 2 + V.im ^ 2 = ‖V‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hne : Real.sqrt (1 + ‖V‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  nlinarith only [hsq, hnorm]

theorem utsSlopeUnitNormal_norm (V : ℂ) :
    ‖coordinateToEuclidean (utsSlopeUnitNormal V)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, star_trivial]
  exact utsSlopeUnitNormal_dot_self V

/-- Exact 1-Lipschitz bound for the slope-to-unit-normal map. -/
theorem utsSlopeUnitNormal_lip (V W : ℂ) :
    ‖coordinateToEuclidean (utsSlopeUnitNormal V) -
      coordinateToEuclidean (utsSlopeUnitNormal W)‖ ≤ ‖V - W‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  set a : ℝ := Real.sqrt (1 + ‖V‖ ^ 2) with ha_def
  set b : ℝ := Real.sqrt (1 + ‖W‖ ^ 2) with hb_def
  have ha_ge : 1 ≤ a := by
    rw [ha_def, Real.le_sqrt zero_le_one (by positivity)]; nlinarith only [sq_nonneg ‖V‖]
  have hb_ge : 1 ≤ b := by
    rw [hb_def, Real.le_sqrt zero_le_one (by positivity)]; nlinarith only [sq_nonneg ‖W‖]
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge
  have ha_sq : a ^ 2 = 1 + ‖V‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 1 + ‖W‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hVsq : V.re ^ 2 + V.im ^ 2 = ‖V‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hWsq : W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hVWsq : (V.re - W.re) ^ 2 + (V.im - W.im) ^ 2 = ‖V - W‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hnorm_sq : ‖coordinateToEuclidean (utsSlopeUnitNormal V) -
      coordinateToEuclidean (utsSlopeUnitNormal W)‖ ^ 2 =
      2 - 2 * (V.re * W.re + V.im * W.im + 1) / (a * b) := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [utsSlopeUnitNormal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ← ha_def, ← hb_def]
    field_simp [ha_pos.ne', hb_pos.ne']
    nlinarith only [ha_sq, hb_sq, hVsq, hWsq]
  rw [hnorm_sq]
  have hkey : 2 * a * b - 2 * (V.re * W.re + V.im * W.im + 1) =
      ‖V - W‖ ^ 2 - (a - b) ^ 2 := by
    nlinarith only [ha_sq, hb_sq, hVsq, hWsq, hVWsq]
  have hdiv : 2 - 2 * (V.re * W.re + V.im * W.im + 1) / (a * b) =
      (‖V - W‖ ^ 2 - (a - b) ^ 2) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']
    linarith only [hkey]
  rw [hdiv, div_le_iff₀ (mul_pos ha_pos hb_pos)]
  have hab : 1 ≤ a * b := by nlinarith only [ha_ge, hb_ge]
  nlinarith only [hab, sq_nonneg (a - b), sq_nonneg ‖V - W‖]

/-- The gradient bound of `AlmostFlatMultigraph` directly bounds `‖utsMgSlope u w‖ ≤ ε`. -/
theorem almostFlatMultigraph_utsMgSlope_le {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) (hε : 0 ≤ ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    ‖utsMgSlope u w‖ ≤ ε := by
  have hg := mg.gradient w hw
  have hnorm : ‖utsMgGrad u w‖ ^ 2 = fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 := by
    rw [uts_mg_grad_norm_sq]
  have hslope := uts_mg_slope_norm u w
  have hexp : Real.exp (-w.re) ^ 2 * Real.exp (2 * w.re) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    have : -w.re + -w.re + 2 * w.re = 0 := by ring
    rw [this, Real.exp_zero]
  apply le_of_sq_le_sq _ hε
  rw [hslope, mul_pow, hnorm]
  calc Real.exp (-w.re) ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2)
      ≤ Real.exp (-w.re) ^ 2 * (ε ^ 2 * Real.exp (2 * w.re)) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = ε ^ 2 * (Real.exp (-w.re) ^ 2 * Real.exp (2 * w.re)) := by ring
    _ = ε ^ 2 := by rw [hexp, mul_one]

/-- Reflecting the height coordinate (`T ↦ utsMgHeightFlip ∘ T`, `u ↦ -u`) preserves
`AlmostFlatMultigraph` and negates `sublinearSepSeparation u`. -/
theorem almostFlatMultigraph_flip_sign {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) :
    AlmostFlatMultigraph X κ (T.trans utsMgHeightFlip) Ψ (fun w => -u w) ρ₁ ρ₂ α N ε where
  orthogonal a b := by
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [uts_mg_height_flip_orth, mg.orthogonal]
  continuous := mg.continuous
  graph w hw := by
    simp only [ContinuousLinearEquiv.trans_apply, mg.graph w hw, uts_mg_height_flip_apply]
    ext j
    fin_cases j <;> simp [logarithmicGraph]
  smooth w hw := (mg.smooth w hw).neg
  minimal w hw := uts_mg_flip_minimal (mg.minimal w hw)
  gradient w hw := by
    have h : fderiv ℝ (fun z => -u z) w = -fderiv ℝ u w := fderiv_neg
    rw [h]
    simpa using mg.gradient w hw
  curvature := mg.curvature

theorem orthogonal_coord_norm_eq {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (x : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T x)‖ = ‖coordinateToEuclidean x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    coordinateToEuclidean_apply, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, star_trivial]
  exact ortho x x

theorem orthogonal_symm {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (a b : Fin 3 → ℝ) :
    T.symm a ⬝ᵥ T.symm b = a ⬝ᵥ b := by
  have h := ortho (T.symm a) (T.symm b)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem orthogonal_symm_dot_right {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (a b : Fin 3 → ℝ) :
    T.symm a ⬝ᵥ b = a ⬝ᵥ T b := by
  have h := ortho (T.symm a) b
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- Algebraic normal-tilt bound from tangent orthogonality at a point of a horizontal graph. -/
theorem thin_slab_horizontal_graph_normal_tilt_le {n_surf : Fin 3 → ℝ} {a b σ : ℝ}
    (hunit : n_surf ⬝ᵥ n_surf = 1) (hσ : σ = 1 ∨ σ = -1) (hsign : 0 ≤ σ * n_surf 2)
    (horth1 : n_surf 0 + a * n_surf 2 = 0) (horthI : n_surf 1 + b * n_surf 2 = 0) :
    ‖coordinateToEuclidean n_surf - σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤
      Real.sqrt (a ^ 2 + b ^ 2) := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnorm_sq : ‖coordinateToEuclidean n_surf -
      σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ^ 2 = 2 * (1 - σ * n_surf 2) := by
    rw [← map_smul, ← map_sub, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hunit ⊢
    nlinarith only [hunit, hσ_sq]
  have hrel : (1 + a ^ 2 + b ^ 2) * (n_surf 2) ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hunit
    have h0 : n_surf 0 = -a * n_surf 2 := by linarith only [horth1]
    have h1 : n_surf 1 = -b * n_surf 2 := by linarith only [horthI]
    rw [h0, h1] at hunit
    nlinarith only [hunit]
  have hsq_eq : (σ * n_surf 2) ^ 2 = n_surf 2 ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
  have hσn_le : σ * n_surf 2 ≤ 1 := by
    have h1 : (σ * n_surf 2) ^ 2 ≤ 1 := by
      rw [hsq_eq]; nlinarith only [sq_nonneg a, sq_nonneg b, sq_nonneg (n_surf 2), hrel]
    nlinarith only [h1]
  have hdiff_bound : 2 * (1 - σ * n_surf 2) ≤ a ^ 2 + b ^ 2 := by
    have h1 : (1 - σ * n_surf 2) * (1 + σ * n_surf 2) = (a ^ 2 + b ^ 2) * (σ * n_surf 2) ^ 2 := by
      nlinarith only [hrel, hsq_eq]
    have h2 : 2 * (σ * n_surf 2) ^ 2 ≤ 1 + σ * n_surf 2 := by nlinarith only [hsign, hσn_le]
    have h3 : (a ^ 2 + b ^ 2) * (2 * (σ * n_surf 2) ^ 2) ≤ (a ^ 2 + b ^ 2) * (1 + σ * n_surf 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 * (1 - σ * n_surf 2)) * (1 + σ * n_surf 2) ≤
        (a ^ 2 + b ^ 2) * (1 + σ * n_surf 2) := by linarith only [h1, h3]
    exact le_of_mul_le_mul_right h4 (by linarith only [hsign])
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [hnorm_sq, Real.sq_sqrt (by positivity)]
  exact hdiff_bound

/-- If `u` has slope `≤ ε` on `almostFlatLogRegion ρ₁ ρ₂ α N` with `|u (log s + i θ₀)| ≤ 2 * s`
and `2 * π * N * ε ≤ 1`, then `|u w| ≤ 4 * exp w.re` for all `w` in the region with
`s ≤ exp w.re`. -/
theorem thin_slab_multigraph_height_linear_bound {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε s θ₀ : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1)
    (hρ₁ : 0 < ρ₁) (hs : ρ₁ < s) (hs₂ : s < ρ₂)
    (hθ₀1 : α < θ₀) (hθ₀2 : θ₀ < α + 2 * Real.pi * (N : ℝ))
    (hbase : |u ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ 2 * s)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) (hsw : Real.log s ≤ w.re) :
    |u w| ≤ 4 * Real.exp w.re := by
  have hs_pos : 0 < s := hρ₁.trans hs
  set t₀ : ℝ := Real.log s
  have ht₀_gt : Real.log ρ₁ < t₀ := Real.log_lt_log hρ₁ hs
  have ht₀_lt : t₀ < Real.log ρ₂ := Real.log_lt_log hs_pos hs₂
  have hang : |u ((t₀ : ℂ) + (w.im : ℂ) * I) - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| ≤ s := by
    set L : ℝ := |w.im - θ₀|
    have hL_le : L ≤ 2 * Real.pi * (N : ℝ) := abs_le.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
    by_cases hL0 : L = 0
    · rw [sub_eq_zero.mp (abs_eq_zero.mp hL0), sub_self, abs_zero]; exact hs_pos.le
    · have hL_pos : 0 < L := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hL0)
      set dir : ℝ := (w.im - θ₀) / L
      have hdir_abs : |dir| = 1 := by rw [abs_div, abs_of_pos hL_pos, div_self hL_pos.ne']
      let γ : ℝ → ℂ := fun τ => (t₀ : ℂ) + ((θ₀ + τ * dir : ℝ) : ℂ) * I
      have hγ_mem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : γ τ ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
        have h0 : τ / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hτ.1 hL_pos.le, (div_le_one hL_pos).mpr hτ.2⟩
        have hrew : θ₀ + τ * dir = (1 - τ / L) * θ₀ + (τ / L) * w.im := by
          dsimp only [dir]; field_simp [hL_pos.ne']; ring
        refine ⟨by simp [γ]; exact ht₀_gt, by simp [γ]; exact ht₀_lt, ?_, ?_⟩
        · simp only [γ, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
          rw [hrew]; nlinarith only [min_le_left θ₀ w.im, min_le_right θ₀ w.im, lt_min hθ₀1 hw.2.2.1, h0.1, h0.2]
        · simp only [γ, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
          rw [hrew]; nlinarith only [le_max_left θ₀ w.im, le_max_right θ₀ w.im, max_lt hθ₀2 hw.2.2.2, h0.1, h0.2]
      have hderiv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) :
          HasDerivAt (fun x => u (γ x)) (dir * fderiv ℝ u (γ τ) I) τ := by
        have hdu := (mg.smooth _ (hγ_mem τ hτ)).differentiableAt (by simp)
        have hγd : HasDerivAt γ (dir • I) τ := by
          have h1 : HasDerivAt (fun x : ℝ => θ₀ + x * dir) dir τ := by
            simpa using ((hasDerivAt_id τ).mul_const dir).const_add θ₀
          have h2 : HasDerivAt γ ((dir : ℂ) * I) τ := by
            simpa [γ] using (h1.ofReal_comp.mul_const I).const_add (t₀ : ℂ)
          rwa [← Complex.real_smul] at h2
        have hcomp := hdu.hasFDerivAt.comp_hasDerivAt τ hγd
        rwa [map_smul, smul_eq_mul] at hcomp
      have hspeed (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) L) : ‖dir * fderiv ℝ u (γ τ) I‖ ≤ ε * s := by
        rw [Real.norm_eq_abs, abs_mul, hdir_abs, one_mul]
        have hg := mg.gradient _ (hγ_mem τ (Ico_subset_Icc_self hτ))
        have hre : (γ τ).re = t₀ := by simp [γ]
        have hexp : Real.exp (2 * t₀) = s ^ 2 := by
          rw [show 2 * t₀ = t₀ * 2 by ring, Real.exp_mul, Real.exp_log hs_pos]; norm_num
        rw [hre, hexp] at hg
        apply abs_le_of_sq_le_sq _ (mul_nonneg hε hs_pos.le)
        nlinarith only [hg, sq_nonneg (fderiv ℝ u (γ τ) 1)]
      have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun τ hτ => (hderiv τ hτ).hasDerivWithinAt) hspeed L ⟨hL_pos.le, le_rfl⟩
      have hγ0 : γ 0 = (t₀ : ℂ) + (θ₀ : ℂ) * I := by simp [γ]
      have hγL : γ L = (t₀ : ℂ) + (w.im : ℂ) * I := by
        simp only [γ, dir]; congr 2; field_simp [hL_pos.ne']; ring
      rw [hγ0, hγL, sub_zero, Real.norm_eq_abs] at hlip
      calc _ ≤ ε * s * L := hlip
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
        _ = s := one_mul s
  have hrad : |u w - u ((t₀ : ℂ) + (w.im : ℂ) * I)| ≤ ε * (Real.exp w.re - s) := by
    let γ : ℝ → ℂ := fun t => (t : ℂ) + (w.im : ℂ) * I
    have hγ_mem (t : ℝ) (ht : t ∈ Icc t₀ w.re) : γ t ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
      ⟨by simp [γ]; exact lt_of_lt_of_le ht₀_gt ht.1, by simp [γ]; exact lt_of_le_of_lt ht.2 hw.2.1,
       by simp [γ]; exact hw.2.2.1, by simp [γ]; exact hw.2.2.2⟩
    have hderiv (t : ℝ) (ht : t ∈ Icc t₀ w.re) : HasDerivAt (fun x => u (γ x)) (fderiv ℝ u (γ t) 1) t := by
      have hdu := (mg.smooth _ (hγ_mem t ht)).differentiableAt (by simp)
      have hγd : HasDerivAt γ 1 t := by
        simpa [γ] using (hasDerivAt_id t).ofReal_comp.add_const ((w.im : ℂ) * I)
      exact hdu.hasFDerivAt.comp_hasDerivAt t hγd
    have hspeed (t : ℝ) (ht : t ∈ Icc t₀ w.re) : |fderiv ℝ u (γ t) 1| ≤ ε * Real.exp t := by
      have hg := mg.gradient _ (hγ_mem t ht)
      have hre : (γ t).re = t := by simp [γ]
      have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hre, hexp] at hg
      apply abs_le_of_sq_le_sq _ (by positivity); nlinarith only [hg, sq_nonneg (fderiv ℝ u (γ t) I)]
    have hplus : MonotoneOn (fun t => ε * Real.exp t + u (γ t)) (Icc t₀ w.re) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
      · exact (continuous_const.mul Real.continuous_exp).continuousOn.add
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      · intro t ht; exact (((Real.hasDerivAt_exp t).const_mul ε).fun_add (hderiv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht; have ht' := interior_subset ht
        rw [(((Real.hasDerivAt_exp t).const_mul ε).fun_add (hderiv t ht')).deriv]
        linarith [(abs_le.mp (hspeed t ht')).1]
    have hminus : MonotoneOn (fun t => ε * Real.exp t - u (γ t)) (Icc t₀ w.re) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
      · exact (continuous_const.mul Real.continuous_exp).continuousOn.sub
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      · intro t ht; exact (((Real.hasDerivAt_exp t).const_mul ε).fun_sub (hderiv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht; have ht' := interior_subset ht
        rw [(((Real.hasDerivAt_exp t).const_mul ε).fun_sub (hderiv t ht')).deriv]
        linarith [(abs_le.mp (hspeed t ht')).2]
    have hm1 := hplus (left_mem_Icc.mpr hsw) (right_mem_Icc.mpr hsw) hsw
    have hm2 := hminus (left_mem_Icc.mpr hsw) (right_mem_Icc.mpr hsw) hsw
    dsimp only at hm1 hm2
    rw [show γ w.re = w from Complex.re_add_im w, Real.exp_log hs_pos] at hm1 hm2
    exact abs_le.mpr ⟨by linarith only [hm1], by linarith only [hm2]⟩
  have hs_le : s ≤ Real.exp w.re := by rw [← Real.exp_log hs_pos]; exact Real.exp_le_exp.mpr hsw
  have h1 : |u w| ≤ |u w - u ((t₀ : ℂ) + (w.im : ℂ) * I)| +
      |u ((t₀ : ℂ) + (w.im : ℂ) * I) - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| +
      |u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| := by
    have ha := abs_sub_le (u w) (u ((t₀ : ℂ) + (w.im : ℂ) * I)) (u ((t₀ : ℂ) + (θ₀ : ℂ) * I))
    have hb := abs_add_le (u w - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)) (u ((t₀ : ℂ) + (θ₀ : ℂ) * I))
    rw [sub_add_cancel] at hb; linarith only [ha, hb]
  nlinarith only [h1, hrad, hang, hbase, hs_le, hε, hε1, hs_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.utsSlopeUnitNormal_dot_self
#print axioms TwoAxisHelicoid.utsSlopeUnitNormal_norm
#print axioms TwoAxisHelicoid.utsSlopeUnitNormal_lip
#print axioms TwoAxisHelicoid.almostFlatMultigraph_utsMgSlope_le
#print axioms TwoAxisHelicoid.almostFlatMultigraph_flip_sign
#print axioms TwoAxisHelicoid.thin_slab_horizontal_graph_normal_tilt_le
#print axioms TwoAxisHelicoid.thin_slab_multigraph_height_linear_bound
