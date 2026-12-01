import TwoAxisHelicoid.ThinSlabUTSGlobalAux

/-!
# Global horizontal re-graphing of an `AlmostFlatMultigraph` (Node C5 / Cor III.1.3)

Globally re-graphs any `AlmostFlatMultigraph` whose plane tilt `sin φ ≤ η ≤ 1 / 1000` and
slope `ε ≤ 1 / 1000` are small, and whose height satisfies `|u w| ≤ 4 * exp w.re`, over the
fixed horizontal plane (`T = id`), preserving minimality, curvature, gradient (`≤ 2 * (η + ε)`),
and consecutive-sheet separation (`≥ (4 / 5) * |w|`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-- Core positive-determinant case of global horizontal re-graphing. -/
private theorem thin_slab_multigraph_regraph_pos_det {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε η : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hdet : 0 < (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).re)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂) (hN : 2 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 4 * Real.exp w.re) :
    ∃ (w_map : ℂ → ℂ) (u_h : ℂ → ℝ) (α_h : ℝ),
      AlmostFlatMultigraph X κ (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) α_h (N - 1) (2 * (η + ε)) ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1))
        (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1),
        ξ + logarithmicGraphStep ∈ almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1) →
        w_map ξ + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
        (4 / 5 : ℝ) * |sublinearSepSeparation u (w_map ξ)| ≤ |sublinearSepSeparation u_h ξ|) := by
  set a₀ := spatialGraphProjection 0 1 (T.symm ![1, 0, 0])
  set a₁ := spatialGraphProjection 0 1 (T.symm ![0, 1, 0])
  set b := spatialGraphProjection 0 1 (T.symm ![0, 0, 1])
  let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight a₀ + Complex.imCLM.smulRight a₁
  obtain ⟨e₀, θ₀, L, he₀_norm, he₀_exp, hb_norm, hA_eq, hL_bound⟩ :=
    thin_slab_horizontal_block_deviation mg.orthogonal hη0 hη htilt hdet
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  set b' : ℂ := e₀⁻¹ * b
  have hb'_norm : ‖b'‖ ≤ η := by
    rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]; exact hb_norm
  let E : ℂ → ℂ := fun w => (L (exp w) + (u w : ℂ) * b') * exp (-w)
  let h : ℂ → ℂ := fun w => Complex.log (1 + E w)
  have hpert := thin_slab_log_perturbation_bounds hε0 hε hη0 hη hL_bound hb'_norm
    mg.smooth mg.gradient hheight
  obtain ⟨w_map, hw_mem, hw_F, hw_close, hball_sub, hw_sm⟩ :=
    thin_slab_log_contraction_inverse (h := h) hη0 hη hρ₁ hρ₁₂ hN
      (fun w hw => (hpert w hw).2.1) (fun w hw => (hpert w hw).2.2.1) (fun w hw => (hpert w hw).2.2.2)
  set α_h : ℝ := α + θ₀ + 1
  set Ω_h : Set ℂ := almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1)
  have hproj_eq (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
      spatialGraphProjection 0 1 (X (Ψ w)) = A (exp w) + (u w : ℂ) * b := by
    have hgr := congrArg T.symm (mg.graph w hw)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
    have hdecomp : logarithmicGraph u w =
        (exp w).re • ![1, 0, 0] + (exp w).im • ![0, 1, 0] + u w • ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [logarithmicGraph]
    rw [hgr, hdecomp]
    simp only [map_add, map_smul, A, a₀, a₁, b, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul]
  have hproj_exp (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
      spatialGraphProjection 0 1 (X (Ψ w)) = exp (w + (θ₀ : ℂ) * I + h w) := by
    have hE := (hpert w hw).1
    have hslit : 1 + E w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith)
    rw [hproj_eq w hw, hA_eq (exp w)]
    have h1 : e₀ * (exp w + L (exp w)) + (u w : ℂ) * b = e₀ * (exp w * (1 + E w)) := by
      have hb_eq : (u w : ℂ) * b = e₀ * ((u w : ℂ) * b') := by
        dsimp only [b']; field_simp [he₀_ne]
      rw [hb_eq, ← mul_add]; congr 1
      dsimp only [E]
      have hexp_cancel : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc exp w + L (exp w) + (u w : ℂ) * b'
          = exp w + (L (exp w) + (u w : ℂ) * b') * (exp w * exp (-w)) := by rw [hexp_cancel, mul_one]; ring
        _ = exp w * (1 + (L (exp w) + (u w : ℂ) * b') * exp (-w)) := by ring
    rw [h1]
    simp only [h, exp_add, he₀_exp, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]; ring
  let u_h : ℂ → ℝ := fun ξ => X (Ψ (w_map ξ)) 2
  have hgraph_h (ξ : ℂ) (hξ : ξ ∈ Ω_h) : X (Ψ (w_map ξ)) = logarithmicGraph u_h ξ := by
    have hp := hproj_exp (w_map ξ) (hw_mem hξ); rw [hw_F ξ hξ] at hp
    ext j; fin_cases j
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp
    · rfl
  have hgerm_lg (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      logarithmicGraph u_h =ᶠ[𝓝 ξ] (T.symm ∘ logarithmicGraph u) ∘ w_map := by
    filter_upwards [(isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hξ] with ξ' hξ'
    rw [← hgraph_h ξ' hξ']
    have h1 := congrArg T.symm (mg.graph _ (hw_mem hξ'))
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h1
  have hu_h_sm (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContDiffAt ℝ ∞ u_h ξ := by
    have hsm : ContDiffAt ℝ ∞ (fun ξ' => (T.symm (logarithmicGraph u (w_map ξ'))) 2) ξ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp ξ
        (T.symm.contDiff.contDiffAt.comp _
          ((logarithmicGraph_contDiffAt (mg.smooth _ (hw_mem hξ))).comp ξ (hw_sm ξ hξ)))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hgerm_lg ξ hξ] with ξ' hξ'
    exact congrFun hξ' 2
  have hu_h_min (ξ : ℂ) (hξ : ξ ∈ Ω_h) : coordinateMeanCurvature (logarithmicGraph u_h) ξ = 0 := by
    have hmin1 := coordinate_minimal_orthogonal_affine T.symm (orthogonal_symm mg.orthogonal) 0
      (mg.minimal _ (hw_mem hξ))
    have hmin2 : coordinateMeanCurvature (T.symm ∘ logarithmicGraph u) (w_map ξ) = 0 := by
      simpa only [zero_add, Function.comp_def] using hmin1
    have hsm : ContDiffAt ℝ 2 (T.symm ∘ logarithmicGraph u) (w_map ξ) :=
      (T.symm.contDiff.contDiffAt.comp _ (logarithmicGraph_contDiffAt (mg.smooth _ (hw_mem hξ)))).of_le
        (by norm_num)
    have hmin3 := minimal_surface_reparametrization hsm ((hw_sm ξ hξ).of_le (by norm_num)) hmin2
    rwa [coordinateMeanCurvature_congr (hgerm_lg ξ hξ)]
  have hsin_sq : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 ≤ η ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hunit_v : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
    have h1 := mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1; linarith
  have hu_h_grad (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 ≤ (2 * (η + ε)) ^ 2 * Real.exp (2 * ξ.re) := by
    set w := w_map ξ
    have hw := hw_mem hξ
    have hdiff_u := (mg.smooth w hw).differentiableAt (by simp)
    have hdiff_uh := (hu_h_sm ξ hξ).differentiableAt (by simp)
    have hdiff_w := (hw_sm ξ hξ).differentiableAt (by simp)
    let d₀ : ℂ := ⟨fderiv ℝ u_h ξ 1, fderiv ℝ u_h ξ I⟩
    have hdir : fderiv ℝ u_h ξ d₀ = fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2 := by
      simpa only [d₀, smul_eq_mul, sq] using real_linear_complex_expansion (fderiv ℝ u_h ξ) d₀
    set k : ℂ := fderiv ℝ w_map ξ d₀
    have hfd_eq : fderiv ℝ (logarithmicGraph u_h) ξ d₀ = T.symm (fderiv ℝ (logarithmicGraph u) w k) := by
      have hd_lg := (logarithmicGraph_contDiffAt (mg.smooth w hw)).differentiableAt (by simp)
      rw [(hgerm_lg ξ hξ).fderiv_eq,
        ((T.symm.hasFDerivAt.comp w hd_lg.hasFDerivAt).comp ξ hdiff_w.hasFDerivAt).fderiv]; rfl
    have hlhs := congrFun hfd_eq 2
    rw [logarithmicGraph_fderiv hdiff_uh d₀, logarithmicGraph_fderiv hdiff_u k] at hlhs hfd_eq
    have hdot : fderiv ℝ u_h ξ d₀ = ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k] ⬝ᵥ T ![0, 0, 1] := by
      change fderiv ℝ u_h ξ d₀ = (T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k]) 2 at hlhs
      rw [hlhs, show (T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k]) 2 =
          T.symm ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k] ⬝ᵥ ![0, 0, 1] by
        simp [dotProduct, Fin.sum_univ_three], orthogonal_symm_dot_right mg.orthogonal]
    have hke : ‖k * exp w‖ = ‖k‖ * Real.exp w.re := by rw [norm_mul, Complex.norm_exp]
    have hdu_k : |fderiv ℝ u w k| ≤ ε * ‖k * exp w‖ := by
      have hg := mg.gradient w hw
      have hexp := real_linear_complex_expansion (fderiv ℝ u w) k
      simp only [smul_eq_mul] at hexp; rw [hexp, hke]
      apply abs_le_of_sq_le_sq _ (by positivity)
      have hksq : k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hesq : Real.exp w.re ^ 2 = Real.exp (2 * w.re) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [← hesq] at hg
      have hcs : (k.re * fderiv ℝ u w 1 + k.im * fderiv ℝ u w I) ^ 2 ≤
          ‖k‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
        rw [← hksq]; nlinarith only [sq_nonneg (k.re * fderiv ℝ u w I - k.im * fderiv ℝ u w 1)]
      nlinarith only [hcs, hg, sq_nonneg ‖k‖]
    have hdir_le : |fderiv ℝ u_h ξ d₀| ≤ (η + ε) * ‖k * exp w‖ := by
      rw [hdot]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hv2_le : |T ![0, 0, 1] 2| ≤ 1 := by
        apply abs_le_of_sq_le_sq _ zero_le_one
        nlinarith only [hunit_v, sq_nonneg (T ![0, 0, 1] 0), sq_nonneg (T ![0, 0, 1] 1)]
      have hp1 : |(k * exp w).re * T ![0, 0, 1] 0 + (k * exp w).im * T ![0, 0, 1] 1| ≤ η * ‖k * exp w‖ := by
        apply abs_le_of_sq_le_sq _ (by positivity)
        have hsq : (k * exp w).re ^ 2 + (k * exp w).im ^ 2 = ‖k * exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hcs : ((k * exp w).re * T ![0, 0, 1] 0 + (k * exp w).im * T ![0, 0, 1] 1) ^ 2 ≤
            ‖k * exp w‖ ^ 2 * ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) := by
          rw [← hsq]; nlinarith only [sq_nonneg ((k * exp w).re * T ![0, 0, 1] 1 - (k * exp w).im * T ![0, 0, 1] 0)]
        nlinarith only [hcs, hsin_sq, sq_nonneg ‖k * exp w‖]
      have hp2 : |fderiv ℝ u w k * T ![0, 0, 1] 2| ≤ ε * ‖k * exp w‖ := by
        rw [abs_mul]; exact (mul_le_mul hdu_k hv2_le (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
      exact (abs_add_le _ _).trans (by linarith only [hp1, hp2])
    have hnorm_eq : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 + fderiv ℝ u_h ξ d₀ ^ 2 =
        ‖k * exp w‖ ^ 2 + fderiv ℝ u w k ^ 2 := by
      have hsq1 : ![(d₀ * exp ξ).re, (d₀ * exp ξ).im, fderiv ℝ u_h ξ d₀] ⬝ᵥ
          ![(d₀ * exp ξ).re, (d₀ * exp ξ).im, fderiv ℝ u_h ξ d₀] =
          ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k] ⬝ᵥ
          ![(k * exp w).re, (k * exp w).im, fderiv ℝ u w k] := by
        rw [hfd_eq, orthogonal_symm mg.orthogonal]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq1
      have hksq : (k * exp w).re ^ 2 + (k * exp w).im ^ 2 = ‖k * exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith only [hsq1, hksq]
    have hmul_sq : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 =
        (fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2) * Real.exp (2 * ξ.re) := by
      have h1 : (d₀ * exp ξ).re ^ 2 + (d₀ * exp ξ).im ^ 2 = ‖d₀ * exp ξ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, norm_mul, mul_pow, Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]
      have hesq : Real.exp ξ.re ^ 2 = Real.exp (2 * ξ.re) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hesq]; dsimp [d₀]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdir_le 2
    rw [sq_abs, mul_pow, hdir] at hsq
    set S : ℝ := fderiv ℝ u_h ξ 1 ^ 2 + fderiv ℝ u_h ξ I ^ 2
    have hle_tot : S ^ 2 ≤ (η + ε) ^ 2 * (S * Real.exp (2 * ξ.re) + S ^ 2) := by
      have hle_k : ‖k * exp w‖ ^ 2 ≤ S * Real.exp (2 * ξ.re) + S ^ 2 := by
        rw [← hmul_sq, ← hdir]; nlinarith only [hnorm_eq, sq_nonneg (fderiv ℝ u w k)]
      exact hsq.trans (mul_le_mul_of_nonneg_left hle_k (sq_nonneg _))
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS0)
      have h1 : (1 - (η + ε) ^ 2) * S ≤ (η + ε) ^ 2 * Real.exp (2 * ξ.re) := by
        nlinarith only [hle_tot, hS_pos]
      have h2 : (1 / 4 : ℝ) ≤ 1 - (η + ε) ^ 2 := by nlinarith only [hη0, hη, hε0, hε]
      nlinarith only [h1, h2, hS_pos, Real.exp_pos (2 * ξ.re)]
  have hcurv_h (ξ : ℂ) (hξ : ξ ∈ Ω_h) : Real.sqrt 2 * κ (Ψ (w_map ξ)) * Real.exp ξ.re ≤ 2 * (η + ε) := by
    have hc := mg.curvature (w_map ξ) (hw_mem hξ)
    have hre : ξ.re - (w_map ξ).re ≤ 10 * η := by
      have h1 := (abs_le.mp ((abs_re_le_norm _).trans (hw_close ξ hξ))).1
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero] at h1; linarith
    have hexp : Real.exp (ξ.re - (w_map ξ).re) ≤ 2 := by
      have h1 := Real.exp_le_exp.mpr (show ξ.re - (w_map ξ).re ≤ 1 / 2 by linarith)
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        apply le_of_sq_le_sq _ (by norm_num); rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
      exact h1.trans h2
    rw [show Real.exp ξ.re = Real.exp (w_map ξ).re * Real.exp (ξ.re - (w_map ξ).re) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    by_cases hκ : 0 ≤ κ (Ψ (w_map ξ))
    · exact (mul_le_mul hc hexp (Real.exp_pos _).le hε0).trans (by linarith)
    · push Not at hκ
      have : Real.sqrt 2 * κ (Ψ (w_map ξ)) * Real.exp (w_map ξ).re * Real.exp (ξ.re - (w_map ξ).re) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hκ.le) (Real.exp_pos _).le) (Real.exp_pos _).le
      linarith
  have hsep_preserve (ξ : ℂ) (hξ : ξ ∈ Ω_h) (hξ2 : ξ + logarithmicGraphStep ∈ Ω_h) :
      w_map ξ + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
      (4 / 5 : ℝ) * |sublinearSepSeparation u (w_map ξ)| ≤ |sublinearSepSeparation u_h ξ| := by
    set w₁ := w_map ξ
    set w₂ := w_map (ξ + logarithmicGraphStep)
    have hw₁ := hw_mem hξ
    have hw₂ := hw_mem hξ2
    have hw₁_step : w₁ + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      apply hball_sub (ξ + logarithmicGraphStep) hξ2
      rw [mem_closedBall, dist_eq_norm,
        show w₁ + logarithmicGraphStep - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I) =
          w₁ - (ξ - (θ₀ : ℂ) * I) by ring]
      exact (hw_close ξ hξ).trans (by linarith)
    refine ⟨hw₁_step, ?_⟩
    have hsame_proj : spatialGraphProjection 0 1 (X (Ψ w₂)) = spatialGraphProjection 0 1 (X (Ψ w₁)) := by
      rw [hproj_exp w₂ hw₂, hproj_exp w₁ hw₁, hw_F _ hξ2, hw_F _ hξ, logarithmicGraph_horizontal_period]
    have hA_diff : A (exp w₂ - exp w₁) = -((u w₂ - u w₁ : ℝ) : ℂ) * b := by
      have h1 := hproj_eq w₁ hw₁; have h2 := hproj_eq w₂ hw₂; rw [hsame_proj] at h2
      rw [map_sub, Complex.ofReal_sub]; linear_combination h1 - h2
    have hexp_diff : ‖exp w₂ - exp w₁‖ ≤ 2 * η * |u w₂ - u w₁| := by
      have h1 : ‖A (exp w₂ - exp w₁)‖ = |u w₂ - u w₁| * ‖b‖ := by
        rw [hA_diff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖A (exp w₂ - exp w₁)‖ = ‖(exp w₂ - exp w₁) + L (exp w₂ - exp w₁)‖ := by
        rw [hA_eq, norm_mul, he₀_norm, one_mul]
      have h3 : (1 - 6 * η ^ 2) * ‖exp w₂ - exp w₁‖ ≤ ‖A (exp w₂ - exp w₁)‖ := by
        have htri := norm_add_le ((exp w₂ - exp w₁) + L (exp w₂ - exp w₁)) (-L (exp w₂ - exp w₁))
        rw [add_neg_cancel_right, norm_neg] at htri
        have hL1 := hL_bound (exp w₂ - exp w₁); linarith only [h2, htri, hL1]
      have h4 : |u w₂ - u w₁| * ‖b‖ ≤ |u w₂ - u w₁| * η := mul_le_mul_of_nonneg_left hb_norm (abs_nonneg _)
      have h12 : (1 / 2 : ℝ) ≤ 1 - 6 * η ^ 2 := by nlinarith only [hη0, hη]
      nlinarith only [h1, h3, h4, h12, norm_nonneg (exp w₂ - exp w₁)]
    set δ : ℂ := w₂ - (w₁ + logarithmicGraphStep)
    have hδ_le : ‖δ‖ ≤ 1 / 50 := by
      have h1 := hw_close ξ hξ; have h2 := hw_close (ξ + logarithmicGraphStep) hξ2
      have : δ = (w₂ - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I)) - (w₁ - (ξ - (θ₀ : ℂ) * I)) := by
        dsimp [δ]; ring
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    have hδ_norm_bound : ‖δ‖ * Real.exp w₁.re ≤ 4 * η * |u w₂ - u w₁| := by
      have hexp_δ : exp w₂ - exp w₁ = exp w₁ * (exp δ - 1) := by
        rw [show w₂ = (w₁ + logarithmicGraphStep) + δ by dsimp [δ]; ring, exp_add,
          logarithmicGraph_horizontal_period]; ring
      have h1 : (1 / 2 : ℝ) * ‖δ‖ * Real.exp w₁.re ≤ ‖exp w₂ - exp w₁‖ := by
        rw [hexp_δ, norm_mul, Complex.norm_exp]
        have := mul_le_mul_of_nonneg_left (norm_exp_sub_one_ge_half hδ_le) (Real.exp_pos w₁.re).le
        linarith
      linarith
    have hseg_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (w₁ + logarithmicGraphStep) + (t : ℂ) * δ ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      apply hball_sub (ξ + logarithmicGraphStep) hξ2
      rw [mem_closedBall, dist_eq_norm,
        show (w₁ + logarithmicGraphStep) + (t : ℂ) * δ - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I) =
          (1 - t) • (w₁ - (ξ - (θ₀ : ℂ) * I)) + t • (w₂ - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I)) by
        dsimp only [δ]; simp only [Complex.real_smul]; push_cast; ring]
      have h1 := hw_close ξ hξ; have h2 := hw_close (ξ + logarithmicGraphStep) hξ2
      calc _ ≤ (1 - t) * ‖w₁ - (ξ - (θ₀ : ℂ) * I)‖ + t * ‖w₂ - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I)‖ := by
            have := norm_add_le ((1 - t) • (w₁ - (ξ - (θ₀ : ℂ) * I)))
              (t • (w₂ - (ξ + logarithmicGraphStep - (θ₀ : ℂ) * I)))
            simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1] using this
        _ ≤ 1 / 2 := by nlinarith only [h1, h2, hη, ht.1, ht.2]
    have hseg_u : |u w₂ - u (w₁ + logarithmicGraphStep)| ≤ (1 / 5 : ℝ) * |u w₂ - u w₁| := by
      have hseg_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          HasDerivAt (fun τ : ℝ => u ((w₁ + logarithmicGraphStep) + (τ : ℂ) * δ))
            (fderiv ℝ u ((w₁ + logarithmicGraphStep) + (t : ℂ) * δ) δ) t := by
        have hdu := (mg.smooth _ (hseg_mem t ht)).differentiableAt (by simp)
        have hline : HasDerivAt (fun τ : ℝ => (w₁ + logarithmicGraphStep) + (τ : ℂ) * δ) δ t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const δ).const_add (w₁ + logarithmicGraphStep)
        exact hdu.hasFDerivAt.comp_hasDerivAt t hline
      have hseg_speed (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
          ‖fderiv ℝ u ((w₁ + logarithmicGraphStep) + (t : ℂ) * δ) δ‖ ≤ 2 * ε * Real.exp w₁.re * ‖δ‖ := by
        set zt := (w₁ + logarithmicGraphStep) + (t : ℂ) * δ
        have hg := mg.gradient zt (hseg_mem t (Ico_subset_Icc_self ht))
        have hexp_le : Real.exp zt.re ≤ 2 * Real.exp w₁.re := by
          have h1 : zt.re = w₁.re + t * δ.re := by simp [zt, logarithmicGraphStep]
          have h2 : |t * δ.re| ≤ 1 / 50 := by
            rw [abs_mul, abs_of_nonneg ht.1]
            nlinarith only [(abs_re_le_norm δ).trans hδ_le, ht.1, ht.2, abs_nonneg δ.re]
          have h3 := Real.exp_le_exp.mpr (show zt.re ≤ w₁.re + 1 / 2 by linarith only [h1, (abs_le.mp h2).2])
          rw [Real.exp_add] at h3
          have h4 : Real.exp (1 / 2) ≤ 2 := by
            apply le_of_sq_le_sq _ (by norm_num); rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith only [h3, h4, Real.exp_pos w₁.re]
        rw [Real.norm_eq_abs]
        have hexp_dir := real_linear_complex_expansion (fderiv ℝ u zt) δ
        simp only [smul_eq_mul] at hexp_dir; rw [hexp_dir]
        have hδsq : δ.re ^ 2 + δ.im ^ 2 = ‖δ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hesq : Real.exp (2 * zt.re) = Real.exp zt.re ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hesq] at hg
        have hcs : (δ.re * fderiv ℝ u zt 1 + δ.im * fderiv ℝ u zt I) ^ 2 ≤
            ‖δ‖ ^ 2 * (fderiv ℝ u zt 1 ^ 2 + fderiv ℝ u zt I ^ 2) := by
          rw [← hδsq]; nlinarith only [sq_nonneg (δ.re * fderiv ℝ u zt I - δ.im * fderiv ℝ u zt 1)]
        apply abs_le_of_sq_le_sq _ (by positivity)
        have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ ε * Real.exp zt.re * ‖δ‖)
          (mul_le_mul_of_nonneg_right
            (show ε * Real.exp zt.re ≤ 2 * ε * Real.exp w₁.re by nlinarith only [hexp_le, hε0])
            (norm_nonneg δ)) 2
        nlinarith only [hcs, hg, h3, sq_nonneg ‖δ‖]
      have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht => (hseg_deriv t ht).hasDerivWithinAt) hseg_speed 1 ⟨zero_le_one, le_rfl⟩
      simp only [ofReal_one, ofReal_zero, zero_mul, add_zero, sub_zero, mul_one, Real.norm_eq_abs,
        show (w₁ + logarithmicGraphStep) + (1 : ℂ) * δ = w₂ by dsimp [δ]; ring] at hlip
      have h8 : 8 * ε * η ≤ 1 / 5 := by nlinarith only [hε0, hε, hη0, hη]
      calc |u w₂ - u (w₁ + logarithmicGraphStep)| ≤ 2 * ε * (‖δ‖ * Real.exp w₁.re) := by linarith only [hlip]
        _ ≤ 2 * ε * (4 * η * |u w₂ - u w₁|) := mul_le_mul_of_nonneg_left hδ_norm_bound (by positivity)
        _ ≤ (1 / 5 : ℝ) * |u w₂ - u w₁| := by nlinarith only [h8, abs_nonneg (u w₂ - u w₁)]
    have hdiff_ge : (4 / 5 : ℝ) * |sublinearSepSeparation u w₁| ≤ |u w₂ - u w₁| := by
      unfold sublinearSepSeparation
      have htri := abs_sub_le (u (w₁ + logarithmicGraphStep)) (u w₂) (u w₁)
      rw [abs_sub_comm (u (w₁ + logarithmicGraphStep)) (u w₂)] at htri
      linarith only [htri, hseg_u, abs_nonneg (u w₂ - u w₁)]
    have hnorm_vert : |u w₂ - u w₁| ≤ |sublinearSepSeparation u_h ξ| := by
      have hnorm_eq : ‖coordinateToEuclidean (X (Ψ w₂) - X (Ψ w₁))‖ = |sublinearSepSeparation u_h ξ| := by
        apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial, sq_abs]
        have h0 : X (Ψ w₂) 0 = X (Ψ w₁) 0 := congrArg Complex.re hsame_proj
        have h1 : X (Ψ w₂) 1 = X (Ψ w₁) 1 := congrArg Complex.im hsame_proj
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, h0, h1, sub_self, mul_zero,
          zero_add, sublinearSepSeparation, u_h, w₁, w₂, sq]
      rw [← hnorm_eq, ← orthogonal_coord_norm_eq mg.orthogonal (X (Ψ w₂) - X (Ψ w₁)),
        map_sub, mg.graph w₂ hw₂, mg.graph w₁ hw₁]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial, sq_abs]
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [sq_nonneg ((exp w₂).re - (exp w₁).re), sq_nonneg ((exp w₂).im - (exp w₁).im)]
    exact hdiff_ge.trans hnorm_vert
  refine ⟨w_map, u_h, α_h, ?_, hw_mem, hsep_preserve⟩
  exact
    { orthogonal := fun _ _ => rfl
      continuous := mg.continuous.comp (fun ξ hξ => (hw_sm ξ hξ).continuousAt.continuousWithinAt) hw_mem
      graph := hgraph_h
      smooth := hu_h_sm
      minimal := hu_h_min
      gradient := hu_h_grad
      curvature := hcurv_h }

/-- **Global horizontal re-graphing of an `AlmostFlatMultigraph` (Node C5 / Cor III.1.3).** -/
theorem thin_slab_multigraph_regraph_horizontal {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε η : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂) (hN : 2 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 4 * Real.exp w.re) :
    ∃ (w_map : ℂ → ℂ) (u_h : ℂ → ℝ) (α_h : ℝ),
      AlmostFlatMultigraph X κ (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
        (Ψ ∘ w_map) u_h (2 * ρ₁) (ρ₂ / 2) α_h (N - 1) (2 * (η + ε)) ∧
      MapsTo w_map (almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1))
        (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1),
        ξ + logarithmicGraphStep ∈ almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1) →
        ∃ w' ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
          w' + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
          w'.re = (w_map ξ).re ∧
          (4 / 5 : ℝ) * |sublinearSepSeparation u w'| ≤ |sublinearSepSeparation u_h ξ|) := by
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set c₀ : Fin 3 → ℝ := T.symm ![1, 0, 0] with hc₀_def
  set c₁ : Fin 3 → ℝ := T.symm ![0, 1, 0] with hc₁_def
  set a₀ : ℂ := spatialGraphProjection 0 1 c₀
  set a₁ : ℂ := spatialGraphProjection 0 1 c₁
  set detA : ℝ := a₀.re * a₁.im - a₀.im * a₁.re
  have hdet_ne : detA ≠ 0 := by
    have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ η ^ 2 := by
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
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; nlinarith only [hsq, hsin_sq, hη0, hη]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have mg' := almostFlatMultigraph_conj_reflect mg
    have htilt' : Real.sqrt (((T.trans utsHorizontalReflect) ![0, 0, 1] 0) ^ 2 +
        ((T.trans utsHorizontalReflect) ![0, 0, 1] 1) ^ 2) ≤ η := by
      simpa only [ContinuousLinearEquiv.trans_apply, utsHorizontalReflect_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, neg_sq] using htilt
    have hdet' : 0 < (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).re := by
      have h1 : (T.trans utsHorizontalReflect).symm ![1, 0, 0] = c₀ := by
        rw [ContinuousLinearEquiv.symm_trans_apply, hc₀_def]; congr 1; ext j; fin_cases j <;> simp [utsHorizontalReflect]
      have h2 : (T.trans utsHorizontalReflect).symm ![0, 1, 0] = -c₁ := by
        rw [ContinuousLinearEquiv.symm_trans_apply, hc₁_def, ← map_neg]; congr 1; ext j; fin_cases j <;> simp [utsHorizontalReflect]
      rw [h1, h2, show spatialGraphProjection 0 1 (-c₁) = -a₁ by apply Complex.ext <;> simp [spatialGraphProjection, a₁]]
      simp only [neg_re, neg_im]; linarith [hneg]
    have hheight' : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (-(α + 2 * Real.pi * (N : ℝ))) N,
        |u ((starRingEnd ℂ) w)| ≤ 4 * Real.exp w.re := fun w hw => by
      simpa using hheight ((starRingEnd ℂ) w) ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
    obtain ⟨w_map, u_h, α_h, mg_h, hmaps, hsep⟩ :=
      thin_slab_multigraph_regraph_pos_det mg' hε0 hε hη0 hη htilt' hdet' hρ₁ hρ₁₂ hN hheight'
    refine ⟨fun ξ => (starRingEnd ℂ) (w_map ξ), u_h, α_h, mg_h, ?_, ?_⟩
    · intro ξ hξ; have hw := hmaps hξ
      exact ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
    · intro ξ hξ hξ2
      obtain ⟨hstep_mem, hsep_le⟩ := hsep ξ hξ hξ2
      set w' : ℂ := (starRingEnd ℂ) (w_map ξ + logarithmicGraphStep)
      have hw'_mem : w' ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
        ⟨by simpa [w'] using hstep_mem.1, by simpa [w'] using hstep_mem.2.1,
         by simp only [w', conj_im]; linarith [hstep_mem.2.2.2],
         by simp only [w', conj_im]; linarith [hstep_mem.2.2.1]⟩
      have hw'_step : w' + logarithmicGraphStep = (starRingEnd ℂ) (w_map ξ) := by
        simp only [w', map_add, logarithmicGraphStep, map_mul, map_ofNat, conj_ofReal, Complex.conj_I]; ring
      have hw'_step_mem : w' + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
        rw [hw'_step]; have hw := hmaps hξ
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; linarith [hw.2.2.2], by simp only [conj_im]; linarith [hw.2.2.1]⟩
      refine ⟨w', hw'_mem, hw'_step_mem, by simp [w', logarithmicGraphStep], ?_⟩
      have hsep_eq : |sublinearSepSeparation u w'| =
          |sublinearSepSeparation (fun z => u ((starRingEnd ℂ) z)) (w_map ξ)| := by
        unfold sublinearSepSeparation; rw [hw'_step, abs_sub_comm]
      rwa [hsep_eq]
  · obtain ⟨w_map, u_h, α_h, mg_h, hmaps, hsep⟩ :=
      thin_slab_multigraph_regraph_pos_det mg hε0 hε hη0 hη htilt hpos hρ₁ hρ₁₂ hN hheight
    refine ⟨w_map, u_h, α_h, mg_h, hmaps, fun ξ hξ hξ2 => ?_⟩
    obtain ⟨hstep, hle⟩ := hsep ξ hξ hξ2
    exact ⟨w_map ξ, hmaps hξ, hstep, rfl, hle⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_multigraph_regraph_horizontal
