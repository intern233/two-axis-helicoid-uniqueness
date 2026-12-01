import TwoAxisHelicoid.CM1Thm03BandLift

/-!
# CM I Proposition III.1.1 — Stage 5B: Small-Oscillation AlmostFlatMultigraph Upgrade (`CM1PropIII11Upgrade`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma cm1_upgrade_min_and_curv
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {S_K : Set ℂ} (hSK_open : IsOpen S_K)
    {Ψ_raw : ℂ → M} {u_raw : ℂ → ℝ} (hΨ_c : ContinuousOn Ψ_raw S_K)
    (hΨ_p : ∀ w ∈ S_K,
      Y (Ψ_raw w) = logarithmicGraph u_raw w ∧ ContDiffAt ℝ ∞ u_raw w ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_raw w)).symm)
        ((chartAt ℂ (Ψ_raw w)) (Ψ_raw w))))
    {w : ℂ} (hw : w ∈ S_K) :
    coordinateMeanCurvature (logarithmicGraph u_raw) w = 0 ∧
    surfaceCurvatureScale Y (Ψ_raw w) = chartCurvatureScale (logarithmicGraph u_raw) w := by
  let q : M := Ψ_raw w
  let c := chartAt ℂ q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  let z₀ : ℂ := c q
  have hz₀ : z₀ ∈ c.target := c.map_source hqc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hnv : Injective (fderiv ℝ P z₀) := (hΨ_p w hw).2.2
  have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular q z₀ hz₀).1
  have hP_bij : Bijective (fderiv ℝ P z₀) :=
    ⟨hnv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z₀).toLinearMap)).mp hnv⟩
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
  have hez₀ : e z₀ = Complex.exp w := by
    change spatialGraphProjection 0 1 (Y (c.symm z₀)) = Complex.exp w
    rw [c.left_inv hqc, (hΨ_p w hw).1]
    apply Complex.ext
    · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
  let k : ℂ → ℂ := fun z => e.symm (Complex.exp z)
  have hkw : k w = z₀ := by dsimp only [k]; rw [← hez₀, e.left_inv hz₀_e]
  have hk_sm : ContDiffAt ℝ ∞ k w := by
    have he_sm : ContDiffAt ℝ ∞ e.symm (Complex.exp w) := by
      have hsm' : ContDiffAt ℝ ∞ e.symm (e z₀) := hP_sm.to_localInverse hP_strict.hasFDerivAt (by simp)
      simpa only [hez₀] using hsm'
    exact he_sm.comp w ((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ)
  have hΨ_at : ContinuousAt Ψ_raw w := hΨ_c.continuousAt (hSK_open.mem_nhds hw)
  have hO_nhd : c.source ∩ c ⁻¹' e.source ∈ 𝓝 q :=
    (c.continuousOn.isOpen_inter_preimage c.open_source e.open_source).mem_nhds ⟨hqc, hz₀_e⟩
  have hgerm : logarithmicGraph u_raw =ᶠ[𝓝 w] (Y ∘ c.symm) ∘ k := by
    filter_upwards [hSK_open.mem_nhds hw, hΨ_at.preimage_mem_nhds hO_nhd,
      Complex.continuous_exp.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hez₀ ▸ e.map_source hz₀_e))] with z hz hΨO hexp_t
    rw [← (hΨ_p z hz).1]
    have he_eq : e (c (Ψ_raw z)) = e (k z) := by
      dsimp only [k]; rw [e.right_inv hexp_t]
      change spatialGraphProjection 0 1 (Y (c.symm (c (Ψ_raw z)))) = Complex.exp z
      rw [c.left_inv hΨO.1, (hΨ_p z hz).1]
      apply Complex.ext
      · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    have hc_eq : c (Ψ_raw z) = k z := e.injOn hΨO.2 (e.map_target hexp_t) he_eq
    change Y (Ψ_raw z) = Y (c.symm (k z)); rw [← hc_eq, c.left_inv hΨO.1]
  have hmin_w : coordinateMeanCurvature (logarithmicGraph u_raw) w = 0 := by
    rw [coordinateMeanCurvature_congr hgerm]
    exact minimal_surface_reparametrization (by rw [hkw]; exact ((regular q z₀ hz₀).1).of_le (by norm_num))
      (hk_sm.of_le (by norm_num)) (by rw [hkw]; exact minimal q)
  have hcurv_w : surfaceCurvatureScale Y q = chartCurvatureScale (logarithmicGraph u_raw) w := by
    unfold surfaceCurvatureScale
    have hreg_log : ∀ z ∈ S_K, ContDiffAt ℝ ∞ (logarithmicGraph u_raw) z ∧ Injective (fderiv ℝ (logarithmicGraph u_raw) z) :=
      fun z hz => ⟨logarithmicGraph_contDiffAt (hΨ_p z hz).2.1,
        logarithmicGraph_immersion ((hΨ_p z hz).2.1.differentiableAt (by simp))⟩
    have htr := local_minimal_curvature_scale_of_change hSK_open c.open_target hreg_log (regular q)
      hw (hkw.symm ▸ hz₀) hmin_w (by rw [hkw]; exact minimal q) hgerm (hk_sm.of_le (by norm_num))
    rw [hkw] at htr; exact htr.symm
  exact ⟨hmin_w, hcurv_w⟩

private lemma cm1_upgrade_pointwise_grad_curv
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {S_K : Set ℂ} (hSK_open : IsOpen S_K)
    {r_in h_slab ε : ℝ} (hε : 0 < ε)
    (hh_osc : 3 * h_slab ≤ min ε 1 * r_in / (2 ^ 30 : ℝ))
    {Ψ_raw : ℂ → M} {u_raw : ℂ → ℝ}
    (hΨ_p : ∀ w ∈ S_K, ContDiffAt ℝ ∞ u_raw w ∧ |u_raw w| ≤ h_slab)
    (hmin_curv : ∀ w ∈ S_K, coordinateMeanCurvature (logarithmicGraph u_raw) w = 0 ∧
      surfaceCurvatureScale Y (Ψ_raw w) = chartCurvatureScale (logarithmicGraph u_raw) w)
    {w : ℂ} (hr_gt_in : r_in < Real.exp w.re)
    (hball_sub : ball (w + logarithmicGraphStep) (1 / 4) ⊆ S_K) :
    fderiv ℝ (fun z => u_raw (z + logarithmicGraphStep)) w 1 ^ 2 +
      fderiv ℝ (fun z => u_raw (z + logarithmicGraphStep)) w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) ∧
    Real.sqrt 2 * surfaceCurvatureScale Y (Ψ_raw (w + logarithmicGraphStep)) * Real.exp w.re ≤ ε := by
  let w' : ℂ := w + logarithmicGraphStep
  have hw'_in : w' ∈ S_K := hball_sub (mem_ball_self (by norm_num))
  have hw'_re : w'.re = w.re := by simp [w', logarithmicGraphStep]
  set r : ℝ := Real.exp w.re
  have hr_pos : 0 < r := Real.exp_pos w.re
  let s := logarithmicGraphBranch w'
  let v : ℂ → ℝ := u_raw ∘ s
  have hbr_in : ∀ z ∈ ball (0 : ℂ) (r / 8),
      s z ∈ ball w' (1 / 4) ∧ AnalyticAt ℂ s z ∧ Complex.exp (s z) = Complex.exp w' + z := by
    intro z hz
    have hz_norm : ‖z‖ < r / 8 := by simpa [mem_ball_zero_iff] using hz
    have hdiv_norm : ‖z / Complex.exp w'‖ < 1 / 8 := by
      rw [norm_div, Complex.norm_exp, hw'_re, div_lt_iff₀ hr_pos]; linarith only [hz_norm]
    have hctrl := logarithmicGraphBranch_control (a := w') (w := z) (by
      rw [mem_ball_zero_iff, Complex.norm_exp, hw'_re]; linarith only [hz_norm, hr_pos])
    refine ⟨?_, hctrl.2.1, hctrl.2.2⟩
    rw [mem_ball, dist_eq_norm]
    change ‖(w' + Complex.log (1 + z / Complex.exp w')) - w'‖ < 1 / 4
    rw [add_sub_cancel_left]
    have hlb := norm_log_one_add_half_le_self (by linarith only [hdiv_norm] : ‖z / Complex.exp w'‖ ≤ 1 / 2)
    linarith only [hlb, hdiv_norm]
  have hv_sm_min : ∀ z ∈ ball (0 : ℂ) (r / 8),
      ContDiffAt ℝ ∞ v z ∧ MinimalGraphEquation v z ∧
      logarithmicGraph u_raw (s z) = ![(Complex.exp w').re, (Complex.exp w').im, 0] + euclideanGraph v z := by
    intro z hz
    have hbz := hbr_in z hz
    have hss : ContDiffAt ℝ ∞ s z := hbz.2.1.contDiffAt.restrict_scalars ℝ
    have hszK : s z ∈ S_K := hball_sub hbz.1
    have hsv : ContDiffAt ℝ ∞ v z := (hΨ_p _ hszK).1.comp z hss
    let c0 : Fin 3 → ℝ := ![(Complex.exp w').re, (Complex.exp w').im, 0]
    have heq_all : ∀ t ∈ ball (0 : ℂ) (r / 8), logarithmicGraph u_raw (s t) = c0 + euclideanGraph v t := fun t ht => by
      have he := (hbr_in t ht).2.2
      ext j; fin_cases j <;> simp [logarithmicGraph, euclideanGraph, c0, v, s, he, Complex.add_re, Complex.add_im]
    have hgerm : euclideanGraph v =ᶠ[𝓝 z] fun t => logarithmicGraph u_raw (s t) - c0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with t ht; rw [heq_all t ht]; abel
    have hcomp_min : coordinateMeanCurvature (logarithmicGraph u_raw ∘ s) z = 0 :=
      minimal_surface_reparametrization ((logarithmicGraph_contDiffAt (hΨ_p _ hszK).1).of_le (by norm_num))
        (hss.of_le (by norm_num)) (hmin_curv _ hszK).1
    have htr_min : coordinateMeanCurvature (fun t => logarithmicGraph u_raw (s t) - c0) z = 0 := by
      simpa only [one_smul, Function.comp_def] using
        coordinate_minimal_dilation_translation (a := 1) one_ne_zero c0 hcomp_min
    refine ⟨hsv, (euclideanGraph_zero_mean_curvature_iff (hsv.of_le (by norm_num))).mp ?_, heq_all z hz⟩
    rw [coordinateMeanCurvature_congr hgerm]; exact htr_min
  let h_osc : ℝ := min ε 1 * r / (2 ^ 30 : ℝ)
  have hhosc_pos : 0 < h_osc := by
    have hm : 0 < min ε 1 := lt_min hε zero_lt_one; dsimp only [h_osc]; positivity
  have hv_osc : ∀ z ∈ ball (0 : ℂ) (r / 8), |v z - v 0| < h_osc := fun z hz => by
    have hszK : s z ∈ S_K := hball_sub (hbr_in z hz).1
    have h1 := (hΨ_p _ hszK).2
    have h2 := (hΨ_p _ hw'_in).2
    have hv0 : v 0 = u_raw w' := by simp [v, s, logarithmicGraphBranch_center]
    rw [hv0]; change |u_raw (s z) - u_raw w'| < h_osc
    have htri : |u_raw (s z) - u_raw w'| ≤ |u_raw (s z)| + |u_raw w'| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u_raw (s z)) (-u_raw w')
    have hlt : min ε 1 * r_in / (2 ^ 30 : ℝ) < h_osc := by
      have hm : 0 < min ε 1 := lt_min hε zero_lt_one
      dsimp only [h_osc]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr_gt_in hm) (by positivity)
    have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans h2
    linarith only [htri, h1, h2, hh_osc, hlt, hh0]
  have hsm_cond : 4096 * h_osc / (r / 8) ≤ 1 / 3 := by
    have heq : 4096 * h_osc / (r / 8) = min ε 1 / (2 ^ 15 : ℝ) := by dsimp only [h_osc]; field_simp; ring
    rw [heq]; have := min_le_right ε 1; linarith only [this]
  obtain ⟨hvg, hvc⟩ := cm1_minimal_graph_small_osc_grad_and_curv (by positivity : 0 < r / 8) hhosc_pos hsm_cond
    (fun z hz => (hv_sm_min z hz).1) (fun z hz => (hv_sm_min z hz).2.1) hv_osc
  have hgrad_w : fderiv ℝ (fun z => u_raw (z + logarithmicGraphStep)) w 1 ^ 2 +
      fderiv ℝ (fun z => u_raw (z + logarithmicGraphStep)) w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := by
    have hfd_eq : fderiv ℝ (fun z => u_raw (z + logarithmicGraphStep)) w = fderiv ℝ u_raw w' := by
      have h := ((hΨ_p w' hw'_in).1.differentiableAt (by simp)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).add_const logarithmicGraphStep)
      simpa only [w', Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv
    have hslope_eq : utsMgGrad v 0 = utsMgSlope u_raw w' := by
      have h0 := uts_mg_branch_slope (u := u_raw) (ζ := w') (x := 0)
        (by rw [mem_ball_zero_iff, norm_zero, Complex.norm_exp, hw'_re]; exact half_pos hr_pos)
        (by rw [logarithmicGraphBranch_center]; exact (hΨ_p w' hw'_in).1.differentiableAt (by simp))
      simpa only [v, s, logarithmicGraphBranch_center] using h0
    have hnorm_u : ‖utsMgGrad u_raw w'‖ = r * ‖utsMgGrad v 0‖ := by
      rw [hslope_eq, uts_mg_slope_norm, ← mul_assoc, show r = Real.exp w'.re from hw'_re.symm ▸ rfl,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hvg' : ‖utsMgGrad v 0‖ ≤ ε := by
      have heq : 1024 * h_osc / (r / 8) = min ε 1 / (2 ^ 17 : ℝ) := by dsimp only [h_osc]; field_simp; ring
      rw [heq] at hvg; have := min_le_left ε 1; linarith only [hvg, this, hε]
    have hgn : fderiv ℝ u_raw w' 1 ^ 2 + fderiv ℝ u_raw w' I ^ 2 = ‖utsMgGrad u_raw w'‖ ^ 2 :=
      (uts_mg_grad_norm_sq u_raw w').symm
    rw [hfd_eq, hgn, hnorm_u, mul_pow, two_mul, Real.exp_add, ← sq]
    have h1 : ‖utsMgGrad v 0‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvg' 2
    nlinarith only [h1, sq_nonneg r]
  have hcurv_w : Real.sqrt 2 * surfaceCurvatureScale Y (Ψ_raw w') * r ≤ ε := by
    rw [(hmin_curv w' hw'_in).2]
    have hcurv_eq : chartCurvatureScale (logarithmicGraph u_raw) w' = chartCurvatureScale (euclideanGraph v) 0 := by
      let c0 : Fin 3 → ℝ := ![(Complex.exp w').re, (Complex.exp w').im, 0]
      have hreg_v : ∀ z ∈ ball (0 : ℂ) (r / 8),
          ContDiffAt ℝ ∞ (fun t => c0 + euclideanGraph v t) z ∧ Injective (fderiv ℝ (fun t => c0 + euclideanGraph v t) z) := fun z hz => by
        have hsv := (hv_sm_min z hz).1
        refine ⟨contDiffAt_const.add (euclideanGraph_contDiffAt hsv), ?_⟩
        rw [fderiv_const_add c0]; exact euclideanGraph_immersion (hsv.differentiableAt (by simp))
      have hreg_log : ∀ z ∈ S_K, ContDiffAt ℝ ∞ (logarithmicGraph u_raw) z ∧ Injective (fderiv ℝ (logarithmicGraph u_raw) z) :=
        fun z hz => ⟨logarithmicGraph_contDiffAt (hΨ_p z hz).1,
          logarithmicGraph_immersion ((hΨ_p z hz).1.differentiableAt (by simp))⟩
      have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) (r / 8) := mem_ball_self (by positivity)
      have hmin_c0 : coordinateMeanCurvature (fun t => c0 + euclideanGraph v t) 0 = 0 := by
        have hm0 := (euclideanGraph_zero_mean_curvature_iff ((hv_sm_min 0 h0_in).1.of_le (by norm_num))).mpr (hv_sm_min 0 h0_in).2.1
        simpa only [one_smul, sub_neg_eq_add, add_comm] using coordinate_minimal_dilation_translation (a := 1) one_ne_zero (-c0) hm0
      have hgerm_s : (fun t => c0 + euclideanGraph v t) =ᶠ[𝓝 (0 : ℂ)] logarithmicGraph u_raw ∘ s := by
        filter_upwards [isOpen_ball.mem_nhds h0_in] with t ht; exact ((hv_sm_min t ht).2.2).symm
      have htr := local_minimal_curvature_scale_of_change isOpen_ball hSK_open hreg_v hreg_log h0_in
        (by dsimp only [s]; rw [logarithmicGraphBranch_center]; exact hw'_in) hmin_c0
        (by dsimp only [s]; rw [logarithmicGraphBranch_center]; exact (hmin_curv w' hw'_in).1)
        hgerm_s (((hbr_in 0 h0_in).2.1.contDiffAt (n := 2)).restrict_scalars ℝ)
      dsimp only [s] at htr; rw [logarithmicGraphBranch_center] at htr; rw [← htr]
      have hdil := minimal_chart_curvature_scale_positive_dilation (X := euclideanGraph v)
        (e := OpenPartialHomeomorph.ofSet (ball (0 : ℂ) (r / 8)) isOpen_ball)
        (fun z hz => ⟨euclideanGraph_contDiffAt (hv_sm_min z hz).1,
          euclideanGraph_immersion ((hv_sm_min z hz).1.differentiableAt (by simp))⟩)
        h0_in ((euclideanGraph_zero_mean_curvature_iff ((hv_sm_min 0 h0_in).1.of_le (by norm_num))).mpr (hv_sm_min 0 h0_in).2.1)
        zero_lt_one (-c0)
      have hfun_eq : (fun t => (1 : ℝ) • (euclideanGraph v t - (-c0))) = fun t => c0 + euclideanGraph v t := by
        funext t; simp [add_comm]
      rw [hfun_eq, div_one] at hdil; exact hdil
    rw [hcurv_eq]
    have hvc_eq : 4194304 * h_osc / (r / 8) ^ 2 = min ε 1 / (4 * r) := by dsimp only [h_osc]; field_simp; ring
    rw [hvc_eq] at hvc
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hcurv_nn : 0 ≤ chartCurvatureScale (euclideanGraph v) 0 := by unfold chartCurvatureScale; exact Real.sqrt_nonneg _
    have hprod1 : chartCurvatureScale (euclideanGraph v) 0 * r ≤ min ε 1 / 4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4 * r)).mp hvc; linarith only [h]
    have hprod2 : Real.sqrt 2 * (chartCurvatureScale (euclideanGraph v) 0 * r) ≤ 2 * (min ε 1 / 4) :=
      mul_le_mul hsqrt2 hprod1 (mul_nonneg hcurv_nn hr_pos.le) (by norm_num)
    have hm := min_le_left ε 1
    linarith only [hprod2, hm, hε, show Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) 0 * r =
      Real.sqrt 2 * (chartCurvatureScale (euclideanGraph v) 0 * r) by ring]
  exact ⟨hgrad_w, hcurv_w⟩

/-! ### 2. Small-oscillation `AlmostFlatMultigraph` upgrade -/

theorem cm1_propIII11_small_osc_multigraph
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : ℕ} {r_K r_in r_out r_hi h_slab θ₀ ε : ℝ}
    (hrK_pos : 0 < r_K) (hr_in_eq : r_in = 2 * r_K) (hr_in_lt : r_in < r_out)
    (hrout_rhi : 1.4 * r_out ≤ r_hi) (hε : 0 < ε) (hθ₀_lo : -Real.pi < θ₀) (hθ₀_hi : θ₀ ≤ Real.pi)
    (hh_osc : 3 * h_slab ≤ min ε 1 * r_in / (2 ^ 30 : ℝ))
    {Ψ_raw : ℂ → M} {u_raw : ℂ → ℝ}
    (hΨ_c : ContinuousOn Ψ_raw
      {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧
        θ₀ - Real.pi / 5 < w.im ∧ w.im < θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8) + Real.pi / 5})
    (hΨ_p : ∀ w ∈ {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧
        θ₀ - Real.pi / 5 < w.im ∧ w.im < θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8) + Real.pi / 5},
      Y (Ψ_raw w) = logarithmicGraph u_raw w ∧ ContDiffAt ℝ ∞ u_raw w ∧ |u_raw w| ≤ h_slab ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_raw w)).symm) ((chartAt ℂ (Ψ_raw w)) (Ψ_raw w)))) :
    AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      (fun w => Ψ_raw (w + logarithmicGraphStep)) (fun w => u_raw (w + logarithmicGraphStep))
      r_in r_out (-Real.pi) N ε := by
  let θ_K : ℝ := θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8)
  have hθK_eq : θ_K = θ₀ + 2 * Real.pi * ((N : ℝ) + 3) := by dsimp only [θ_K]; push_cast; ring
  let S_K : Set ℂ := {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_K + Real.pi / 5}
  let S_out : Set ℂ := almostFlatLogRegion r_in r_out (-Real.pi) N
  let Ψ_g : ℂ → M := fun w => Ψ_raw (w + logarithmicGraphStep)
  let u_g : ℂ → ℝ := fun w => u_raw (w + logarithmicGraphStep)
  have hr_in_pos : 0 < r_in := by linarith only [hrK_pos, hr_in_eq]
  have hr_out_pos : 0 < r_out := hr_in_pos.trans hr_in_lt
  have hSK_open : IsOpen S_K :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
  have hqtr_lt_log14 : (1 / 4 : ℝ) < Real.log 1.4 := by
    have h1 : Real.exp (1 / 4 : ℝ) ^ 4 < (1.4 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have h2 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h2]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [he]
    have h2 : Real.exp (1 / 4 : ℝ) < 1.4 := by
      by_contra hge; push Not at hge
      exact not_le_of_gt h1 (pow_le_pow_left₀ (by norm_num) hge 4)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hqtr_lt_log2 : (1 / 4 : ℝ) < Real.log 2 := hqtr_lt_log14.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hshift_ball : ∀ w ∈ S_out, ball (w + logarithmicGraphStep) (1 / 4) ⊆ S_K := by
    intro w hw w' hw'
    have hd : ‖w' - (w + logarithmicGraphStep)‖ < 1 / 4 := by simpa [dist_eq_norm] using mem_ball.mp hw'
    have hre : |w'.re - w.re| < 1 / 4 := by
      have := (Complex.abs_re_le_norm _).trans_lt hd; simpa [logarithmicGraphStep] using this
    have him : |w'.im - (w.im + 2 * Real.pi)| < 1 / 4 := by
      have := (Complex.abs_im_le_norm _).trans_lt hd; simpa [logarithmicGraphStep] using this
    have hlog2 : Real.log r_in = Real.log 2 + Real.log r_K := by rw [hr_in_eq, Real.log_mul (by norm_num) hrK_pos.ne']
    have hlog14 : Real.log r_out + Real.log 1.4 ≤ Real.log r_hi := by
      rw [← Real.log_mul hr_out_pos.ne' (by norm_num)]; exact Real.log_le_log (by positivity) (by linarith only [hrout_rhi])
    refine ⟨by linarith only [hw.1, hlog2, hqtr_lt_log2, (abs_lt.mp hre).1],
      by linarith only [hw.2.1, hlog14, hqtr_lt_log14, (abs_lt.mp hre).2],
      by linarith only [hw.2.2.1, hθ₀_hi, (abs_lt.mp him).1, Real.pi_gt_three],
      by rw [hθK_eq]; nlinarith only [hw.2.2.2, hθ₀_lo, (abs_lt.mp him).2, Real.pi_gt_three]⟩
  have hshift_in : ∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_K := fun w hw =>
    hshift_ball w hw (mem_ball_self (by norm_num))
  have hmin_curv : ∀ w ∈ S_K, coordinateMeanCurvature (logarithmicGraph u_raw) w = 0 ∧
      surfaceCurvatureScale Y (Ψ_raw w) = chartCurvatureScale (logarithmicGraph u_raw) w := fun w hw =>
    cm1_upgrade_min_and_curv regular minimal hSK_open hΨ_c
      (fun z hz => let h := hΨ_p z hz; ⟨h.1, h.2.1, h.2.2.2⟩) hw
  have hgrad_curv : ∀ w ∈ S_out,
      fderiv ℝ u_g w 1 ^ 2 + fderiv ℝ u_g w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) ∧
      Real.sqrt 2 * surfaceCurvatureScale Y (Ψ_g w) * Real.exp w.re ≤ ε := fun w hw =>
    cm1_upgrade_pointwise_grad_curv hSK_open hε hh_osc
      (fun z hz => let h := hΨ_p z hz; ⟨h.2.1, h.2.2.1⟩) hmin_curv
      (by have := Real.exp_lt_exp.mpr hw.1; rwa [Real.exp_log hr_in_pos] at this)
      (hshift_ball w hw)
  have hexp_sh : ∀ z : ℂ, Complex.exp (z + logarithmicGraphStep) = Complex.exp z := fun z => by
    rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], mul_one]
  refine
    { orthogonal := fun _ _ => rfl
      continuous := hΨ_c.comp (continuous_id.add continuous_const).continuousOn hshift_in
      graph := fun w hw => by
        change Y (Ψ_raw (w + logarithmicGraphStep)) = logarithmicGraph u_g w
        rw [(hΨ_p _ (hshift_in w hw)).1]
        ext j; fin_cases j <;> simp [logarithmicGraph, u_g, hexp_sh w]
      smooth := fun w hw => (hΨ_p _ (hshift_in w hw)).2.1.comp w (contDiffAt_id.add contDiffAt_const)
      minimal := fun w hw => by
        have hgerm : logarithmicGraph u_g =ᶠ[𝓝 w] logarithmicGraph u_raw ∘ (fun z : ℂ => z + logarithmicGraphStep) :=
          Filter.Eventually.of_forall fun z => by
            ext j; fin_cases j <;> simp [logarithmicGraph, u_g, hexp_sh z]
        rw [coordinateMeanCurvature_congr hgerm]
        exact minimal_surface_reparametrization
          ((logarithmicGraph_contDiffAt (hΨ_p _ (hshift_in w hw)).2.1).of_le (by norm_num))
          (contDiffAt_id.add contDiffAt_const)
          (hmin_curv _ (hshift_in w hw)).1
      gradient := fun w hw => (hgrad_curv w hw).1
      curvature := fun w hw => (hgrad_curv w hw).2 }

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_small_osc_multigraph
