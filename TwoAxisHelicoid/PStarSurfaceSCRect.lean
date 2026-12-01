import TwoAxisHelicoid.PStarSurfaceSCInduction
import TwoAxisHelicoid.PStarSurfaceWedgeGeom

/-!
# Surface Bridge Module 4B-2: Surface Lemma AL (`pstar_surface_lemma_AL`)

Applies `pstar_sc_trapezoid_induction` (`TwoAxisHelicoid.PStarSurfaceSCInduction`) to construct a connected
nonempty subset `G_SC ⊆ V₀` inside `(oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d(yV, ·) < t / 2}`
with `Area_{V₀}(G_SC) ≥ ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s))`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSCRect

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Steps 5–6 Helpers: 3-Piece Distance Bound & Area Lower Bound on `R_AL` -/

theorem pstar_sc_rect_dist_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_pos : 0 < t) (hRloc_64 : 64 * C₂ * t < R_loc)
    (hRloc_100 : 100 * C₂ * s < R_loc)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hTsc_orth : ∀ a b : Fin 3 → ℝ, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    {Ψ_g : ℂ → M} {Ψ_gV : ℂ → V₀} {u_g : ℂ → ℝ}
    (hΨgV_eq : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N, ιV (Ψ_gV w) = Ψ_g w)
    (hΨ_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      T_sc (Y (Ψ_g w) - Y y) = logarithmicGraph u_g w)
    (hΨ_sl : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N, ‖utsMgSlope u_g w‖ ≤ ε)
    (hΨ_mg : SublinearSepMinimalGraph u_g (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    {θ_near : ℝ} (hθn_lo : -(2 * Real.pi * (N : ℝ)) < θ_near) (hθn_hi : θ_near < 0)
    (hθn_edist : thinSlabIntrinsicEDist d y (Ψ_g ((Real.log s : ℂ) + (θ_near : ℂ) * I)) ≤ ENNReal.ofReal (2 * s))
    {A_0 c δ_EP x_0 x_lo x_hi x_right : ℝ} {K_steps K_t : ℕ}
    (hA0_100 : 100 ≤ A_0) (hA0_rin : 2 * pstarWedgeRin N ε C₁ ≤ A_0)
    (h32_Danc : 32 * (3 + 4 * Real.pi * (N : ℝ) + 2 * A_0) * s ≤ t)
    (hc_ge6 : 6 ≤ c) (hδ_pos : 0 < δ_EP)
    (hx0_eq : x_0 = Real.log (A_0 * s)) (hxlo_eq : x_lo = Real.log (t / (12 * c)))
    (hxhi_eq : x_hi = Real.log (t / 12)) (hxR_eq : x_right = Real.log (t / 4))
    (hgap_log : Real.pi + 4 ≤ x_lo - x_0) (hx0_lt_xlo : x_0 < x_lo)
    (hxlo_lt_xhi : x_lo < x_hi) (hxhi_lt_xR : x_hi < x_right)
    (h2piKt_le : 2 * Real.pi * (K_t : ℝ) ≤ c * (x_lo - x_0))
    (hcap_ge : c * (x_right - x_0) ≤ -Real.pi + (K_steps : ℝ) * (δ_EP / 4))
    {Φ_K : ℂ → V₀} {u_K : ℂ → ℝ}
    (hgr_K : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N K_steps, T_sc (Y (ιV (Φ_K z)) - Y y) = logarithmicGraph u_K z)
    (hmg_K : SublinearSepMinimalGraph u_K (pstarSCU x_0 x_right c δ_EP N K_steps))
    (hagree_K : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N K_steps,
      z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N → Φ_K z = Ψ_gV z ∧ u_K z = u_g z)
    (hRAL_cl_T : ∀ w : ℂ, x_lo ≤ w.re → w.re ≤ x_hi → 0 ≤ w.im → w.im ≤ 2 * Real.pi * (K_t : ℝ) →
      w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N K_steps) :
    ∀ w ∈ {w : ℂ | x_lo < w.re ∧ w.re < x_hi ∧ 0 < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ)},
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV (Φ_K w) ∧
      riemannianEDistOf g_m yV (Φ_K w) < ENNReal.ofReal (t / 2) := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hA0_pos : 0 < A_0 := by linarith only [hA0_100]
  have hc_pos : 0 < c := by linarith only [hc_ge6]
  have hx0_lt_xR : x_0 < x_right := hx0_lt_xlo.trans (hxlo_lt_xhi.trans hxhi_lt_xR)
  let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
  let U_K := pstarSCU x_0 x_right c δ_EP N K_steps
  have hUK_open : IsOpen U_K := pstarSCU_isOpen _ _ _ _ _ _
  let w_a : ℂ := (x_0 : ℂ) + (-Real.pi : ℂ) * I
  have hwa_Ω : w_a ∈ Ω_g := by
    have h1 : s / 4 < A_0 * s := by nlinarith only [hA0_100, hs]
    have h2 : A_0 * s < R_loc / (2 * C₂) := by
      have : A_0 * s < t / 4 := by
        have := Real.exp_lt_exp.mpr hx0_lt_xR
        rw [hx0_eq, hxR_eq, Real.exp_log (by positivity), Real.exp_log (by positivity)] at this; exact this
      rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [this, hRloc_64, hC₂_pos, ht_pos]
    have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact ⟨by simp [w_a, hx0_eq]; exact Real.log_lt_log (by positivity) h1,
      by simp [w_a, hx0_eq]; exact Real.log_lt_log (by positivity) h2,
      by simp [w_a]; nlinarith only [hN_ge24, hpi3],
      by simp [w_a]; linarith only [hpi]⟩
  have hwa_UK : w_a ∈ U_K := by
    simp only [U_K, pstarSCU, mem_iUnion, exists_prop]
    have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    have hK_nn : 0 ≤ (K_steps : ℝ) * (δ_EP / 4) := mul_nonneg (Nat.cast_nonneg K_steps) (by linarith only [hδ_pos])
    exact ⟨w_a, ⟨by simp [w_a], by simp [w_a]; exact hx0_lt_xR.le,
      by simp [w_a]; nlinarith only [hN_ge24, hpi3],
      by simp [w_a]; linarith only [hK_nn, hpi], by simp [w_a]; linarith only [hpi]⟩, mem_ball_self hδ_pos⟩
  have hpiece1 : riemannianEDistOf g_m yV (Φ_K w_a) ≤ ENNReal.ofReal (t / 32) := by
    rw [(hagree_K w_a hwa_UK hwa_Ω).1]
    set w_near : ℂ := (Real.log s : ℂ) + (θ_near : ℂ) * I
    have hwn_Ω : w_near ∈ Ω_g :=
      ⟨by simp [w_near]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp [w_near]; exact Real.log_lt_log hs (by
         rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
       by simpa [w_near] using hθn_lo,
       by have h0 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          simpa [w_near, h0] using hθn_hi⟩
    have hd_near : riemannianEDistOf g_m yV (Ψ_gV w_near) ≤ ENNReal.ofReal (3 * s) := by
      have hinside : dist (coordinateToEuclidean (Y (ιV yV))) 0 + 3 * s < 2 * r := by
        rw [hιV_y]; nlinarith only [hRloc_100, hC₂, hRloc_ball, hs]
      have hlt : riemannianEDistOf g_m yV (Ψ_gV w_near) < ENNReal.ofReal (3 * s) := by
        rw [hEdistV yV (by positivity) hinside, hιV_y, hΨgV_eq w_near hwn_Ω]
        exact hθn_edist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
      exact hlt.le
    have hgrad_g : ∀ w ∈ Ω_g, fderiv ℝ u_g w 1 ^ 2 + fderiv ℝ u_g w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) :=
      fun w hw => by
        have hsl := hΨ_sl w hw
        rw [uts_mg_slope_norm] at hsl
        have hgn : ‖utsMgGrad u_g w‖ ≤ ε * Real.exp w.re := by
          have := mul_le_mul_of_nonneg_left hsl (Real.exp_pos w.re).le
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
          linarith only [this]
        have hsq : ‖utsMgGrad u_g w‖ ^ 2 ≤ (ε * Real.exp w.re) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgn 2
        rw [uts_mg_grad_norm_sq, mul_pow, show Real.exp w.re ^ 2 = Real.exp (2 * w.re) by
          rw [sq, ← Real.exp_add]; congr 1; ring] at hsq
        exact hsq
    have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
      hΨ_mg.smooth (fun w hw => by simp only [Function.comp_apply, hιV_y]; rw [hΨgV_eq w hw]; exact hΨ_gr w hw)
      hgrad_g hs (by norm_num : (0 : ℝ) ≤ 3) hε0.le hε1000 (by positivity) (by linarith only [hs])
      (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
      (by nlinarith only [hA0_100, hs] : s ≤ A_0 * s) hθn_lo
      (by have h0 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          linarith only [hθn_hi, h0])
      hd_near hwa_Ω (by simp [w_a, hx0_eq, Real.exp_log (by positivity : 0 < A_0 * s)])
    refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith only [h32_Danc]
  have hslope_UK : ∀ z ∈ U_K, ‖utsMgSlope u_K z‖ ≤ 1 := fun z hz => by
    rw [uts_mg_slope_norm]
    have hg := hmg_K.gradient z hz
    have hgn : ‖utsMgGrad u_K z‖ ≤ Real.exp z.re := by
      have hsq : ‖utsMgGrad u_K z‖ ^ 2 ≤ Real.exp z.re ^ 2 := by
        rw [uts_mg_grad_norm_sq, show Real.exp z.re ^ 2 = Real.exp (2 * z.re) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
        linarith only [hg, Real.exp_pos (2 * z.re)]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
    calc Real.exp (-z.re) * ‖utsMgGrad u_K z‖
        ≤ Real.exp (-z.re) * Real.exp z.re := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  intro w hw
  have hw_UK : w ∈ U_K := by
    simp only [U_K, pstarSCU, mem_iUnion, exists_prop]
    exact ⟨w, hRAL_cl_T w hw.1.le hw.2.1.le hw.2.2.1.le hw.2.2.2.le, mem_ball_self hδ_pos⟩
  have hrin_nn : 0 ≤ pstarWedgeRin N ε C₁ := by
    have h8 := pstarWedgeR1_ge_8 N ε C₁; unfold pstarWedgeR1 at h8; linarith only [h8]
  constructor
  · by_contra hle; push Not at hle
    have hdist := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV
      (mul_nonneg hrin_nn hs.le) hle
    simp only [Function.comp_apply, hιV_y] at hdist; rw [dist_comm] at hdist
    have hnsq : dist (coordinateToEuclidean (Y (ιV (Φ_K w)))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + (u_K w) ^ 2 := by
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T_sc hTsc_orth, hgr_K w hw_UK,
        coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      linarith only [hxy]
    have hge : Real.exp w.re ≤ dist (coordinateToEuclidean (Y (ιV (Φ_K w)))) (coordinateToEuclidean (Y y)) :=
      (sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u_K w)])
    have hgt : A_0 * s < Real.exp w.re := by
      rw [← Real.exp_log (by positivity : 0 < A_0 * s), ← hx0_eq]; exact Real.exp_lt_exp.mpr (hx0_lt_xlo.trans hw.1)
    nlinarith only [hdist, hge, hgt, hA0_rin, hrin_nn, hs]
  · set w_b : ℂ := (x_lo : ℂ) + (w.im : ℂ) * I
    set c_w : ℝ := (w.im + Real.pi) / (x_lo - x_0)
    have hcw_pos : 0 ≤ c_w := div_nonneg (by linarith only [hw.2.2.1, hpi]) (sub_nonneg.mpr hx0_lt_xlo.le)
    have hcw_le : c_w ≤ c + 1 := by
      dsimp only [c_w]; rw [div_le_iff₀ (sub_pos.mpr hx0_lt_xlo)]
      nlinarith only [hw.2.2.2, h2piKt_le, hgap_log, hpi]
    have hseg2 : ∀ x ∈ Icc x_0 x_lo, (x : ℂ) + (((-Real.pi : ℝ) : ℂ) + (c_w : ℂ) * ((x : ℂ) - (x_0 : ℂ))) * I ∈ U_K := by
      intro x hx
      simp only [U_K, pstarSCU, mem_iUnion, exists_prop]
      refine ⟨(x : ℂ) + (((-Real.pi : ℝ) : ℂ) + (c_w : ℂ) * ((x : ℂ) - (x_0 : ℂ))) * I, ?_, mem_ball_self hδ_pos⟩
      have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
      have hlam_le : (x - x_0) / (x_lo - x_0) ≤ 1 :=
        (div_le_one (sub_pos.mpr hx0_lt_xlo)).mpr (sub_le_sub_right hx.2 x_0)
      have hlam_nn : 0 ≤ (x - x_0) / (x_lo - x_0) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hx0_lt_xlo).le
      have him_conv : -Real.pi + c_w * (x - x_0) =
          (1 - (x - x_0) / (x_lo - x_0)) * (-Real.pi) + ((x - x_0) / (x_lo - x_0)) * w.im := by
        dsimp only [c_w]; field_simp [(sub_pos.mpr hx0_lt_xlo).ne']; ring
      have him_sl : -Real.pi + c_w * (x - x_0) ≤ c * (x - x_0) := by
        rw [him_conv]
        have h1 : (1 - (x - x_0) / (x_lo - x_0)) * (-Real.pi) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith only [hlam_le]) (by linarith only [hpi])
        have h2 : ((x - x_0) / (x_lo - x_0)) * w.im ≤ ((x - x_0) / (x_lo - x_0)) * (c * (x_lo - x_0)) :=
          mul_le_mul_of_nonneg_left (hw.2.2.2.le.trans h2piKt_le) hlam_nn
        have h3 : ((x - x_0) / (x_lo - x_0)) * (c * (x_lo - x_0)) = c * (x - x_0) := by
          field_simp [(sub_pos.mpr hx0_lt_xlo).ne']
        linarith only [h1, h2, h3]
      have hre_z : ((x : ℂ) + (((-Real.pi : ℝ) : ℂ) + (c_w : ℂ) * ((x : ℂ) - (x_0 : ℂ))) * I).re = x := by simp
      have him_z : ((x : ℂ) + (((-Real.pi : ℝ) : ℂ) + (c_w : ℂ) * ((x : ℂ) - (x_0 : ℂ))) * I).im = -Real.pi + c_w * (x - x_0) := by simp
      have him_cap : -Real.pi + c_w * (x - x_0) ≤ -Real.pi + (K_steps : ℝ) * (δ_EP / 4) :=
        him_sl.trans ((mul_le_mul_of_nonneg_left
          (sub_le_sub_right (hx.2.trans (hxlo_lt_xhi.le.trans hxhi_lt_xR.le)) x_0) hc_pos.le).trans hcap_ge)
      exact ⟨by rw [hre_z]; exact hx.1,
        by rw [hre_z]; exact hx.2.trans (hxlo_lt_xhi.le.trans hxhi_lt_xR.le),
        by rw [him_z]; nlinarith only [hcw_pos, hx.1, hN_ge24, hpi3],
        by rw [him_z]; exact him_cap,
        by rw [him_z, hre_z]; exact him_sl⟩
    have hpiece2 := pstar_surface_log_graph_diag_dist g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
      (Ψ := Φ_K) (u := u_K) (U := U_K) (θ₀ := -Real.pi) (c := c_w) (ε := 1)
      hUK_open hmg_K.smooth (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hgr_K ζ hζ)
      hx0_lt_xlo.le hcw_pos zero_le_one hseg2 (fun x hx => hslope_UK _ (hseg2 x hx))
    have hwa_eq : (x_0 : ℂ) + ((-Real.pi : ℝ) : ℂ) * I = w_a := by simp [w_a]
    have hcw_eq : -Real.pi + c_w * (x_lo - x_0) = w.im := by
      dsimp only [c_w]; field_simp [(sub_pos.mpr hx0_lt_xlo).ne']; ring
    have hwb_eq : (x_lo : ℂ) + (((-Real.pi : ℝ) : ℂ) + (c_w : ℂ) * ((x_lo : ℂ) - (x_0 : ℂ))) * I = w_b := by
      apply Complex.ext <;> simp [w_b, hcw_eq]
    rw [hwa_eq, hwb_eq] at hpiece2
    have hpiece2_le : riemannianEDistOf g_m (Φ_K w_a) (Φ_K w_b) ≤ ENNReal.ofReal ((2 / 9 : ℝ) * t) := by
      refine hpiece2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp_lo : Real.exp x_lo = t / (12 * c) := by rw [hxlo_eq]; exact Real.exp_log (by positivity)
      have h1 : (1 + 1) * (1 + c_w) * (Real.exp x_lo - Real.exp x_0) ≤ 2 * (c + 2) * (t / (12 * c)) := by
        have hpos0 := Real.exp_pos x_0
        have hdiff_nn : 0 ≤ Real.exp x_lo - Real.exp x_0 := sub_nonneg.mpr (Real.exp_le_exp.mpr hx0_lt_xlo.le)
        have hdiff_le : Real.exp x_lo - Real.exp x_0 ≤ t / (12 * c) := by linarith only [hexp_lo, hpos0]
        have htc_nn : 0 ≤ t / (12 * c) := by positivity
        nlinarith only [hdiff_nn, hdiff_le, hcw_le, hcw_pos, htc_nn, hc_pos]
      have h2 : 2 * (c + 2) * (t / (12 * c)) ≤ (2 / 9 : ℝ) * t := by
        rw [show 2 * (c + 2) * (t / (12 * c)) = ((c + 2) / (6 * c)) * t by ring]
        refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
        rw [div_le_iff₀ (by positivity)]; linarith only [hc_ge6]
      linarith only [h1, h2]
    have hseg3 : ∀ x ∈ Icc x_lo w.re, (x : ℂ) + ((w.im : ℂ) + ((0 : ℝ) : ℂ) * ((x : ℂ) - (x_lo : ℂ))) * I ∈ U_K := fun x hx => by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, U_K, pstarSCU, mem_iUnion, exists_prop]
      exact ⟨(x : ℂ) + (w.im : ℂ) * I, hRAL_cl_T _ (by simp; exact hx.1)
        (by simp; exact hx.2.trans hw.2.1.le) (by simp; exact hw.2.2.1.le) (by simp; exact hw.2.2.2.le),
        mem_ball_self hδ_pos⟩
    have hpiece3 := pstar_surface_log_graph_diag_dist g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
      (Ψ := Φ_K) (u := u_K) (U := U_K) (θ₀ := w.im) (c := 0) (ε := 1)
      hUK_open hmg_K.smooth (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hgr_K ζ hζ)
      hw.1.le le_rfl zero_le_one hseg3 (fun x hx => hslope_UK _ (hseg3 x hx))
    have hw_form : (w.re : ℂ) + ((w.im : ℂ) + ((0 : ℝ) : ℂ) * ((w.re : ℂ) - (x_lo : ℂ))) * I = w := by apply Complex.ext <;> simp
    rw [hw_form] at hpiece3
    have hpiece3_le : riemannianEDistOf g_m (Φ_K w_b) (Φ_K w) ≤ ENNReal.ofReal (t / 6) := by
      refine hpiece3.trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp_w : Real.exp w.re < t / 12 := by
        rw [← Real.exp_log (by positivity : 0 < t / 12), ← hxhi_eq]; exact Real.exp_lt_exp.mpr hw.2.1
      linarith only [hexp_w, Real.exp_pos x_lo]
    have htot : riemannianEDistOf g_m yV (Φ_K w) ≤
        riemannianEDistOf g_m yV (Φ_K w_a) + (riemannianEDistOf g_m (Φ_K w_a) (Φ_K w_b) +
          riemannianEDistOf g_m (Φ_K w_b) (Φ_K w)) :=
      (riemannianEDistOf_triangle g_m yV (Φ_K w_a) (Φ_K w)).trans
        (add_le_add le_rfl (riemannianEDistOf_triangle g_m (Φ_K w_a) (Φ_K w_b) (Φ_K w)))
    refine htot.trans_lt ?_
    have hsum_le : riemannianEDistOf g_m yV (Φ_K w_a) + (riemannianEDistOf g_m (Φ_K w_a) (Φ_K w_b) +
          riemannianEDistOf g_m (Φ_K w_b) (Φ_K w)) ≤
        ENNReal.ofReal (t / 32 + ((2 / 9 : ℝ) * t + t / 6)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hpiece1 (add_le_add hpiece2_le hpiece3_le)
    exact hsum_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))

theorem pstar_sc_rect_area_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ M_sh : ℝ}
    (hs : 0 < s) (hC₂ : 8 ≤ C₂) (hM : 1 ≤ M_sh)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_pos : 0 < t) (hRloc_64 : 64 * C₂ * t < R_loc)
    (h100s_lt_t4 : 100 * s < t / 4)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hTsc_orth : ∀ a b : Fin 3 → ℝ, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    {c δ_EP x_0 x_lo x_hi x_right : ℝ} {K_steps K_t : ℕ}
    (hc_ge6 : 6 ≤ c) (hδ_pos : 0 < δ_EP)
    (hxlo_eq : x_lo = Real.log (t / (12 * c))) (hxhi_eq : x_hi = Real.log (t / 12))
    (hxlo_lt_xhi : x_lo < x_hi)
    (hKt_ge : (1 / 2 : ℝ) * M_sh * Real.log (t / s) ≤ (K_t : ℝ))
    {Φ_K : ℂ → V₀} {u_K : ℂ → ℝ}
    (hgr_K : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N K_steps, T_sc (Y (ιV (Φ_K z)) - Y y) = logarithmicGraph u_K z)
    (hmg_K : SublinearSepMinimalGraph u_K (pstarSCU x_0 x_right c δ_EP N K_steps))
    (hpos_K : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N K_steps, 0 ≤ z.im → ιV (Φ_K z) ∈ oh.SigmaMinus ∧ ιV (Φ_K z) ∉ oh.Ehat)
    (hRAL_cl_T : ∀ w : ℂ, x_lo ≤ w.re → w.re ≤ x_hi → 0 ≤ w.im → w.im ≤ 2 * Real.pi * (K_t : ℝ) →
      w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N K_steps)
    (hRbox_sub : {w : ℂ | x_lo - δ_EP / 2 < w.re ∧ w.re < x_hi + δ_EP / 2 ∧
      -(δ_EP / 2) < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ) + δ_EP / 2} ⊆ pstarSCU x_0 x_right c δ_EP N K_steps)
    (hΦK_inj_box : InjOn Φ_K {w : ℂ | x_lo - δ_EP / 2 < w.re ∧ w.re < x_hi + δ_EP / 2 ∧
      -(δ_EP / 2) < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ) + δ_EP / 2})
    (hRAL_dist : ∀ w ∈ {w : ℂ | x_lo < w.re ∧ w.re < x_hi ∧ 0 < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ)},
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV (Φ_K w) ∧
      riemannianEDistOf g_m yV (Φ_K w) < ENNReal.ofReal (t / 2)) :
    ∃ G_SC : Set V₀,
      G_SC.Nonempty ∧ IsPreconnected G_SC ∧
      (∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
        ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
        riemannianEDistOf g_m yV q < ENNReal.ofReal (t / 2)) ∧
      ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s)) ≤
        riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m G_SC := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hc_pos : 0 < c := by linarith only [hc_ge6]
  let U_K := pstarSCU x_0 x_right c δ_EP N K_steps
  let R_AL : Set ℂ := {w : ℂ | x_lo < w.re ∧ w.re < x_hi ∧ 0 < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ)}
  let R_box : Set ℂ := {w : ℂ | x_lo - δ_EP / 2 < w.re ∧ w.re < x_hi + δ_EP / 2 ∧
    -(δ_EP / 2) < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ) + δ_EP / 2}
  have hRbox_open : IsOpen R_box :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  obtain ⟨Φ_d, hΦd_coe, hΦd_src, -, -, hΦd_dens⟩ :=
    pstar_surface_log_graph_partialDiffeomorph g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
      hRbox_open hΦK_inj_box (fun w hw => hmg_K.smooth w (hRbox_sub hw))
      (fun w hw => by simp only [Function.comp_apply, hιV_y]; exact hgr_K w (hRbox_sub hw))
  have hRAL_open : IsOpen R_AL :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hKt_pos : 0 < (K_t : ℝ) := by
    have hlog_pos : 0 < Real.log (t / s) := Real.log_pos ((one_lt_div hs).mpr (by linarith only [h100s_lt_t4, hs]))
    nlinarith only [hKt_ge, hM, hlog_pos]
  have hRAL_ne : R_AL.Nonempty :=
    ⟨((x_lo + x_hi) / 2 : ℂ) + ((Real.pi * (K_t : ℝ)) : ℂ) * I,
      by simp; linarith only [hxlo_lt_xhi], by simp; linarith only [hxlo_lt_xhi],
      by simp; exact mul_pos hpi hKt_pos, by simp; nlinarith only [hpi, hKt_pos]⟩
  have hRAL_conv : Convex ℝ R_AL := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    simp only [R_AL, Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hlt : ∀ {p q b₀ : ℝ}, b₀ < p → b₀ < q → b₀ < t₁ * p + t₂ * q := fun {p q b₀} hp hq => by
      rcases eq_or_lt_of_le ht₁ with rfl | h1
      · have ht2 : t₂ = 1 := by linarith only [hsum]
        rw [ht2]; linarith only [hq]
      · have hp1 := mul_lt_mul_of_pos_left hp h1
        have hq2 := mul_le_mul_of_nonneg_left hq.le ht₂
        have hb0 : (t₁ + t₂) * b₀ = b₀ := by rw [hsum, one_mul]
        linarith only [hp1, hq2, hb0]
    have hgt : ∀ {p q b₀ : ℝ}, p < b₀ → q < b₀ → t₁ * p + t₂ * q < b₀ := fun {p q b₀} hp hq => by
      rcases eq_or_lt_of_le ht₁ with rfl | h1
      · have ht2 : t₂ = 1 := by linarith only [hsum]
        rw [ht2]; linarith only [hq]
      · have hp1 := mul_lt_mul_of_pos_left hp h1
        have hq2 := mul_le_mul_of_nonneg_left hq.le ht₂
        have hb0 : (t₁ + t₂) * b₀ = b₀ := by rw [hsum, one_mul]
        linarith only [hp1, hq2, hb0]
    exact ⟨hlt ha.1 hb.1, hgt ha.2.1 hb.2.1, hlt ha.2.2.1 hb.2.2.1, hgt ha.2.2.2 hb.2.2.2⟩
  let G_SC : Set V₀ := Φ_K '' R_AL
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
  have hG_sub_ball : G_SC ⊆ {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (t / 2)} := by
    rintro q ⟨w, hw, rfl⟩; exact (hRAL_dist w hw).2.le
  have hG_fin : μ G_SC ≠ ⊤ := by
    have hcomp := hCompV yV (ρ := t / 2) (by positivity) (by rw [hιV_y]; nlinarith only [hRloc_64, hC₂, hRloc_ball, ht_pos])
    exact ne_top_of_le_ne_top ((measure_mono hG_sub_ball).trans_lt hcomp.measure_lt_top).ne le_rfl
  have harea_eq : (μ G_SC).toReal =
      ∫ z in R_AL, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ_d : ℂ → V₀)) z := by
    have h1 : (μ G_SC).toReal = ∫ _q in G_SC, (1 : ℝ) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [h1]
    have hG_eq : G_SC = Φ_d '' R_AL := by dsimp only [G_SC]; rw [hΦd_coe]
    rw [hG_eq, pstar_surface_log_graph_rect_setIntegral g_m Φ_d (δ := δ_EP / 4) (by positivity)
      (by rw [hΦd_src]; intro w hw; exact ⟨by linarith only [hw.1], by linarith only [hw.2.1],
        by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩)
      (fun _ => (1 : ℝ)) hRAL_open.measurableSet (subset_refl R_AL)]
    simp only [mul_one]
  have harea_ge : (M_sh / 100) * t ^ 2 * Real.log (t / s) ≤ (μ G_SC).toReal := by
    rw [harea_eq]
    have hRAL_sub_box : R_AL ⊆ R_box := fun w hw =>
      ⟨by linarith only [hw.1, hδ_pos], by linarith only [hw.2.1, hδ_pos],
       by linarith only [hw.2.2.1, hδ_pos], by linarith only [hw.2.2.2, hδ_pos]⟩
    have hdens_ge : ∀ z ∈ R_AL, Real.exp (2 * z.re) ≤
        metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ_d : ℂ → V₀)) z := fun z hz => by
      rw [hΦd_dens z (hRAL_sub_box hz)]
      have hsq : 1 ≤ Real.sqrt (1 + ‖utsMgSlope u_K z‖ ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖utsMgSlope u_K z‖])
      nlinarith only [hsq, Real.exp_pos (2 * z.re)]
    have hRcl_comp : IsCompact (closure R_AL) := by
      have hsub : R_AL ⊆ closedBall (0 : ℂ) (|x_lo| + |x_hi| + 2 * Real.pi * (K_t : ℝ) + 1) := fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hre : |z.re| ≤ |x_lo| + |x_hi| := by
          rw [abs_le]; constructor
          · linarith only [hz.1, neg_abs_le x_lo, abs_nonneg x_hi]
          · linarith only [hz.2.1, le_abs_self x_hi, abs_nonneg x_lo]
        have him : |z.im| ≤ 2 * Real.pi * (K_t : ℝ) := by
          rw [abs_of_pos hz.2.2.1]; exact hz.2.2.2.le
        exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hre, him])
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closedBall)
    have hint_exp : IntegrableOn (fun z : ℂ => Real.exp (2 * z.re)) R_AL volume :=
      ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn.integrableOn_compact
        hRcl_comp).mono_set subset_closure
    have hint_dens : IntegrableOn (fun z : ℂ => metricCartesianAreaDensity
        (pullbackMetricCoefficients g_m (Φ_d : ℂ → V₀)) z) R_AL volume := by
      have h1 : ∀ z ∈ R_AL, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ_d : ℂ → V₀)) z =
          Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u_K z‖ ^ 2) := fun z hz => hΦd_dens z (hRAL_sub_box hz)
      have hcont_d : ContinuousOn (fun z : ℂ => Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u_K z‖ ^ 2))
          (closure R_AL) := by
        have hcl_sub : closure R_AL ⊆ R_box := fun z hz => by
          have h1 : R_AL ⊆ {w : ℂ | x_lo ≤ w.re ∧ w.re ≤ x_hi ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi * (K_t : ℝ)} :=
            fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
          have hcl_c : IsClosed {w : ℂ | x_lo ≤ w.re ∧ w.re ≤ x_hi ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi * (K_t : ℝ)} :=
            (isClosed_le continuous_const Complex.continuous_re).inter
              ((isClosed_le Complex.continuous_re continuous_const).inter
                ((isClosed_le continuous_const Complex.continuous_im).inter
                  (isClosed_le Complex.continuous_im continuous_const)))
          have hm := closure_minimal h1 hcl_c hz
          exact ⟨by linarith only [hm.1, hδ_pos], by linarith only [hm.2.1, hδ_pos],
            by linarith only [hm.2.2.1, hδ_pos], by linarith only [hm.2.2.2, hδ_pos]⟩
        have hsm2 : ContDiffOn ℝ 2 u_K R_box := fun z hz =>
          ((hmg_K.smooth z (hRbox_sub hz)).of_le (by simp)).contDiffWithinAt
        have hfd_cont : ContinuousOn (fderiv ℝ u_K) R_box :=
          (hsm2.fderiv_of_isOpen (m := 1) hRbox_open (by norm_num)).continuousOn
        have hsl_cont : ContinuousOn (fun z => ‖utsMgSlope u_K z‖ ^ 2) R_box := by
          have heq : ∀ z : ℂ, ‖utsMgSlope u_K z‖ ^ 2 =
              Real.exp (-2 * z.re) * (fderiv ℝ u_K z 1 ^ 2 + fderiv ℝ u_K z I ^ 2) := fun z => by
            rw [uts_mg_slope_norm, mul_pow, uts_mg_grad_norm_sq, ← Real.exp_nat_mul]; congr 2; ring
          simp_rw [heq]
          exact ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn).mul
            (((hfd_cont.clm_apply continuousOn_const).pow 2).add ((hfd_cont.clm_apply continuousOn_const).pow 2))
        exact (((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hsl_cont))).mono hcl_sub
      exact ((hcont_d.integrableOn_compact hRcl_comp).mono_set subset_closure).congr_fun
        (fun z hz => (h1 z hz).symm) hRAL_open.measurableSet
    have hmono := setIntegral_mono_on hint_exp hint_dens hRAL_open.measurableSet hdens_ge
    have hcomp_int : ∫ z in R_AL, Real.exp (2 * z.re) =
        (2 * Real.pi * (K_t : ℝ)) * ((Real.exp (2 * x_hi) - Real.exp (2 * x_lo)) / 2) := by
      have hmp := Complex.volume_preserving_equiv_real_prod
      have hpre : R_AL = Complex.measurableEquivRealProd ⁻¹' (Ioo x_lo x_hi ×ˢ Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ))) := by
        ext z; simp [R_AL, Complex.measurableEquivRealProd, mem_prod, mem_Ioo, and_assoc]
      rw [hpre]
      have hchg := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => Real.exp (2 * p.1)) (Ioo x_lo x_hi ×ˢ Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ)))
      have hfn_eq : (fun z : ℂ => Real.exp (2 * (Complex.measurableEquivRealProd z).1)) =
          fun z : ℂ => Real.exp (2 * z.re) := funext fun z => rfl
      rw [hfn_eq] at hchg; rw [hchg]
      have hprod : ∫ p : ℝ × ℝ in Ioo x_lo x_hi ×ˢ Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ)), Real.exp (2 * p.1) =
          (∫ x in Ioo x_lo x_hi, Real.exp (2 * x)) * (∫ _y in Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ)), (1 : ℝ)) := by
        rw [Measure.volume_eq_prod]
        simpa only [mul_one] using
          MeasureTheory.setIntegral_prod_mul (f := fun x : ℝ => Real.exp (2 * x)) (g := fun _ : ℝ => (1 : ℝ))
            (Ioo x_lo x_hi) (Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ)))
      rw [hprod]
      have hIy : ∫ _y in Ioo (0 : ℝ) (2 * Real.pi * (K_t : ℝ)), (1 : ℝ) = 2 * Real.pi * (K_t : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real_def, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Nat.cast_nonneg K_t))]
      have hIx : ∫ x in Ioo x_lo x_hi, Real.exp (2 * x) = (Real.exp (2 * x_hi) - Real.exp (2 * x_lo)) / 2 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxlo_lt_xhi.le]
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Real.exp (2 * x) / 2)
          (f' := fun x : ℝ => Real.exp (2 * x)) (a := x_lo) (b := x_hi)
          (fun x _ => by
            have h1 : HasDerivAt (fun y : ℝ => Real.exp (2 * y) / 2) (Real.exp (2 * x) * (2 * 1) / 2) x :=
              ((Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).div_const 2
            exact h1.congr_deriv (by ring))
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        rw [hFTC]; ring
      rw [hIy, hIx]; ring
    refine le_trans ?_ (hcomp_int ▸ hmono)
    have he_hi : Real.exp (2 * x_hi) = (t / 12) ^ 2 := by
      rw [show (2 : ℝ) * x_hi = x_hi + x_hi by ring, Real.exp_add, hxhi_eq, Real.exp_log (by positivity), sq]
    have he_lo : Real.exp (2 * x_lo) = (t / (12 * c)) ^ 2 := by
      rw [show (2 : ℝ) * x_lo = x_lo + x_lo by ring, Real.exp_add, hxlo_eq, Real.exp_log (by positivity), sq]
    rw [he_hi, he_lo]
    have hdiff_t : (35 / 36 : ℝ) * (t ^ 2 / 144) ≤ (t / 12) ^ 2 - (t / (12 * c)) ^ 2 := by
      have hc2 : (1 : ℝ) / c ^ 2 ≤ 1 / 36 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hc_ge6])
      have heq : (t / 12) ^ 2 - (t / (12 * c)) ^ 2 = (1 - 1 / c ^ 2) * (t ^ 2 / 144) := by
        field_simp [hc_pos.ne']; ring
      rw [heq]; nlinarith only [hc2, sq_nonneg t]
    have hlog_pos : 0 < Real.log (t / s) := Real.log_pos ((one_lt_div hs).mpr (by linarith only [h100s_lt_t4, hs]))
    have h1 : (35 / 36 : ℝ) * (t ^ 2 / 144) * Real.pi * (K_t : ℝ) ≤
        2 * Real.pi * (K_t : ℝ) * (((t / 12) ^ 2 - (t / (12 * c)) ^ 2) / 2) := by
      have : 0 ≤ Real.pi * (K_t : ℝ) := mul_nonneg hpi.le (Nat.cast_nonneg K_t)
      nlinarith only [hdiff_t, this]
    have h2 : (35 / 36 : ℝ) * (t ^ 2 / 144) * 3 * ((1 / 2 : ℝ) * M_sh * Real.log (t / s)) ≤
        (35 / 36 : ℝ) * (t ^ 2 / 144) * Real.pi * (K_t : ℝ) := by
      have ha : 0 ≤ (35 / 36 : ℝ) * (t ^ 2 / 144) := by positivity
      have hb : 3 * ((1 / 2 : ℝ) * M_sh * Real.log (t / s)) ≤ Real.pi * (K_t : ℝ) :=
        mul_le_mul hpi3.le hKt_ge (by positivity) hpi.le
      nlinarith only [ha, hb]
    have h3 : (M_sh / 100) * t ^ 2 * Real.log (t / s) ≤
        (35 / 36 : ℝ) * (t ^ 2 / 144) * 3 * ((1 / 2 : ℝ) * M_sh * Real.log (t / s)) := by
      have hfac : (1 / 100 : ℝ) ≤ (35 / 36 : ℝ) * (1 / 144) * 3 * (1 / 2) := by norm_num
      have hpos : 0 ≤ M_sh * t ^ 2 * Real.log (t / s) := by positivity
      nlinarith only [hfac, hpos]
    linarith only [h1, h2, h3]
  refine ⟨G_SC, hRAL_ne.image Φ_K,
    hRAL_conv.isPreconnected.image Φ_K (fun w hw => (Φ_d.contMDiffOn_toFun w (by
      rw [hΦd_src]; exact ⟨by linarith only [hw.1, hδ_pos], by linarith only [hw.2.1, hδ_pos],
        by linarith only [hw.2.2.1, hδ_pos], by linarith only [hw.2.2.2, hδ_pos]⟩)).continuousWithinAt.congr
      (fun z hz => by rw [← hΦd_coe]) (by rw [← hΦd_coe]) |>.mono fun z hz => by
        rw [hΦd_src]; exact ⟨by linarith only [hz.1, hδ_pos], by linarith only [hz.2.1, hδ_pos],
         by linarith only [hz.2.2.1, hδ_pos], by linarith only [hz.2.2.2, hδ_pos]⟩),
    ?_, ?_⟩
  · rintro q ⟨w, hw, rfl⟩
    have hw_UK : w ∈ U_K := by
      simp only [U_K, pstarSCU, mem_iUnion, exists_prop]
      exact ⟨w, hRAL_cl_T w hw.1.le hw.2.1.le hw.2.2.1.le hw.2.2.2.le, mem_ball_self hδ_pos⟩
    obtain ⟨hS, hnE⟩ := hpos_K w hw_UK hw.2.2.1.le
    obtain ⟨hd1, hd2⟩ := hRAL_dist w hw
    exact ⟨hS, hnE, hd1, hd2⟩
  · rw [← ENNReal.ofReal_toReal hG_fin]
    exact ENNReal.ofReal_le_ofReal harea_ge


end PStarSurfaceSCRect
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_sc_rect_dist_bounds
#print axioms TwoAxisHelicoid.pstar_sc_rect_area_bound
