import TwoAxisHelicoid.CM1SpacerCorII31LogLift
import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.CM1FermiOutwardCrosscut

/-!
# Node H5 Band Wall Builder (`CM1SpacerCorII31Band`)

Builds a horizontal 2-chart barrier wall `(Ψ_h, u_h, α₁)` covering the wide annulus
`(R₂ / 4, 2 * w_ext * R₂)` with slope `≤ spacerDeltaW` and sharpened curvature
`√2 * κ * r ≤ ε / 20000`, matching a sheet of an ambient horizontal `AlmostFlatMultigraph`
`(Ψ_g, u_g)` strictly inside a chosen sub-band `[k_band, k_band + B_w)` across the entire
overlap `(R₂ / 4, R₂)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology Riemannian
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Regraphing & sheet matching from a common point -/

/-- Factored Step 5–6 of `cm1_spacer_horizontal_wall_from_band`: given a common point
`Ψ_g w_g = Ψ_w w_w` with `20 π` band margin on both sides and Euclidean norm `< (3 / 5) * R₂`,
bounds the tilt and anchor height, regraphs `Ψ_w` into two overlapping horizontal charts on
`(R₂ / 4, 2 * w_ext * R₂)`, proves the sharpened curvature bound `≤ ε / 20000`, and matches
`Ψ_h` to a fixed `2π k_match`-shifted sheet of `Ψ_g` strictly inside `[k_band, k_band + B_w)`. -/
private theorem cm1_wall_regraph_and_match_sheet
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_w : ℂ → barrierRegularLocus ctx.Q} {u_w : ℂ → ℝ}
    {r₂ R₂ w_ext ε α α_w τ₁ : ℝ} {m₀ k_band B_w : ℕ}
    (hw : 8 < w_ext) (hε : 0 < ε) (hε_le : ε ≤ 1 / 10 ^ 6)
    (hr₂ : 0 < r₂) (hR₂_pos : 0 < R₂) (hr₂_small : 48 * r₂ < R₂)
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6) (hk_top : k_band + B_w ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hheight : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re)
    (mg_w_raw : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q)) T Ψ_w u_w
      (R₂ / 8) (4 * w_ext * R₂) α_w 2 (ε / 40000))
    {w_g w_w : ℂ} (hwg_in : w_g ∈ almostFlatLogRegion r₂ R₂ α m₀)
    (hw_w_raw : w_w ∈ almostFlatLogRegion (R₂ / 8) (4 * w_ext * R₂) α_w 2)
    (hcommon : Ψ_g w_g = Ψ_w w_w)
    (hF_ww_norm : ‖coordinateToEuclidean (regularLocusCartesian ctx.Q (Ψ_w w_w))‖ < (3 / 5 : ℝ) * R₂)
    (hwg_im_lo : α + 2 * Real.pi * (k_band : ℝ) + 20 * Real.pi < w_g.im)
    (hwg_im_hi : w_g.im < α + 2 * Real.pi * ((k_band + B_w : ℕ) : ℝ) - 20 * Real.pi) :
    ∃ (Ψ_h : ℂ → barrierRegularLocus ctx.Q) (u_h : ℂ → ℝ) (α₁ : ℝ) (k_match : ℤ),
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h (R₂ / 4) (2 * w_ext * R₂) α₁ 1 spacerDeltaW ∧
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1 spacerDeltaW ∧
      (∀ ξ ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α₁ 1 ∪
          almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1,
        Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_h ξ) *
          Real.exp ξ.re ≤ ε / 20000) ∧
      (∀ θ : ℝ, ∃ k : ℤ,
        (α₁ + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
          θ + 2 * Real.pi * (k : ℝ) < α₁ + 2 * Real.pi - Real.pi / 3) ∨
        (α₁ + Real.pi + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
          θ + 2 * Real.pi * (k : ℝ) < α₁ + 3 * Real.pi - Real.pi / 3)) ∧
      (∀ ξ ∈ almostFlatLogRegion (R₂ / 4) R₂ α₁ 1 ∪
          almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1,
        ξ + (k_match : ℂ) * (2 * Real.pi * I) ∈
          almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_band : ℝ)) B_w ∧
        Ψ_h ξ = Ψ_g (ξ + (k_match : ℂ) * (2 * Real.pi * I)) ∧
        u_h ξ = u_g (ξ + (k_match : ℂ) * (2 * Real.pi * I))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ τ₁ + ε / 40000 :=
    cm1_wall_tilt_from_common_point ctx.hQ mg_g mg_w_raw hτ0 (by positivity) (by linarith)
      hwg_in hw_w_raw hcommon
  have hexp_ww_le : Real.exp w_w.re ≤ 8 * (R₂ / 8) := by
    have hnorm_T : ‖coordinateToEuclidean (T (regularLocusCartesian ctx.Q (Ψ_w w_w)))‖ =
        ‖coordinateToEuclidean (regularLocusCartesian ctx.Q (Ψ_w w_w))‖ :=
      orthogonal_coord_norm_eq mg_w_raw.orthogonal _
    have hgr_w := mg_w_raw.graph w_w hw_w_raw
    have hre_le_norm : Real.exp w_w.re ≤ ‖coordinateToEuclidean (logarithmicGraph u_w w_w)‖ := by
      have h1 : ‖spatialGraphProjection 0 1 (logarithmicGraph u_w w_w)‖ = Real.exp w_w.re := by
        rw [show spatialGraphProjection 0 1 (logarithmicGraph u_w w_w) = Complex.exp w_w by
          apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph], Complex.norm_exp]
      rw [← h1]; exact horizontal_complex_projection_norm_le _
    rw [← hgr_w, hnorm_T] at hre_le_norm
    linarith
  have hrc_lt : Real.exp w_g.re < R₂ := by
    have := Real.exp_lt_exp.mpr hwg_in.2.1; rwa [Real.exp_log hR₂_pos] at this
  have huw_anchor : |u_w w_w| ≤ R₂ / 8 := by
    have hgr_w := mg_w_raw.graph w_w hw_w_raw
    have hu_eq : u_w w_w = T (regularLocusCartesian ctx.Q (Ψ_g w_g)) 2 := by
      rw [hcommon, hgr_w]; simp [logarithmicGraph]
    have hdot_eq : T (regularLocusCartesian ctx.Q (Ψ_g w_g)) 2 =
        dotProduct (regularLocusCartesian ctx.Q (Ψ_g w_g)) (T.symm ![0, 0, 1]) := by
      have h := mg_w_raw.orthogonal (regularLocusCartesian ctx.Q (Ψ_g w_g)) (T.symm ![0, 0, 1])
      rw [T.apply_symm_apply] at h
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
      linarith only [h]
    let v_g := regularLocusCartesian ctx.Q (Ψ_g w_g)
    let e3 := T.symm ![0, 0, 1]
    have h33 : e3 0 ^ 2 + e3 1 ^ 2 + e3 2 ^ 2 = 1 := by
      have h := orthogonal_symm mg_w_raw.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      change e3 0 * e3 0 + e3 1 * e3 1 + e3 2 * e3 2 = 0 * 0 + 0 * 0 + 1 * 1 at h
      nlinarith only [h]
    have he3_2 : e3 2 = T ![0, 0, 1] 2 := by
      have h := mg_w_raw.orthogonal (T.symm ![0, 0, 1]) ![0, 0, 1]
      rw [T.apply_symm_apply] at h
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      dsimp only [e3]; linarith only [h]
    have hTe3_unit : T ![0, 0, 1] 0 ^ 2 + T ![0, 0, 1] 1 ^ 2 + T ![0, 0, 1] 2 ^ 2 = 1 := by
      have h := mg_w_raw.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      nlinarith only [h]
    have hη_sq : e3 0 ^ 2 + e3 1 ^ 2 ≤ (τ₁ + ε / 40000) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
      rw [Real.sq_sqrt (by positivity)] at h
      rw [he3_2] at h33; nlinarith only [h33, hTe3_unit, h]
    have he3_0 : |e3 0| ≤ τ₁ + ε / 40000 :=
      abs_le_of_sq_le_sq (by nlinarith only [hη_sq, sq_nonneg (e3 1)]) (by positivity)
    have he3_1 : |e3 1| ≤ τ₁ + ε / 40000 :=
      abs_le_of_sq_le_sq (by nlinarith only [hη_sq, sq_nonneg (e3 0)]) (by positivity)
    have he3_2_le : |e3 2| ≤ 1 :=
      abs_le_of_sq_le_sq (by nlinarith only [h33, sq_nonneg (e3 0), sq_nonneg (e3 1)]) zero_le_one
    have hvg_eq : v_g = logarithmicGraph u_g w_g := by simpa [v_g] using mg_g.graph w_g hwg_in
    have hv0 : |v_g 0| ≤ R₂ := by
      rw [hvg_eq]; simp only [logarithmicGraph, Matrix.cons_val_zero]
      calc |(Complex.exp w_g).re| ≤ ‖Complex.exp w_g‖ := Complex.abs_re_le_norm _
        _ = Real.exp w_g.re := Complex.norm_exp _
        _ ≤ R₂ := hrc_lt.le
    have hv1 : |v_g 1| ≤ R₂ := by
      rw [hvg_eq]; simp only [logarithmicGraph, Matrix.cons_val_one]
      calc |(Complex.exp w_g).im| ≤ ‖Complex.exp w_g‖ := Complex.abs_im_le_norm _
        _ = Real.exp w_g.re := Complex.norm_exp _
        _ ≤ R₂ := hrc_lt.le
    have hv2 : |v_g 2| ≤ r₂ / 2 + τ₁ * R₂ := by
      rw [hvg_eq]; simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hh := hheight w_g hwg_in
      nlinarith only [hh, hrc_lt, hτ0]
    rw [hu_eq, hdot_eq]
    simp only [dotProduct, Fin.sum_univ_three]
    have htri1 := abs_add_le (v_g 0 * e3 0 + v_g 1 * e3 1) (v_g 2 * e3 2)
    have htri2 := abs_add_le (v_g 0 * e3 0) (v_g 1 * e3 1)
    rw [abs_mul] at htri1
    rw [abs_mul, abs_mul] at htri2
    have hm0 : |v_g 0| * |e3 0| ≤ R₂ * (τ₁ + ε / 40000) :=
      mul_le_mul hv0 he3_0 (abs_nonneg _) hR₂_pos.le
    have hm1 : |v_g 1| * |e3 1| ≤ R₂ * (τ₁ + ε / 40000) :=
      mul_le_mul hv1 he3_1 (abs_nonneg _) hR₂_pos.le
    have hm2 : |v_g 2| * |e3 2| ≤ r₂ / 2 + τ₁ * R₂ := by
      calc |v_g 2| * |e3 2| ≤ (r₂ / 2 + τ₁ * R₂) * 1 :=
            mul_le_mul hv2 he3_2_le (abs_nonneg _) (by positivity)
        _ = r₂ / 2 + τ₁ * R₂ := mul_one _
    nlinarith only [htri1, htri2, hm0, hm1, hm2, hr₂, hr₂_small, hτ0, hτ1, hε, hε_le, hR₂_pos]
  have hw_height : ∀ w ∈ almostFlatLogRegion (R₂ / 8) (4 * w_ext * R₂) α_w 2,
      |u_w w| ≤ 4 * Real.exp w.re :=
    cm1_wall_height_bound_from_anchor mg_w_raw (by positivity) (by positivity) (by linarith)
      hw_w_raw huw_anchor hexp_ww_le
  obtain ⟨w_map, u_h, α₁, mg_h1, mg_h2, hmaps1, hmaps2, hcover⟩ :=
    cm1_regraph_2valued_wall_wide ctx.hQ mg_w_raw (by positivity) (by linarith) (by positivity)
      (by linarith) htilt (by positivity) (by nlinarith) hw_height
  have h2ρ₁ : 2 * (R₂ / 8) = R₂ / 4 := by ring
  have hρ₂_half : 4 * w_ext * R₂ / 2 = 2 * w_ext * R₂ := by ring
  rw [h2ρ₁, hρ₂_half] at mg_h1 mg_h2 hmaps1 hmaps2
  have hstart_L : Complex.exp w_g = spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_w w_w)) := by
    rw [← hcommon]
    have hgr : regularLocusCartesian ctx.Q (Ψ_g w_g) = logarithmicGraph u_g w_g := by
      simpa using mg_g.graph w_g hwg_in
    rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  obtain ⟨L, hL_cont, hL_w0, hL_exp, hL_norm, hL_im⟩ :=
    cm1_tilted_wall_global_log_lift mg_w_raw (by positivity) (by linarith) htilt hw_height hw_w_raw hstart_L
  have hcurv_h : ∀ ξ ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α₁ 1 ∪
      almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) ((Ψ_w ∘ w_map) ξ) *
        Real.exp ξ.re ≤ ε / 20000 := by
    intro ξ hξ
    have hw_m : w_map ξ ∈ almostFlatLogRegion (R₂ / 8) (4 * w_ext * R₂) α_w 2 :=
      hξ.elim (fun h => hmaps1 h) (fun h => hmaps2 h)
    have hcurv_w := mg_w_raw.curvature (w_map ξ) hw_m
    have hexp_ξ : Real.exp ξ.re = Real.exp (L (w_map ξ)).re := by
      have hproj_h : spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q ((Ψ_w ∘ w_map) ξ)) =
          Complex.exp ξ := by
        have hgr : regularLocusCartesian ctx.Q ((Ψ_w ∘ w_map) ξ) = logarithmicGraph u_h ξ := by
          rcases hξ with h1 | h2
          · simpa using mg_h1.graph ξ h1
          · simpa using mg_h2.graph ξ h2
        rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [← Complex.norm_exp, ← hproj_h]
      dsimp only [Function.comp_apply]
      rw [← hL_exp (w_map ξ) hw_m, Complex.norm_exp]
    have hre_le : Real.exp ξ.re ≤ (11 / 10 : ℝ) * Real.exp (w_map ξ).re := by
      rw [hexp_ξ]; exact (hL_norm (w_map ξ) hw_m).2
    have hκ_nn : 0 ≤ Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_w (w_map ξ)) :=
      mul_nonneg (Real.sqrt_nonneg 2) (surfaceCurvatureScale_nonnegative _ _)
    calc Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) ((Ψ_w ∘ w_map) ξ) * Real.exp ξ.re
        ≤ Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_w (w_map ξ)) *
            ((11 / 10 : ℝ) * Real.exp (w_map ξ).re) := mul_le_mul_of_nonneg_left hre_le hκ_nn
      _ = (11 / 10 : ℝ) * (Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_w (w_map ξ)) *
            Real.exp (w_map ξ).re) := by ring
      _ ≤ (11 / 10 : ℝ) * (ε / 40000) := mul_le_mul_of_nonneg_left hcurv_w (by norm_num)
      _ ≤ ε / 20000 := by linarith
  set ξ₁ : ℂ := (Real.log (R₂ / 2) : ℂ) + ((α₁ + 3 * Real.pi / 2 : ℝ) : ℂ) * I
  have hξ₁_1 : ξ₁ ∈ almostFlatLogRegion (R₂ / 4) R₂ α₁ 1 :=
    ⟨by simpa [ξ₁] using Real.log_lt_log (by positivity) (by linarith),
     by simpa [ξ₁] using Real.log_lt_log (by positivity) (by linarith),
     by simp [ξ₁]; linarith, by simp [ξ₁]; linarith⟩
  have hξ₁_2 : ξ₁ ∈ almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1 :=
    ⟨by simpa [ξ₁] using Real.log_lt_log (by positivity) (by linarith),
     by simpa [ξ₁] using Real.log_lt_log (by positivity) (by linarith),
     by simp [ξ₁]; linarith, by simp [ξ₁]; linarith⟩
  have hsub_R₂ : almostFlatLogRegion (R₂ / 4) R₂ α₁ 1 ⊆
      almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α₁ 1 := fun w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log hR₂_pos (by nlinarith)), hw.2.2.1, hw.2.2.2⟩
  have hsub_R₂2 : almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1 ⊆
      almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1 := fun w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log hR₂_pos (by nlinarith)), hw.2.2.1, hw.2.2.2⟩
  set w₁ : ℂ := w_map ξ₁
  have hw₁_in : w₁ ∈ almostFlatLogRegion (R₂ / 8) (4 * w_ext * R₂) α_w 2 := hmaps1 (hsub_R₂ hξ₁_1)
  have hww_re_lt : w_w.re < Real.log ((3 / 4 : ℝ) * R₂) := by
    have h1 : Real.exp (L w_w).re = Real.exp w_g.re := by rw [hL_w0]
    have h2 : (9 / 10 : ℝ) * Real.exp w_w.re ≤ Real.exp w_g.re := h1 ▸ (hL_norm w_w hw_w_raw).1
    have h3 : Real.exp w_g.re < (3 / 5 : ℝ) * R₂ := by
      have hpr := horizontal_complex_projection_norm_le (regularLocusCartesian ctx.Q (Ψ_w w_w))
      have hp_eq : ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_w w_w))‖ = Real.exp w_g.re := by
        rw [← hstart_L, Complex.norm_exp]
      rw [hp_eq] at hpr; exact hpr.trans_lt hF_ww_norm
    have hlt : Real.exp w_w.re < (3 / 4 : ℝ) * R₂ := by linarith
    have := Real.log_lt_log (Real.exp_pos _) hlt; rwa [Real.log_exp] at this
  have hw₁_re_lt : w₁.re < Real.log ((3 / 4 : ℝ) * R₂) := by
    have h1 : Real.exp (L w₁).re = R₂ / 2 := by
      have hpr : spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_w w₁)) = Complex.exp ξ₁ := by
        have hgr : regularLocusCartesian ctx.Q (Ψ_w w₁) = logarithmicGraph u_h ξ₁ := by
          simpa [w₁] using mg_h1.graph ξ₁ (hsub_R₂ hξ₁_1)
        rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [← Complex.norm_exp, hL_exp w₁ hw₁_in, hpr, Complex.norm_exp]
      simp [ξ₁, Real.exp_log (half_pos hR₂_pos)]
    have h2 : (9 / 10 : ℝ) * Real.exp w₁.re ≤ R₂ / 2 := h1 ▸ (hL_norm w₁ hw₁_in).1
    have hlt : Real.exp w₁.re < (3 / 4 : ℝ) * R₂ := by linarith
    have := Real.log_lt_log (Real.exp_pos _) hlt; rwa [Real.log_exp] at this
  let S_seg : Set ℂ := segment ℝ w_w w₁
  have hS_sub_sub : S_seg ⊆ almostFlatLogRegion (R₂ / 8) ((3 / 4 : ℝ) * R₂) α_w 2 :=
    (cm1_almostFlatLogRegion_convex _ _ _ _).segment_subset
      ⟨hw_w_raw.1, hww_re_lt, hw_w_raw.2.2.1, hw_w_raw.2.2.2⟩
      ⟨hw₁_in.1, hw₁_re_lt, hw₁_in.2.2.1, hw₁_in.2.2.2⟩
  have hS_sub_w : S_seg ⊆ almostFlatLogRegion (R₂ / 8) (4 * w_ext * R₂) α_w 2 := fun w hw =>
    let h := hS_sub_sub hw
    ⟨h.1, h.2.1.trans (Real.log_lt_log (by positivity) (by nlinarith)), h.2.2.1, h.2.2.2⟩
  have hL_maps_seg : MapsTo L S_seg (almostFlatLogRegion r₂ R₂ α m₀) := by
    intro w hw
    have hw_sub := hS_sub_sub hw
    have hw_big := hS_sub_w hw
    have hr1 : R₂ / 8 < Real.exp w.re := by
      have := Real.exp_lt_exp.mpr hw_sub.1; rwa [Real.exp_log (by positivity)] at this
    have hr2 : Real.exp w.re < (3 / 4 : ℝ) * R₂ := by
      have := Real.exp_lt_exp.mpr hw_sub.2.1; rwa [Real.exp_log (by positivity)] at this
    have hLre1 : r₂ < Real.exp (L w).re := by
      have := (hL_norm w hw_big).1; nlinarith only [this, hr1, hr₂, hr₂_small]
    have hLre2 : Real.exp (L w).re < R₂ := by
      have := (hL_norm w hw_big).2; linarith
    have him_diff := abs_le.mp (hL_im w hw_big)
    have hkb0 : (0 : ℝ) ≤ (k_band : ℝ) := Nat.cast_nonneg k_band
    have hle_m0 : ((k_band + B_w : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hk_top
    refine ⟨by have := Real.log_lt_log hr₂ hLre1; rwa [Real.log_exp] at this,
      by have := Real.log_lt_log (Real.exp_pos _) hLre2; rwa [Real.log_exp] at this,
      by nlinarith only [him_diff.1, hwg_im_lo, hkb0, hpi],
      by nlinarith only [him_diff.2, hwg_im_hi, hle_m0, hpi]⟩
  have hseg_eq := cm1_lift_eqOn_of_preconnected_log ctx.hQ mg_g (convex_segment w_w w₁).isPreconnected
    (left_mem_segment ℝ w_w w₁) (mg_w_raw.continuous.mono hS_sub_w) (hL_cont.mono hS_sub_w)
    hL_maps_seg (fun w hw => (hL_exp w (hS_sub_w hw)).symm) (by rw [hL_w0]; exact hcommon.symm)
  have hmatch_ξ₁ : (Ψ_w ∘ w_map) ξ₁ = Ψ_g (L w₁) := hseg_eq (right_mem_segment ℝ w_w w₁)
  have hexp_ξ₁_eq : Complex.exp (L w₁) = Complex.exp ξ₁ := by
    rw [hL_exp w₁ hw₁_in]
    have hgr : regularLocusCartesian ctx.Q (Ψ_w w₁) = logarithmicGraph u_h ξ₁ := by
      simpa [w₁] using mg_h1.graph ξ₁ (hsub_R₂ hξ₁_1)
    rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  obtain ⟨k_match, hk_match⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_ξ₁_eq
  let D_match : Set ℂ := almostFlatLogRegion (R₂ / 4) R₂ α₁ 1 ∪
      almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1
  have hD_conn : IsPreconnected D_match :=
    (cm1_almostFlatLogRegion_convex _ _ _ _).isPreconnected.union' ⟨ξ₁, hξ₁_1, hξ₁_2⟩
      (cm1_almostFlatLogRegion_convex _ _ _ _).isPreconnected
  have hD_cont : ContinuousOn (Ψ_w ∘ w_map) D_match := by
    intro ξ hξ
    rcases hξ with h1 | h2
    · exact ((mg_h1.continuous.mono hsub_R₂).continuousAt
        ((isOpen_almostFlatLogRegion (R₂ / 4) R₂ α₁ 1).mem_nhds h1)).continuousWithinAt
    · exact ((mg_h2.continuous.mono hsub_R₂2).continuousAt
        ((isOpen_almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1).mem_nhds h2)).continuousWithinAt
  have hshift_band : ∀ ξ ∈ D_match,
      ξ + (k_match : ℂ) * (2 * Real.pi * I) ∈
        almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_band : ℝ)) B_w := by
    intro ξ hξ
    have hre1 : Real.log r₂ < (ξ + (k_match : ℂ) * (2 * Real.pi * I)).re := by
      have h1 : Real.log (R₂ / 4) < ξ.re := hξ.elim (fun h => h.1) (fun h => h.1)
      have h2 : r₂ < R₂ / 4 := by linarith
      simpa using (Real.log_lt_log hr₂ h2).trans h1
    have hre2 : (ξ + (k_match : ℂ) * (2 * Real.pi * I)).re < Real.log R₂ := by
      have h1 : ξ.re < Real.log R₂ := hξ.elim (fun h => h.2.1) (fun h => h.2.1)
      simpa using h1
    have hξ_im_diff : |ξ.im - ξ₁.im| ≤ 3 * Real.pi := by
      have hξ1_im : ξ₁.im = α₁ + 3 * Real.pi / 2 := by simp [ξ₁]
      rcases hξ with h1 | h2
      · have a1 := h1.2.2.1; have a2 := h1.2.2.2; norm_num at a2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have a1 := h2.2.2.1; have a2 := h2.2.2.2; norm_num at a2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hLw1_im_diff := abs_le.mp (hL_im w₁ hw₁_in)
    have him_eq : (ξ + (k_match : ℂ) * (2 * Real.pi * I)).im = (L w₁).im + (ξ.im - ξ₁.im) := by
      have h1 := congrArg Complex.im hk_match
      simp only [add_im, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_one, mul_zero, add_zero, zero_add] at h1 ⊢
      linarith
    have hdiff_bounds := abs_le.mp hξ_im_diff
    have hcast_sum : ((k_band + B_w : ℕ) : ℝ) = (k_band : ℝ) + (B_w : ℝ) := by push_cast; ring
    rw [hcast_sum] at hwg_im_hi
    refine ⟨hre1, hre2, by nlinarith only [him_eq, hdiff_bounds.1, hLw1_im_diff.1, hwg_im_lo, hpi],
      by nlinarith only [him_eq, hdiff_bounds.2, hLw1_im_diff.2, hwg_im_hi, hpi]⟩
  have hshift_full : MapsTo (fun ξ => ξ + (k_match : ℂ) * (2 * Real.pi * I)) D_match
      (almostFlatLogRegion r₂ R₂ α m₀) := fun ξ hξ => by
    have h := hshift_band ξ hξ
    have hkb0 : (0 : ℝ) ≤ (k_band : ℝ) := Nat.cast_nonneg k_band
    have hle : (k_band : ℝ) + (B_w : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hk_top
    exact ⟨h.1, h.2.1, by nlinarith only [h.2.2.1, hkb0, hpi], by nlinarith only [h.2.2.2, hle, hpi]⟩
  have hD_proj : ∀ ξ ∈ D_match,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q ((Ψ_w ∘ w_map) ξ)) =
        Complex.exp (ξ + (k_match : ℂ) * (2 * Real.pi * I)) := by
    intro ξ hξ
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hgr : regularLocusCartesian ctx.Q ((Ψ_w ∘ w_map) ξ) = logarithmicGraph u_h ξ := by
      rcases hξ with h1 | h2
      · simpa using mg_h1.graph ξ (hsub_R₂ h1)
      · simpa using mg_h2.graph ξ (hsub_R₂2 h2)
    rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hD_eq := cm1_lift_eqOn_of_preconnected_log ctx.hQ mg_g hD_conn (Or.inl hξ₁_1)
    hD_cont (continuous_id.add continuous_const).continuousOn hshift_full hD_proj
    (by change (Ψ_w ∘ w_map) ξ₁ = Ψ_g (ξ₁ + (k_match : ℂ) * (2 * Real.pi * I))
        rw [← hk_match]; exact hmatch_ξ₁)
  refine ⟨Ψ_w ∘ w_map, u_h, α₁, k_match, mg_h1, mg_h2, hcurv_h, hcover, fun ξ hξ => ?_⟩
  have hΨ_eq : (Ψ_w ∘ w_map) ξ = Ψ_g (ξ + (k_match : ℂ) * (2 * Real.pi * I)) := hD_eq hξ
  have hu_eq : u_h ξ = u_g (ξ + (k_match : ℂ) * (2 * Real.pi * I)) := by
    have hg1 : regularLocusCartesian ctx.Q ((Ψ_w ∘ w_map) ξ) = logarithmicGraph u_h ξ := by
      rcases hξ with h1 | h2
      · simpa using mg_h1.graph ξ (hsub_R₂ h1)
      · simpa using mg_h2.graph ξ (hsub_R₂2 h2)
    have hg2 : regularLocusCartesian ctx.Q (Ψ_g (ξ + (k_match : ℂ) * (2 * Real.pi * I))) =
        logarithmicGraph u_g (ξ + (k_match : ℂ) * (2 * Real.pi * I)) := by
      simpa using mg_g.graph _ (hshift_full hξ)
    rw [hΨ_eq] at hg1
    have h2 := congrFun (hg1.symm.trans hg2) 2
    simpa [logarithmicGraph] using h2
  exact ⟨hshift_band ξ hξ, hΨ_eq, hu_eq⟩

/-- Builds a horizontal 2-chart barrier wall `(Ψ_h, u_h, α₁)` covering `(R₂ / 4, 2 * w_ext * R₂)`
with slope `≤ spacerDeltaW` and curvature `√2 κ r ≤ ε / 20000`, agreeing with a sheet of `Ψ_g`
strictly inside the chosen band `[k_band, k_band + B_w)` over the entire overlap `(R₂ / 4, R₂)`. -/
theorem cm1_spacer_horizontal_wall_from_band
    {w_ext ε : ℝ} (hw : 8 < w_ext) (hε : 0 < ε) (hε_le : ε ≤ 1 / 10 ^ 6) :
    ∃ (m₁ B_w : ℕ) (Ω₁_cor : ℝ),
      0 < m₁ ∧ 20 ≤ B_w ∧ 12 < Ω₁_cor ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
        {r₂ r_E R₂ α τ₁ : ℝ} {m₀ k_band : ℕ},
        0 < r₂ → 2 * r₂ ≤ r_E → r_E ≤ R₂ →
        4 * (4 * Ω₁_cor) * r_E < R₂ →
        4 * (4 * Ω₁_cor) * w_ext * R₂ < ctx.Rf →
        ctx.a_slab < r_E / 2 →
        0 ≤ τ₁ → τ₁ ≤ 1 / 10 ^ 6 →
        1 ≤ k_band → k_band + B_w + 1 ≤ m₀ →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁ →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
          u_g w < u_g (w + logarithmicGraphStep)) →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re) →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α m₀,
          CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ)) →
        ∃ (Ψ_h : ℂ → barrierRegularLocus ctx.Q) (u_h : ℂ → ℝ) (α₁ : ℝ) (k_match : ℤ),
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h (R₂ / 4) (2 * w_ext * R₂) α₁ 1 spacerDeltaW ∧
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1 spacerDeltaW ∧
          (∀ ξ ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α₁ 1 ∪
              almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α₁ + Real.pi) 1,
            Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_h ξ) *
              Real.exp ξ.re ≤ ε / 20000) ∧
          (∀ θ : ℝ, ∃ k : ℤ,
            (α₁ + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
              θ + 2 * Real.pi * (k : ℝ) < α₁ + 2 * Real.pi - Real.pi / 3) ∨
            (α₁ + Real.pi + Real.pi / 3 < θ + 2 * Real.pi * (k : ℝ) ∧
              θ + 2 * Real.pi * (k : ℝ) < α₁ + 3 * Real.pi - Real.pi / 3)) ∧
          (∀ ξ ∈ almostFlatLogRegion (R₂ / 4) R₂ α₁ 1 ∪
              almostFlatLogRegion (R₂ / 4) R₂ (α₁ + Real.pi) 1,
            ξ + (k_match : ℂ) * (2 * Real.pi * I) ∈
              almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_band : ℝ)) B_w ∧
            Ψ_h ξ = Ψ_g (ξ + (k_match : ℂ) * (2 * Real.pi * I)) ∧
            u_h ξ = u_g (ξ + (k_match : ℂ) * (2 * Real.pi * I))) := by
  have hω₀ : 8 < 8 * w_ext := by linarith
  have hε_cor : 0 < ε / 20000 := by positivity
  obtain ⟨m₁, Ω₁_cor, hm₁, hΩ12, hcor⟩ :=
    cm1_f6_corII123_on_crosscut_region_uniform hω₀ hε_cor
  let M_wall : ℕ := Nat.ceil (Ω₁_cor ^ 2 * (8 * w_ext)) + 6
  let B_w : ℕ := 2 * M_wall + 16 * m₁ + 30
  have hM_ge2 : 2 ≤ M_wall := by dsimp [M_wall]; omega
  have hBw_ge : 20 ≤ B_w := by dsimp [B_w, M_wall]; omega
  refine ⟨m₁, B_w, Ω₁_cor, hm₁, hBw_ge, hΩ12, ?_⟩
  intro M _ _ _ ctx Ψ_g u_g r₂ r_E R₂ α τ₁ m₀ k_band hr₂ hr2E hrER2 h4ΩrE h4ΩRf ha_slab
    hτ0 hτ1 hk_band hk_top mg_g hord hheight ⟨w_η, hw_η, ⟨K, hK_conn, hK_start, ⟨e, he_K, he_S⟩,
      hK_ball, hK_near, hK_proj⟩⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΩ_pos : 0 < Ω₁_cor := by linarith only [hΩ12]
  have hrE_pos : 0 < r_E := by linarith only [hr₂, hr2E]
  have hR₂_pos : 0 < R₂ := by nlinarith only [hΩ12, hrE_pos, h4ΩrE]
  set ρ : ℝ := R₂ / (4 * Ω₁_cor)
  set R₂' : ℝ := (7 / 8 : ℝ) * R₂
  have hρ_pos : 0 < ρ := div_pos hR₂_pos (by positivity)
  have h4rE_lt_ρ : 4 * r_E < ρ := by
    dsimp only [ρ]; rw [lt_div_iff₀ (by positivity)]; linarith only [h4ΩrE]
  have hrE_lt_R₂' : r_E < R₂' := by dsimp only [R₂']; nlinarith only [hΩ12, hrE_pos, h4ΩrE]
  have hR₂'_lt : R₂' < R₂ := by dsimp only [R₂']; linarith only [hR₂_pos]
  have hρ_lo : r₂ < ρ / 3 := by linarith only [hr₂, hr2E, h4rE_lt_ρ]
  have hρ_hi : 3 * ρ < R₂ := by
    dsimp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hΩ12, hR₂_pos]
  have hρ_lt_R₂' : ρ < R₂' := by
    dsimp only [ρ, R₂']; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hΩ12, hR₂_pos]
  have ha_slab_ρ : ctx.a_slab < ρ / 4 := by linarith only [ha_slab, h4rE_lt_ρ, hrE_pos]
  -- Choose `k_start` and `m_sub := B_w - 3` strictly inside `[k_band, k_band + B_w)`.
  let m_sub : ℕ := B_w - 3
  have hm_sub : 1 ≤ m_sub := by dsimp [m_sub]; omega
  let k_start : ℤ := Int.floor (α / (2 * Real.pi)) + 2 + (k_band : ℤ)
  have hfl_le : (Int.floor (α / (2 * Real.pi)) : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
  have hfl_gt : α / (2 * Real.pi) - 1 < (Int.floor (α / (2 * Real.pi)) : ℝ) := by
    have := Int.lt_floor_add_one (α / (2 * Real.pi)); linarith
  have hk_band_lo : α + 2 * Real.pi * (k_band : ℝ) + Real.pi <
      2 * Real.pi * (k_start : ℝ) - Real.pi := by
    have hmul : 2 * Real.pi * (α / (2 * Real.pi)) = α := by field_simp [hpi.ne']
    dsimp only [k_start]; push_cast
    nlinarith only [hfl_gt, hmul, hpi]
  have hk_band_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi <
      α + 2 * Real.pi * ((k_band + B_w : ℕ) : ℝ) - Real.pi := by
    have hmul : 2 * Real.pi * (α / (2 * Real.pi)) = α := by field_simp [hpi.ne']
    have hmsub_cast : (m_sub : ℝ) = (B_w : ℝ) - 3 := by
      dsimp only [m_sub]; rw [Nat.cast_sub (by omega : 3 ≤ B_w)]; norm_num
    dsimp only [k_start]; push_cast; rw [hmsub_cast]
    nlinarith only [hfl_le, hmul, hpi]
  have hk_lo : α < 2 * Real.pi * (k_start : ℝ) - Real.pi := by
    have hkb : (0 : ℝ) ≤ (k_band : ℝ) := Nat.cast_nonneg k_band
    nlinarith only [hk_band_lo, hkb, hpi]
  have hk_hi : 2 * Real.pi * (k_start : ℝ) + (2 * (m_sub : ℝ) - 1) * Real.pi <
      α + 2 * Real.pi * (m₀ : ℝ) := by
    have hle : ((k_band + B_w : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (show k_band + B_w ≤ m₀ by omega)
    nlinarith only [hk_band_hi, hle, hpi]
  -- 1. Build strip + escape continuum and crosscut setting `H`.
  have hinj_g : InjOn Ψ_g (almostFlatLogRegion r₂ R₂ α m₀) :=
    (cm1_multigraph_injOn_of_strict_sheet_order mg_g (Or.inl hord)).2
  let φ_s : ℝ × ℝ → ℂ := fun x =>
    (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
  obtain ⟨hstrip, K_ext, hKext_conn, hKext_start, hKext_e, hKext_sub, hKext_near⟩ :=
    cm1_spacer_strip_and_escape ctx.hQ mg_g hinj_g hr₂ (by linarith) hrE_lt_R₂' hR₂'_lt
      hm_sub hk_lo hk_hi hw_η hK_conn hK_start he_K (fun z hz => ⟨hK_ball hz, hK_proj z hz⟩) hK_near
  have hF_cont : ContinuousOn (fun w => surfaceCartesianEquiv (ctx.Q w : 𝔼)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := ctx.hQ
    exact surfaceCartesianEquiv.continuous.comp_continuousOn
      (((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO)
  have hharm₁ : ∀ z ∈ ball (0 : ℂ) 1,
      HarmonicAt (fun w => surfaceCartesianEquiv (ctx.Q w : 𝔼) 0) z := fun z hz =>
    ((ctx.harmonic z hz).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  have hnear_le : ∀ w ∈ ctx.Near, surfaceCartesianEquiv (ctx.Q w : 𝔼) 0 ≤ ctx.a_slab := fun w hw =>
    (le_abs_self _).trans (ctx.nearSlab w hw)
  have h0_in_θ : (0 : ℝ) ∈ Icc (-Real.pi) ((2 * (m_sub : ℝ) - 1) * Real.pi) := by
    have hmR : (1 : ℝ) ≤ (m_sub : ℝ) := by exact_mod_cast hm_sub
    exact ⟨by linarith, by nlinarith only [hmR, hpi]⟩
  obtain ⟨σ, z_pt, θ', α_arc, H⟩ := param_disk_cross_setting_exists hF_cont hharm₁ hstrip
    ctx.nearSub ctx.connNear hnear_le h0_in_θ hKext_conn hKext_start hKext_e he_S
    hKext_sub hKext_near h4rE_lt_ρ hρ_lt_R₂' (by linarith)
  -- 2. Build circle Fermi normal curve inside `[iL, iR]` with `10`-turn band margins.
  let iL : ℤ := 10
  let kM : ℤ := 10 + (M_wall : ℤ)
  let kP : ℤ := 10 + (M_wall : ℤ) + 16 * (m₁ : ℤ) + 1
  let iR : ℤ := kP + (M_wall : ℤ)
  have hlow : (0 : ℤ) ≤ iL := by dsimp [iL]; omega
  have hgap1 : iL + (M_wall : ℤ) ≤ kM := by dsimp [iL, kM]; omega
  have hMP : kM + 16 * (m₁ : ℤ) + 1 ≤ kP := by dsimp [kM, kP]; omega
  have horder : kM ≤ kP := by omega
  have hgap2 : kP + (M_wall : ℤ) ≤ iR := by dsimp [iR]; omega
  have hhigh : iR ≤ (m_sub : ℤ) - 1 := by dsimp [iR, kP, m_sub, B_w]; omega
  obtain ⟨ν, a, b, hcurve, hab, ha0, hLb, hγ_inj, hγ_img, hγ_sub, hγ_mid, hcurv_pos, hcurv,
      hpos_inW_full, hneg_outside⟩ :=
    cm1_crosscut_circle_normal_curve ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic mg_g hτ0 (by linarith) hr₂ hρ_lo hρ_hi hR₂'_lt hm₁ H hM_ge2 hlow hgap1 hMP
      hgap2 hhigh hk_lo hk_hi
  have hball : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
      ‖coordinateToEuclidean (regularLocusCartesian ctx.Q (ν s).proj)‖ ≤ 2 * ρ := by
    intro s hs
    obtain ⟨θ, hθ, hν_eq⟩ := hγ_mid s hs
    set w_p : ℂ := (Real.log ρ : ℂ) + ((θ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I
    have hw_p_in : w_p ∈ almostFlatLogRegion r₂ R₂ α m₀ := by
      have hiM0 : (0 : ℝ) ≤ (kM : ℝ) := by dsimp [kM]; positivity
      have hiP_le : (kP : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast (show kP ≤ (m_sub : ℤ) - 1 by omega)
      refine ⟨by simpa [w_p] using Real.log_lt_log hr₂ (by linarith),
        by simpa [w_p] using Real.log_lt_log hρ_pos (by linarith),
        by simp [w_p]; nlinarith only [hk_lo, hθ.1, hiM0, hpi],
        by simp [w_p]; nlinarith only [hk_hi, hθ.2, hiP_le, hpi]⟩
    have hgr : regularLocusCartesian ctx.Q (ν s).proj = logarithmicGraph u_g w_p := by
      rw [show (ν s).proj = Ψ_g w_p from Subtype.ext hν_eq]
      simpa using mg_g.graph w_p hw_p_in
    rw [hgr]
    have hnorm_sq : ‖coordinateToEuclidean (logarithmicGraph u_g w_p)‖ ^ 2 = ρ ^ 2 + (u_g w_p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hexp : (Complex.exp w_p).re * (Complex.exp w_p).re +
          (Complex.exp w_p).im * (Complex.exp w_p).im = ρ ^ 2 := by
        have h1 : (Complex.exp w_p).re ^ 2 + (Complex.exp w_p).im ^ 2 = ‖Complex.exp w_p‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [Complex.norm_exp, show w_p.re = Real.log ρ by simp [w_p], Real.exp_log hρ_pos] at h1
        linarith
      linarith
    have hu_le : |u_g w_p| ≤ ρ := by
      have hh := hheight w_p hw_p_in
      rw [show w_p.re = Real.log ρ by simp [w_p], Real.exp_log hρ_pos] at hh
      nlinarith only [hh, hr₂, hr2E, h4rE_lt_ρ, hτ1, hρ_pos]
    have hsq_le : ‖coordinateToEuclidean (logarithmicGraph u_g w_p)‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      rw [hnorm_sq]; nlinarith only [sq_abs (u_g w_p), abs_nonneg (u_g w_p), hu_le, hρ_pos]
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- 3. Call `cm1_f6_corII123_on_crosscut_region_uniform` at `(8 * w_ext, ε / 20000)`.
  have hRM : Ω₁_cor ^ 2 * (8 * w_ext) * ρ + ρ < ((M_wall : ℝ) - 2) * ρ := by
    have hceil : Ω₁_cor ^ 2 * (8 * w_ext) ≤ (Nat.ceil (Ω₁_cor ^ 2 * (8 * w_ext)) : ℝ) := Nat.le_ceil _
    have hMcast : (M_wall : ℝ) = (Nat.ceil (Ω₁_cor ^ 2 * (8 * w_ext)) : ℝ) + 6 := by
      dsimp only [M_wall]; push_cast; ring
    rw [hMcast]; nlinarith only [hceil, hρ_pos]
  have hRRf : 3 * ρ + Ω₁_cor ^ 2 * (8 * w_ext) * ρ < ctx.Rf := by
    have hmul : Ω₁_cor ^ 2 * (8 * w_ext) * ρ = 2 * Ω₁_cor * w_ext * R₂ := by
      dsimp only [ρ]; field_simp [hΩ_pos.ne']; ring
    rw [hmul]
    have h3ρ : 3 * ρ < R₂ := hρ_hi
    have h1 : 1 < Ω₁_cor * w_ext := by nlinarith only [hΩ12, hw]
    have h2 : R₂ < Ω₁_cor * w_ext * R₂ := by nlinarith only [h1, hR₂_pos]
    linarith [h3ρ, h2, h4ΩRf]
  obtain ⟨T, Ψ_w, u_w, α_w, mg_w_raw, -, w_w, hw_w_raw, z₀, hz₀_strip, hΨw_eq, hz₀_re_lt, -, hstay_z0⟩ :=
    hcor ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.hReg ctx.core ctx.harmonic hm_sub H
      ctx.nearSub ctx.connNear ctx.nearSlab ha_slab_ρ ctx.farBig hM_ge2 hlow hgap1 horder hgap2
      hhigh hcurve hab ha0 hLb hγ_inj hγ_img hγ_sub hγ_mid hcurv_pos hcurv hball
      (fun s hs => by obtain ⟨δ₀, hδ₀, h⟩ := hpos_inW_full s hs; exact ⟨δ₀, hδ₀, fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩⟩)
      hneg_outside hRM hRRf
  have hρ₁_eq : Ω₁_cor * ρ / 2 = R₂ / 8 := by dsimp only [ρ]; field_simp [hΩ_pos.ne']; ring
  have hρ₂_eq : 2 * (8 * w_ext) * Ω₁_cor * ρ = 4 * w_ext * R₂ := by dsimp only [ρ]; field_simp [hΩ_pos.ne']; ring
  have hεw_eq : (ε / 20000) / 2 = ε / 40000 := by ring
  rw [hρ₁_eq, hρ₂_eq] at mg_w_raw hw_w_raw
  rw [hεw_eq] at mg_w_raw
  -- 4. Short outward Fermi ray stays in strip ⇒ common point `Ψ_w w_w = Ψ_g w_g` inside `(iL, iR)`.
  have hz₀_pos : 0 < z₀.re := hz₀_strip.1
  have hz₀_s : z₀.im ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ) := ⟨hz₀_strip.2.2.1.le, hz₀_strip.2.2.2.le⟩
  obtain ⟨θ₀, hθ₀_mid, hνz0_eq⟩ := hγ_mid z₀.im hz₀_s
  let γ_ray : ℝ → ℂ := fun t =>
    (Exponential.expMap (barrierRegularMetric ctx.hQ) (ν z₀.im).proj (t • (ν z₀.im).snd)).1
  have hγ_eq_fermi : γ_ray = fun t =>
      (almostFlatFermiMap (barrierRegularMetric ctx.hQ) ν (polarParameterCLM (t, z₀.im))).1 := by
    funext t
    exact (congrArg Subtype.val
      (almost_flat_fermi_chart_map_apply (barrierRegularMetric ctx.hQ) ν t z₀.im)).symm
  have hγ_cont : ContinuousOn γ_ray (Icc 0 z₀.re) := by
    rw [hγ_eq_fermi]
    intro t ht
    have hz : polarParameterCLM (t, z₀.im) ∈ almostFlatFermiChartDomain (barrierRegularMetric ctx.hQ) ν := by
      rw [almost_flat_fermi_chart_mem_domain_iff]; exact (hstay_z0 t ht).1
    exact (continuous_subtype_val.continuousAt.comp
      (almost_flat_fermi_chart_ray_smooth (barrierRegularMetric ctx.hQ) hcurve.smooth hz).continuousAt).continuousWithinAt
  have hγ0 : γ_ray 0 = (Ψ_g ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ) := by
    dsimp only [γ_ray]; rw [zero_smul, Exponential.expMap_zero]; exact hνz0_eq
  have hγ_end : γ_ray z₀.re = (Ψ_w w_w : ℂ) := by
    have h1 : almostFlatFermiMap (barrierRegularMetric ctx.hQ) ν z₀ =
        Exponential.expMap (barrierRegularMetric ctx.hQ) (ν z₀.im).proj (z₀.re • (ν z₀.im).snd) := by
      conv_lhs => rw [← almost_flat_fermi_chart_parameter_eq z₀]
      exact almost_flat_fermi_chart_map_apply (barrierRegularMetric ctx.hQ) ν z₀.re z₀.im
    exact congrArg Subtype.val (h1.symm.trans hΨw_eq.symm)
  have hγ_enter : ∃ δ > (0 : ℝ), δ < z₀.re ∧ ∀ τ ∈ Ioc 0 δ,
      γ_ray τ ∈ φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) := by
    obtain ⟨δ₀, hδ₀, hpos⟩ := hpos_inW_full z₀.im hz₀_s
    refine ⟨min (δ₀ / 2) (z₀.re / 2), lt_min (half_pos hδ₀) (half_pos hz₀_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hz₀_pos), fun τ hτ => ?_⟩
    exact (hpos τ ⟨hτ.1, lt_of_le_of_lt (hτ.2.trans (min_le_left _ _)) (half_lt_self hδ₀)⟩).2.2
  have hz₀_lt_R₂' : 2 * ρ + z₀.re < R₂' := by
    have h2Ωρ : 2 * Ω₁_cor * ρ = R₂ / 2 := by dsimp only [ρ]; field_simp [hΩ_pos.ne']; ring
    have h2ρ : 2 * ρ < R₂ / 6 := by
      dsimp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hΩ12, hR₂_pos]
    dsimp only [R₂']; linarith only [hz₀_re_lt, h2Ωρ, h2ρ, hR₂_pos]
  have hz₀_lt_M : z₀.re < 2 * ((M_wall : ℝ) - 1) * ρ := by
    have h1 : 2 < Ω₁_cor * (8 * w_ext) := by nlinarith only [hΩ12, hw]
    have h2 : 0 < Ω₁_cor * ρ := mul_pos hΩ_pos hρ_pos
    have h3 : 2 * Ω₁_cor * ρ < Ω₁_cor ^ 2 * (8 * w_ext) * ρ := by nlinarith only [h1, h2]
    have hM2 : (2 : ℝ) ≤ (M_wall : ℝ) := by exact_mod_cast hM_ge2
    nlinarith only [hz₀_re_lt, h3, hRM, hρ_pos, hM2]
  have hcommon_img : (Ψ_w w_w : ℂ) ∈
      φ_s '' (Ioo ρ R₂' ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) := by
    rw [← hγ_end]
    have hball_z0 : ‖coordinateToEuclidean (surfaceCartesianEquiv
        (ctx.Q (Ψ_g ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ) : 𝔼))‖ ≤ 2 * ρ := by
      have hνeq : (ν z₀.im).proj.1 = (Ψ_g ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ) :=
        hνz0_eq
      rw [← hνeq]; exact hball z₀.im hz₀_s
    exact cm1_short_outward_ray_stays_in_strip ctx.hQ mg_g hr₂ (by linarith only [hr₂, hr2E, h4rE_lt_ρ])
      hR₂'_lt hk_lo hk_hi H
      hM_ge2 hlow hgap1 horder hgap2 hhigh hθ₀_mid
      hball_z0 hz₀_pos hγ_cont hγ0
      (fun τ hτ => (hstay_z0 τ ⟨hτ.1.le, hτ.2⟩).2.1 hτ.1) hγ_enter
      (hstay_z0 z₀.re ⟨hz₀_pos.le, le_rfl⟩).2.2 hz₀_lt_R₂' hz₀_lt_M
  obtain ⟨⟨r_c, θ_c⟩, ⟨⟨hrc_lo, hrc_hi⟩, ⟨hθc_lo, hθc_hi⟩⟩, hrc_eq⟩ := hcommon_img
  set w_g : ℂ := (Real.log r_c : ℂ) + ((θ_c + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I
  have hrc_pos : 0 < r_c := hρ_pos.trans hrc_lo
  have hwg_in : w_g ∈ almostFlatLogRegion r₂ R₂ α m₀ := by
    have hiL0 : (0 : ℝ) ≤ (iL : ℝ) := by exact_mod_cast hlow
    have hiR_le : (iR : ℝ) ≤ (m_sub : ℝ) - 1 := by exact_mod_cast hhigh
    refine ⟨by simpa [w_g] using Real.log_lt_log hr₂ (by linarith only [hr₂, hr2E, h4rE_lt_ρ, hrc_lo]),
      by simpa [w_g] using Real.log_lt_log hrc_pos (hrc_hi.trans hR₂'_lt),
      by simp [w_g]; nlinarith only [hk_lo, hθc_lo, hiL0, hpi],
      by simp [w_g]; nlinarith only [hk_hi, hθc_hi, hiR_le, hpi]⟩
  have hcommon : Ψ_g w_g = Ψ_w w_w := Subtype.ext hrc_eq
  have hF_ww_norm : ‖coordinateToEuclidean (regularLocusCartesian ctx.Q (Ψ_w w_w))‖ < (3 / 5 : ℝ) * R₂ := by
    have hed := (eVariationOn.edist_le (fun τ => coordinateToEuclidean
        (surfaceCartesianEquiv (ctx.Q (γ_ray τ) : 𝔼)))
      (left_mem_Icc.mpr hz₀_pos.le) (right_mem_Icc.mpr hz₀_pos.le)).trans
      (hstay_z0 z₀.re ⟨hz₀_pos.le, le_rfl⟩).2.2
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hz₀_pos.le] at hed
    have htri := norm_sub_norm_le (coordinateToEuclidean (surfaceCartesianEquiv (ctx.Q (γ_ray z₀.re) : 𝔼)))
      (coordinateToEuclidean (surfaceCartesianEquiv (ctx.Q (γ_ray 0) : 𝔼)))
    rw [← dist_eq_norm, dist_comm] at htri
    have h0_le : ‖coordinateToEuclidean (surfaceCartesianEquiv (ctx.Q (γ_ray 0) : 𝔼))‖ ≤ 2 * ρ := by
      have h0eq : γ_ray 0 = ((ν z₀.im).proj : ℂ) := by
        dsimp only [γ_ray]; rw [zero_smul, Exponential.expMap_zero]
      rw [h0eq]; exact hball z₀.im hz₀_s
    have h2Ωρ : 2 * Ω₁_cor * ρ = R₂ / 2 := by dsimp only [ρ]; field_simp [hΩ_pos.ne']; ring
    have h2ρ : 2 * ρ < R₂ / 24 := by
      dsimp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hΩ12, hR₂_pos]
    change ‖coordinateToEuclidean (surfaceCartesianEquiv (ctx.Q (Ψ_w w_w : ℂ) : 𝔼))‖ < _
    rw [← hγ_end]; linarith only [htri, hed, h0_le, hz₀_re_lt, h2Ωρ, h2ρ, hR₂_pos]
  have hwg_im_lo : α + 2 * Real.pi * (k_band : ℝ) + 20 * Real.pi < w_g.im := by
    have : (iL : ℝ) = 10 := by dsimp [iL]; norm_num
    simp only [w_g, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    nlinarith only [hθc_lo, hk_band_lo, this, hpi]
  have hwg_im_hi : w_g.im < α + 2 * Real.pi * ((k_band + B_w : ℕ) : ℝ) - 20 * Real.pi := by
    have : (iR : ℝ) ≤ (m_sub : ℝ) - 16 := by exact_mod_cast (show iR ≤ (m_sub : ℤ) - 16 by dsimp [iR, kP, m_sub, B_w]; omega)
    simp only [w_g, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    nlinarith only [hθc_hi, hk_band_hi, this, hpi]
  have hr₂_small : 48 * r₂ < R₂ := by
    have h1 : 8 * r₂ < ρ := by linarith only [hr₂, hr2E, h4rE_lt_ρ]
    have h2 : 48 * ρ < R₂ := by
      dsimp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hΩ12, hR₂_pos]
    linarith only [h1, h2, hρ_pos]
  exact cm1_wall_regraph_and_match_sheet ctx hw hε hε_le hr₂ hR₂_pos hr₂_small hτ0 hτ1
    (by omega) mg_g hheight mg_w_raw hwg_in hw_w_raw hcommon hF_ww_norm hwg_im_lo hwg_im_hi

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_horizontal_wall_from_band
