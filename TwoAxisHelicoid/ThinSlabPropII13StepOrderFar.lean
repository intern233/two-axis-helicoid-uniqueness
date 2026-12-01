import TwoAxisHelicoid.ThinSlabPropII13StepBase
import TwoAxisHelicoid.ThinSlabPropII13StepWind

/-!
# Thin-slab CM IV Prop II.1.3 nesting sheet ordering: Far Big-Overlap

Proves `thinSlab_nested_ray_order_far`: in Far Big-Overlap (`4 * s < D`, `32 * s' ≤ D`,
`(7/8) D ≤ B'.base.R_out ∨ D - (11/10) s ≤ B'.base.R_out`), establishes strict horizontal sheet
ordering `g'(w_out, α₂_r) < g(w_out, α₁_r)` at `r_out := (35 / 100) * D` for ALL
`α₁_r ∈ Ioo th₁.α_lo th₁.α_hi` and ALL `α₂_r ∈ Icc (th₂.α_lo + 5π) (th₂.α_hi - 5π)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem far_order_subcase_A
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hR2_gt : (15 / 4 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc / (2 * C₂))
    (hR2'_gt : (144 / 100 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc' / (2 * C₂))
    (hdz_low : Y y' 2 - Y y 2 < -(7 / 10 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    {α₁_r α₂_r : ℝ}
    (hα₁_r : α₁_r ∈ Ioo th₁.α_lo th₁.α_hi)
    (hα₂_r : α₂_r ∈ Icc (th₂.α_lo + 5 * Real.pi) (th₂.α_hi - 5 * Real.pi)) :
    let D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
    let d₀ : ℝ := ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖
    let r_out : ℝ := (35 / 100 : ℝ) * D
    Y y' 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
    Y y 2 + th₁.u_h ((Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I) := by
  intro D d₀ r_out
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y' 2 - Y y 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, sq_nonneg (Y y' 2 - Y y 2), hd₀_nn, hD_pos]
  have hr_out_pos : 0 < r_out := by dsimp [r_out]; positivity
  have hr_out_lo2 : (25 / 24 : ℝ) * (s' / 4) < r_out := by dsimp [r_out]; linarith only [h32, hs'_pos]
  have hr_out_hi2 : r_out < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by dsimp [r_out]; linarith only [hR2'_gt, hD_pos]
  have hr_out_lo1 : (25 / 24 : ℝ) * (s / 4) < d₀ + r_out := by dsimp [r_out]; linarith only [hd₀_nn, hfar, hs_pos]
  have hr_out_hi1 : d₀ + r_out < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by dsimp [r_out]; linarith only [hd₀_le_D, hR2_gt, hD_pos]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have htight' := thinSlab_doubleSpiral_tight_height hp' hε_pos hε_milli hN hC₂ hscale' B'.ds
  have hexp_100 : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
    have h1 : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 100 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith only [h2]
  set ξ₁ : ℂ := (Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I
  set ξ₂ : ℂ := (Real.log r_out : ℂ) + (α₂_r : ℂ) * I
  have hξ₁_mem : ξ₁ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < ξ.im ∧ ξ.im < th₁.α_hi} :=
    ⟨by simp [ξ₁]; exact Real.log_lt_log (by positivity) hr_out_lo1,
     by simp [ξ₁]; exact Real.log_lt_log (by linarith only [hd₀_nn, hr_out_pos]) hr_out_hi1,
     by simpa [ξ₁] using hα₁_r.1, by simpa [ξ₁] using hα₁_r.2⟩
  have hξ₂_mem : ξ₂ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < ξ.im ∧ ξ.im < th₂.α_hi} :=
    ⟨by simp [ξ₂]; exact Real.log_lt_log (by positivity) hr_out_lo2,
     by simp [ξ₂]; exact Real.log_lt_log hr_out_pos hr_out_hi2,
     by simp [ξ₂]; linarith only [hα₂_r.1, Real.pi_pos],
     by simp [ξ₂]; linarith only [hα₂_r.2, Real.pi_pos]⟩
  have hw₁_full := th₁.mapsTo_w hξ₁_mem
  have hw₂_full := th₂.mapsTo_w hξ₂_mem
  have hρ₁_le : Real.exp (th₁.w_map ξ₁).re ≤ (140 / 100 : ℝ) * D := by
    have hrc := (abs_le.mp (th₁.re_close ξ₁ hξ₁_mem)).2
    have hre : ξ₁.re = Real.log (d₀ + r_out) := by simp [ξ₁]
    calc Real.exp (th₁.w_map ξ₁).re ≤ Real.exp (ξ₁.re + 1 / 100) := Real.exp_le_exp.mpr (by linarith only [hrc])
      _ = (d₀ + r_out) * Real.exp (1 / 100 : ℝ) := by rw [Real.exp_add, hre, Real.exp_log (by linarith only [hd₀_nn, hr_out_pos])]
      _ ≤ ((135 / 100 : ℝ) * D) * (102 / 100 : ℝ) :=
          mul_le_mul (by dsimp [r_out]; linarith only [hd₀_le_D, hD_pos]) hexp_100 (Real.exp_pos _).le (by positivity)
      _ ≤ (140 / 100 : ℝ) * D := by nlinarith only [hD_pos]
  have hρ₂_le : Real.exp (th₂.w_map ξ₂).re ≤ (36 / 100 : ℝ) * D := by
    have hrc := (abs_le.mp (th₂.re_close ξ₂ hξ₂_mem)).2
    have hre : ξ₂.re = Real.log r_out := by simp [ξ₂]
    calc Real.exp (th₂.w_map ξ₂).re ≤ Real.exp (ξ₂.re + 1 / 100) := Real.exp_le_exp.mpr (by linarith only [hrc])
      _ = r_out * Real.exp (1 / 100 : ℝ) := by rw [Real.exp_add, hre, Real.exp_log hr_out_pos]
      _ ≤ ((35 / 100 : ℝ) * D) * (102 / 100 : ℝ) :=
          mul_le_mul (by dsimp [r_out]; linarith only [hD_pos]) hexp_100 (Real.exp_pos _).le (by positivity)
      _ ≤ (36 / 100 : ℝ) * D := by nlinarith only [hD_pos]
  have hu₁_bd : |th₁.u_h ξ₁| ≤ (46 / 100 : ℝ) * D := by
    have hYeq : th₁.u_h ξ₁ = Y (g.Ψ (th₁.w_map ξ₁)) 2 - Y y 2 := by
      have h := congrFun (th₁.graph_h ξ₁ hξ₁_mem) 2
      simpa [logarithmicGraph] using h.symm
    rw [hYeq]
    have hv := g.vertical_coord_dev_le (htilt_g.trans (by norm_num)) hw₁_full
    have hu := htight.1 (Real.exp (th₁.w_map ξ₁).re)
      ⟨by calc s / 4 = Real.exp (Real.log (s / 4)) := (Real.exp_log (by positivity)).symm
            _ < Real.exp (th₁.w_map ξ₁).re := Real.exp_lt_exp.mpr hw₁_full.1,
       by calc Real.exp (th₁.w_map ξ₁).re < Real.exp (Real.log (R_loc / (2 * C₂))) := Real.exp_lt_exp.mpr hw₁_full.2.1
            _ = R_loc / (2 * C₂) := Real.exp_log (by linarith only [hR2_gt, hD_pos])⟩
      (th₁.w_map ξ₁).im ⟨hw₁_full.2.2.1, hw₁_full.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at hu
    have hu_eq : |g.u (th₁.w_map ξ₁)| = |B.ds.u_norm (th₁.w_map ξ₁)| := by
      rcases B.ds.choice with ⟨_, _, hu'⟩ | ⟨_, _, hu'⟩
      · rw [hu']
      · rw [hu']; dsimp only; rw [abs_neg]
    have habs : |Real.exp (th₁.w_map ξ₁).re - s| ≤ Real.exp (th₁.w_map ξ₁).re + s :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos (th₁.w_map ξ₁).re, hs_pos], by linarith only [Real.exp_pos (th₁.w_map ξ₁).re, hs_pos]⟩
    rw [hu_eq] at hv; linarith only [hv, hu, habs, hρ₁_le, hfar, hs_pos, hD_pos]
  have hu₂_bd : |th₂.u_h ξ₂| ≤ (6 / 100 : ℝ) * D := by
    have hYeq : th₂.u_h ξ₂ = Y (g'.Ψ (th₂.w_map ξ₂)) 2 - Y y' 2 := by
      have h := congrFun (th₂.graph_h ξ₂ hξ₂_mem) 2
      simpa [logarithmicGraph] using h.symm
    rw [hYeq]
    have hv := g'.vertical_coord_dev_le (htilt_g'.trans (by norm_num)) hw₂_full
    have hu := htight'.1 (Real.exp (th₂.w_map ξ₂).re)
      ⟨by calc s' / 4 = Real.exp (Real.log (s' / 4)) := (Real.exp_log (by positivity)).symm
            _ < Real.exp (th₂.w_map ξ₂).re := Real.exp_lt_exp.mpr hw₂_full.1,
       by calc Real.exp (th₂.w_map ξ₂).re < Real.exp (Real.log (R_loc' / (2 * C₂))) := Real.exp_lt_exp.mpr hw₂_full.2.1
            _ = R_loc' / (2 * C₂) := Real.exp_log (by linarith only [hR2'_gt, hD_pos])⟩
      (th₂.w_map ξ₂).im ⟨hw₂_full.2.2.1, hw₂_full.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at hu
    have hu_eq : |g'.u (th₂.w_map ξ₂)| = |B'.ds.u_norm (th₂.w_map ξ₂)| := by
      rcases B'.ds.choice with ⟨_, _, hu'⟩ | ⟨_, _, hu'⟩
      · rw [hu']
      · rw [hu']; dsimp only; rw [abs_neg]
    have habs : |Real.exp (th₂.w_map ξ₂).re - s'| ≤ Real.exp (th₂.w_map ξ₂).re + s' :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos (th₂.w_map ξ₂).re, hs'_pos], by linarith only [Real.exp_pos (th₂.w_map ξ₂).re, hs'_pos]⟩
    rw [hu_eq] at hv; linarith only [hv, hu, habs, hρ₂_le, h32, hs'_pos, hD_pos]
  linarith only [hdz_low, (abs_le.mp hu₁_bd).1, (abs_le.mp hu₂_bd).2, hD_pos]

private theorem far_order_subcase_B_seed
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hD32_lt : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂))
    (hR2'_gt : (144 / 100 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc' / (2 * C₂))
    (hd₀_gt : (71 / 100 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) <
      ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖)
    {e_out : ℂ} (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y) =
      (‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * e_out) :
    let D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
    let y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
    let y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
    ∃ (p_mid : ℂ) (α₁₀ α₂₀ : ℝ),
      (299 / 1000 : ℝ) * D ≤ ((p_mid - y₂') * e_out⁻¹).re ∧
      ‖p_mid - y₂'‖ ≤ (31 / 100 : ℝ) * D ∧
      th₁.α_lo + 6 * Real.pi ≤ α₁₀ ∧ α₁₀ ≤ th₁.α_hi - 6 * Real.pi ∧
      th₂.α_lo + Real.pi / 2 ≤ α₂₀ ∧ α₂₀ ≤ th₂.α_hi - Real.pi / 2 ∧
      exp ((α₁₀ : ℂ) * I) = e_out ∧ exp ((α₂₀ : ℂ) * I) = e_out ∧
      Y y' 2 + th₂.u_h (thinSlabHalfLog y₂' α₂₀ p_mid) <
      Y y 2 + th₁.u_h (thinSlabHalfLog y₁' α₁₀ p_mid) := by
  intro D y₁' y₂'
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y' 2 - Y y 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, sq_nonneg (Y y' 2 - Y y 2), hd₀_nn, hD_pos]
  have hR2_gt : (15 / 4 : ℝ) * D < R_loc / (2 * C₂) := by
    have heq : R_loc / (5 * C₂) = (2 / 5 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [hD32_lt, heq]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  have htight' := thinSlab_doubleSpiral_tight_height hp' hε_pos hε_milli hN hC₂ hscale' B'.ds
  have hy'_not_Ehat : y' ∉ B.oh.Ehat :=
    thinSlab_nested_y'_not_Ehat hp hp' hN hε_pos hε_milli hNε hC₁ hC₂ hscale B
      (Or.inl ⟨hfar, h32, by linarith only [hD32_lt, hD_pos]⟩)
  have hball_sm : thinSlabIntrinsicClosedBall d y' (D / 2) ⊆ B.oh.SigmaMinus :=
    B.oh.intrinsic_ball_in_SigmaMinus y' hy'_sm hy'_not_Ehat hfar hD32_lt
  -- Map `e_out` into `g'.T`'s horizontal plane to pick `w_mid = log (0.30 D) + θ_e I`.
  set v_T : Fin 3 → ℝ := g'.T ![e_out.re, e_out.im, 0]
  set u_T : ℂ := ⟨v_T 0, v_T 1⟩
  have he2 : e_out.re ^ 2 + e_out.im ^ 2 = 1 := by
    have h := Complex.sq_norm e_out; rw [he_norm, one_pow, Complex.normSq_apply] at h; linarith only [h]
  have hvT_unit : v_T 0 ^ 2 + v_T 1 ^ 2 + v_T 2 ^ 2 = 1 := by
    have h1 := g'.mg.orthogonal ![e_out.re, e_out.im, 0] ![e_out.re, e_out.im, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
    change v_T 0 * v_T 0 + v_T 1 * v_T 1 + v_T 2 * v_T 2 = e_out.re * e_out.re + e_out.im * e_out.im at h1
    nlinarith only [h1, he2]
  have hvT2_bd : |v_T 2| ≤ 1 / 2000 := by
    set a_inv := g'.T.symm ![0, 0, 1]
    have hainv2 : a_inv 2 = (g'.T ![0, 0, 1]) 2 := by
      have h1 := orthogonal_symm_dot_right g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
        mul_one, zero_add] at h1; exact h1
    have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
      have h1 := orthogonal_symm g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 1 at h1; nlinarith only [h1]
    have ha_unit : (g'.T ![0, 0, 1]) 0 ^ 2 + (g'.T ![0, 0, 1]) 1 ^ 2 + (g'.T ![0, 0, 1]) 2 ^ 2 = 1 := by
      have h1 := g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hsin_sq : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt_g' 2
      rw [Real.sq_sqrt (by positivity)] at h
      rw [hainv2] at hainv_unit; linarith only [hainv_unit, ha_unit, h]
    have hvT2_eq : v_T 2 = e_out.re * a_inv 0 + e_out.im * a_inv 1 := by
      have hdot : v_T ⬝ᵥ ![0, 0, 1] = ![e_out.re, e_out.im, 0] ⬝ᵥ a_inv := by
        have h2 := g'.mg.orthogonal ![e_out.re, e_out.im, 0] a_inv
        simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply] at h2; exact h2
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, mul_one,
        zero_add, add_zero] at hdot; exact hdot
    have hcs : v_T 2 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      rw [hvT2_eq]
      have h1 : (e_out.re * a_inv 0 + e_out.im * a_inv 1) ^ 2 ≤
          (e_out.re ^ 2 + e_out.im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
        nlinarith only [sq_nonneg (e_out.re * a_inv 1 - e_out.im * a_inv 0)]
      rw [he2, one_mul] at h1; exact h1.trans hsin_sq
    exact abs_le_of_sq_le_sq hcs (by positivity)
  have huT_ge : 999 / 1000 ≤ ‖u_T‖ := by
    have h1 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
    have hv2sq : v_T 2 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvT2_bd 2
    nlinarith only [h1, hvT_unit, hv2sq, norm_nonneg u_T]
  have huT_pos : 0 < ‖u_T‖ := by linarith only [huT_ge]
  set e_T : ℂ := u_T / (‖u_T‖ : ℂ)
  have heT_norm : ‖e_T‖ = 1 := by
    dsimp only [e_T]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huT_pos.le, div_self huT_pos.ne']
  obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g'.near_center
  have hθe_ex : ∃ θ_e : ℝ, g'.α + 3 * Real.pi / 2 ≤ θ_e ∧ θ_e ≤ g'.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi / 2 ∧
      |θ_e - θ₀| ≤ 7 * Real.pi / 2 ∧ exp ((θ_e : ℂ) * I) = e_T := by
    by_cases hlow : θ₀ ≤ g'.α + 5 * Real.pi / 2
    · obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (g'.α + 3 * Real.pi / 2) heT_norm
      exact ⟨θ_e, h1, by nlinarith only [h2, hN24, Real.pi_pos],
        abs_le.mpr ⟨by linarith only [h1, hlow, Real.pi_pos], by linarith only [h2, hθ₀1, Real.pi_pos]⟩, h3⟩
    · push Not at hlow
      by_cases hhi : g'.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi / 2 ≤ θ₀
      · obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (g'.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi / 2) heT_norm
        exact ⟨θ_e, by nlinarith only [h1, hN24, Real.pi_pos], by linarith only [h2],
          abs_le.mpr ⟨by linarith only [h1, hθ₀2, Real.pi_pos], by linarith only [h2, hhi, Real.pi_pos]⟩, h3⟩
      · push Not at hhi
        obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (θ₀ - Real.pi) heT_norm
        exact ⟨θ_e, by linarith only [hlow, h1], by linarith only [hhi, h2],
          abs_le.mpr ⟨by linarith only [h1, Real.pi_pos], by linarith only [h2, Real.pi_pos]⟩, h3⟩
  obtain ⟨θ_e, hθe1, hθe2, hθe_close, hθe_exp⟩ := hθe_ex
  set r_mid : ℝ := (30 / 100 : ℝ) * D
  have hrmid_pos : 0 < r_mid := by dsimp [r_mid]; positivity
  have hs'3_le_mid : s' / 3 ≤ r_mid := by dsimp [r_mid]; linarith only [h32, hs'_pos]
  have hrmid_lt : r_mid < R_loc' / (2 * C₂) := by dsimp [r_mid]; linarith only [hR2'_gt, hD_pos]
  set w_mid : ℂ := (Real.log r_mid : ℂ) + (θ_e : ℂ) * I
  set q_mid : M := g'.Ψ w_mid
  have hw_mid_mem : w_mid ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N :=
    ⟨by simp [w_mid]; exact Real.log_lt_log (by positivity) (by linarith only [hs'3_le_mid, hs'_pos]),
     by simp [w_mid]; exact Real.log_lt_log hrmid_pos hrmid_lt,
     by simp [w_mid]; linarith only [hθe1, Real.pi_pos],
     by simp [w_mid]; linarith only [hθe2, Real.pi_pos]⟩
  have hqmid_sm : q_mid ∈ B.oh.SigmaMinus := by
    apply hball_sm; show thinSlabIntrinsicEDist d y' q_mid ≤ ENNReal.ofReal (D / 2)
    have hstep_in' : thinSlabIntrinsicEDist d (g'.Ψ ((Real.log s' : ℂ) + (θ₀ : ℂ) * I))
        (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal ((101 / 100 : ℝ) * (s' - s' / 3)) := by
      rw [thinSlabIntrinsicEDist_comm]
      exact thinSlab_graph_intrinsicEDist_radial_le g' hs'_pos hε_pos.le hε_milli (by linarith only [hs'_pos]) (by linarith only [hs'_pos])
        (by linarith only [hs'_out, hs'_pos]) hθ₀1 hθ₀2
    have hstep_ang := thinSlab_graph_intrinsicEDist_angular_le g' hs'_pos hε_pos.le hε_milli (ρ := s' / 3) (θ₁ := θ₀) (θ₂ := θ_e)
      (by linarith only [hs'_pos]) (by linarith only [hs'_out, hs'_pos]) hθ₀1 hθ₀2
      (by linarith only [hθe1, Real.pi_pos]) (by linarith only [hθe2, Real.pi_pos])
    have hstep_out := thinSlab_graph_intrinsicEDist_radial_le g' hs'_pos hε_pos.le hε_milli (ρ₁ := s' / 3) (ρ₂ := r_mid) (θ := θ_e)
      (by linarith only [hs'_pos]) hs'3_le_mid hrmid_lt
      (by linarith only [hθe1, Real.pi_pos]) (by linarith only [hθe2, Real.pi_pos])
    have ht1 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log s' : ℂ) + (θ₀ : ℂ) * I)) (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I))
    have ht2 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I)) (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ_e : ℂ) * I))
    have ht3 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ_e : ℂ) * I)) q_mid
    have htot : thinSlabIntrinsicEDist d y' q_mid ≤
        ENNReal.ofReal (2 * s' + (101 / 100 : ℝ) * (s' - s' / 3) +
          (101 / 100 : ℝ) * (s' / 3) * |θ_e - θ₀| + (101 / 100 : ℝ) * (r_mid - s' / 3)) := by
      rw [ENNReal.ofReal_add (by nlinarith only [hs'_pos, abs_nonneg (θ_e - θ₀)]) (by linarith only [hs'3_le_mid]),
        ENNReal.ofReal_add (by linarith only [hs'_pos]) (by positivity),
        ENNReal.ofReal_add (by positivity) (by linarith only [hs'_pos])]
      exact ht3.trans (add_le_add (ht2.trans (add_le_add (ht1.trans (add_le_add hdist₀ hstep_in')) hstep_ang)) hstep_out)
    refine htot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hang_le : (101 / 100 : ℝ) * (s' / 3) * |θ_e - θ₀| ≤ (101 / 100 : ℝ) * (s' / 3) * (7 / 2 * (315 / 100)) :=
      mul_le_mul_of_nonneg_left (hθe_close.trans (by linarith only [hpi])) (by positivity)
    dsimp only [r_mid]; linarith only [hang_le, h32, hs'_pos, hD_pos]
  have hgu'_bd : |g'.u w_mid| ≤ (56 / 1000 : ℝ) * D := by
    have hu := htight'.1 r_mid ⟨by dsimp [r_mid]; linarith only [h32, hs'_pos], hrmid_lt⟩ θ_e
      ⟨by linarith only [hθe1, Real.pi_pos], by linarith only [hθe2, Real.pi_pos]⟩
    have hu_eq : |g'.u w_mid| = |B'.ds.u_norm w_mid| := by
      rcases B'.ds.choice with ⟨_, _, hu'⟩ | ⟨_, _, hu'⟩
      · rw [hu']
      · rw [hu']; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |r_mid - s'| ≤ r_mid := abs_le.mpr ⟨by dsimp [r_mid]; linarith only [h32, hs'_pos], by linarith only [hs'_pos]⟩
    dsimp only [w_mid, r_mid] at hu habs ⊢; linarith only [hu, habs, h32, hs'_pos, hD_pos]
  set p_mid : ℂ := spatialGraphProjection 0 1 (Y q_mid)
  set ζ_mid : ℂ := (p_mid - y₂') * e_out⁻¹
  have hζ_re : (299 / 1000 : ℝ) * D ≤ ζ_mid.re := by
    have hdot_horiz : ζ_mid.re = (Y q_mid - Y y') ⬝ᵥ ![e_out.re, e_out.im, 0] := by
      have heinv : e_out⁻¹ = starRingEnd ℂ e_out := by
        have hmul : e_out * starRingEnd ℂ e_out = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm]; norm_num
        exact inv_eq_of_mul_eq_one_right hmul
      dsimp only [ζ_mid]; rw [heinv, mul_re, Complex.conj_re, Complex.conj_im, sub_re, sub_im]
      simp [dotProduct, Fin.sum_univ_three, p_mid, y₂', spatialGraphProjection]
    have hdot_T : (Y q_mid - Y y') ⬝ᵥ ![e_out.re, e_out.im, 0] = r_mid * ‖u_T‖ + g'.u w_mid * v_T 2 := by
      have h1 := (g'.mg.orthogonal (Y q_mid - Y y') ![e_out.re, e_out.im, 0]).symm
      rw [g'.mg.graph w_mid hw_mid_mem] at h1
      have hexp_w : exp w_mid = (r_mid : ℂ) * e_T := by
        dsimp only [w_mid]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hrmid_pos, hθe_exp]
      have hre_eT : (exp w_mid).re * v_T 0 + (exp w_mid).im * v_T 1 = r_mid * ‖u_T‖ := by
        rw [hexp_w]
        have hu_eq : e_T.re * v_T 0 + e_T.im * v_T 1 = ‖u_T‖ := by
          have h1 : e_T.re = v_T 0 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_re]
          have h2 : e_T.im = v_T 1 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_im]
          have h3 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
          rw [h1, h2]; field_simp [huT_pos.ne']; linarith only [h3]
        simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
        linarith only [show r_mid * e_T.re * v_T 0 + r_mid * e_T.im * v_T 1 = r_mid * (e_T.re * v_T 0 + e_T.im * v_T 1) by ring,
          congrArg (r_mid * ·) hu_eq]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 ⊢
      change _ = (exp w_mid).re * v_T 0 + (exp w_mid).im * v_T 1 + g'.u w_mid * v_T 2 at h1
      rw [hre_eT] at h1; exact h1
    rw [hdot_horiz, hdot_T]
    have hprod : |g'.u w_mid * v_T 2| ≤ (56 / 2000000 : ℝ) * D := by
      rw [abs_mul]; nlinarith only [hgu'_bd, hvT2_bd, abs_nonneg (g'.u w_mid), abs_nonneg (v_T 2), hD_pos]
    have h1 : (999 / 1000 : ℝ) * r_mid ≤ r_mid * ‖u_T‖ := by nlinarith only [huT_ge, hrmid_pos]
    dsimp only [r_mid] at h1 ⊢; linarith only [h1, (abs_le.mp hprod).1, hD_pos]
  have hpmid_norm2 : ‖p_mid - y₂'‖ ≤ (31 / 100 : ℝ) * D := by
    have hd_le : dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y')) ≤ (31 / 100 : ℝ) * D := by
      have hsq := g'.dist_sq_eq hw_mid_mem
      have hre : Real.exp w_mid.re = r_mid := by simp [w_mid, Real.exp_log hrmid_pos]
      rw [hre] at hsq
      have hgu2 : g'.u w_mid ^ 2 ≤ ((56 / 1000 : ℝ) * D) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgu'_bd 2
      dsimp only [q_mid, r_mid] at hsq ⊢
      nlinarith only [hsq, hgu2, dist_nonneg (x := coordinateToEuclidean (Y (g'.Ψ w_mid))) (y := coordinateToEuclidean (Y y')), hD_pos]
    exact (norm_spatialGraphProjection_sub_le_dist (Y q_mid) (Y y')).trans hd_le
  have hζ_norm : ‖ζ_mid‖ = ‖p_mid - y₂'‖ := by dsimp only [ζ_mid]; rw [norm_mul, norm_inv, he_norm, inv_one, mul_one]
  have hpmid_pos2 : 0 < ‖p_mid - y₂'‖ := lt_of_lt_of_le (by positivity) (hζ_re.trans (by rw [← hζ_norm]; exact Complex.re_le_norm _))
  obtain ⟨ξ₂, hξ₂_mem2, hξ₂_eq⟩ := th₂.surj_inner2 w_mid
    (by simp [w_mid]; exact Real.log_lt_log (by positivity) (by dsimp [r_mid]; linarith only [h32, hs'_pos]))
    (by simp [w_mid]; exact Real.log_lt_log hrmid_pos (by dsimp [r_mid]; linarith only [hR2'_gt, hD_pos]))
    (by simpa [w_mid] using hθe1) (by simpa [w_mid] using hθe2)
  have hξ₂_mem : ξ₂ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < ξ.im ∧ ξ.im < th₂.α_hi} :=
    ⟨hξ₂_mem2.1, hξ₂_mem2.2.1, by linarith only [hξ₂_mem2.2.2.1, Real.pi_pos], by linarith only [hξ₂_mem2.2.2.2, Real.pi_pos]⟩
  have hgr₂ := th₂.graph_h ξ₂ hξ₂_mem
  have hexp_ξ₂ : exp ξ₂ = p_mid - y₂' := by
    have h1 := congrArg (spatialGraphProjection 0 1) hgr₂
    rw [hξ₂_eq] at h1
    have h2 : spatialGraphProjection 0 1 (Y q_mid - Y y') = p_mid - y₂' := by
      apply Complex.ext <;> simp [spatialGraphProjection, p_mid, y₂', q_mid]
    have h3 : spatialGraphProjection 0 1 (logarithmicGraph th₂.u_h ξ₂) = exp ξ₂ := by
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    rw [h2, h3] at h1; exact h1.symm
  have harg_ζ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hζ_re)))
  set α₂₀ : ℝ := ξ₂.im - Complex.arg ζ_mid
  have hα₂₀_lo : th₂.α_lo + Real.pi / 2 ≤ α₂₀ := by dsimp [α₂₀]; linarith only [hξ₂_mem2.2.2.1, harg_ζ.2]
  have hα₂₀_hi : α₂₀ ≤ th₂.α_hi - Real.pi / 2 := by dsimp [α₂₀]; linarith only [hξ₂_mem2.2.2.2, harg_ζ.1]
  have hα₂₀_exp : exp ((α₂₀ : ℂ) * I) = e_out := by
    have hre_ξ₂ : Real.exp ξ₂.re = ‖p_mid - y₂'‖ := by rw [← Complex.norm_exp, hexp_ξ₂]
    have he_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
    have h1 : (‖p_mid - y₂'‖ : ℂ) * exp ((ξ₂.im : ℂ) * I) = p_mid - y₂' := by
      rw [← hre_ξ₂, Complex.ofReal_exp, ← exp_add, Complex.re_add_im, hexp_ξ₂]
    have h2 : (‖p_mid - y₂'‖ : ℂ) * (exp ((Complex.arg ζ_mid : ℂ) * I) * e_out) = p_mid - y₂' := by
      rw [← mul_assoc, ← hζ_norm, Complex.norm_mul_exp_arg_mul_I ζ_mid]
      dsimp only [ζ_mid]; rw [mul_assoc, inv_mul_cancel₀ he_ne, mul_one]
    have h3 : exp ((ξ₂.im : ℂ) * I) = exp ((Complex.arg ζ_mid : ℂ) * I) * e_out :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpmid_pos2.ne') (h1.trans h2.symm)
    dsimp only [α₂₀]
    rw [show ((ξ₂.im - Complex.arg ζ_mid : ℝ) : ℂ) * I = (ξ₂.im : ℂ) * I + -((Complex.arg ζ_mid : ℂ) * I) by push_cast; ring,
      exp_add, h3, Complex.exp_neg]; field_simp [Complex.exp_ne_zero]
  have hhl₂_mid : thinSlabHalfLog y₂' α₂₀ p_mid = ξ₂ := by
    have hre_ξ₂ : ξ₂.re = Real.log ‖p_mid - y₂'‖ := by rw [← hexp_ξ₂, Complex.norm_exp, Real.log_exp]
    have hrot : (p_mid - y₂') * exp (-((α₂₀ : ℂ) * I)) = ζ_mid := by
      rw [Complex.exp_neg, hα₂₀_exp]
    apply Complex.ext
    · simp [thinSlabHalfLog, hrot, Complex.log_re, hζ_norm, hre_ξ₂]
    · simp only [thinSlabHalfLog, hrot, add_im, Complex.log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero]
      dsimp only [α₂₀]; ring
  obtain ⟨α₁₀, hα₁₀_1, hα₁₀_2, hα₁₀_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 6 * Real.pi) he_norm
  have hα₁₀_lo : th₁.α_lo + 6 * Real.pi ≤ α₁₀ := hα₁₀_1
  have hα₁₀_hi : α₁₀ ≤ th₁.α_hi - 6 * Real.pi := by nlinarith only [hα₁₀_2, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
  have hrot₁_mid : (p_mid - y₁') * exp (-((α₁₀ : ℂ) * I)) = (d₀ : ℂ) + ζ_mid := by
    have he_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
    rw [Complex.exp_neg, hα₁₀_exp, show p_mid - y₁' = (y₂' - y₁') + (p_mid - y₂') by ring, add_mul, hy_e]
    rw [mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
  have hrot₁_re : (1009 / 1000 : ℝ) * D ≤ ((p_mid - y₁') * exp (-((α₁₀ : ℂ) * I))).re := by
    rw [hrot₁_mid, add_re, ofReal_re]; linarith only [hd₀_gt, hζ_re]
  have hpmid_norm1_lo : (1009 / 1000 : ℝ) * D ≤ ‖p_mid - y₁'‖ := by
    have h1 : ‖p_mid - y₁'‖ = ‖(p_mid - y₁') * exp (-((α₁₀ : ℂ) * I))‖ := by rw [norm_mul, Complex.norm_exp]; simp
    rw [h1]; exact hrot₁_re.trans (Complex.re_le_norm _)
  have hpmid_norm1_hi : ‖p_mid - y₁'‖ ≤ (131 / 100 : ℝ) * D := by
    have htri := norm_add_le (p_mid - y₂') (y₂' - y₁')
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hpmid_norm2, hd₀_le_D]
  set ξ₁_mid : ℂ := thinSlabHalfLog y₁' α₁₀ p_mid
  have harg₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hrot₁_re)))
  have hne_e1 : ‖exp (-((α₁₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hξ₁_mid_re : ξ₁_mid.re = Real.log ‖p_mid - y₁'‖ := by simp [ξ₁_mid, thinSlabHalfLog, Complex.log_re, hne_e1]
  have hξ₁_mid_im : ξ₁_mid.im = Complex.arg ((p_mid - y₁') * exp (-((α₁₀ : ℂ) * I))) + α₁₀ := by
    simp [ξ₁_mid, thinSlabHalfLog, Complex.log_im]
  have hξ₁_mid_mem : ξ₁_mid ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < ξ.im ∧ ξ.im < th₁.α_hi} :=
    ⟨by rw [hξ₁_mid_re]; exact Real.log_lt_log (by positivity) (by linarith only [hpmid_norm1_lo, hfar, hs_pos]),
     by rw [hξ₁_mid_re]; exact Real.log_lt_log (by linarith only [hpmid_norm1_lo, hD_pos]) (by linarith only [hpmid_norm1_hi, hR2_gt, hD_pos]),
     by rw [hξ₁_mid_im]; linarith only [harg₁.1, hα₁₀_lo, Real.pi_pos],
     by rw [hξ₁_mid_im]; linarith only [harg₁.2, hα₁₀_hi, Real.pi_pos]⟩
  have hw₁_inner4 := th₁.w_map_inner4 ξ₁_mid hξ₁_mid_mem
    (by rw [hξ₁_mid_im]; linarith only [harg₁.1, hα₁₀_lo, Real.pi_pos])
    (by rw [hξ₁_mid_im]; linarith only [harg₁.2, hα₁₀_hi, Real.pi_pos])
  have hgr₁_mid := th₁.graph_h ξ₁_mid hξ₁_mid_mem
  have hproj_mid : spatialGraphProjection 0 1 (Y q_mid) = spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁_mid))) := by
    have hrot_ne : (p_mid - y₁') * exp (-((α₁₀ : ℂ) * I)) ≠ 0 := by
      intro h0; rw [h0, zero_re] at hrot₁_re; linarith only [hrot₁_re, hD_pos]
    have hexp_ξ₁ : exp ξ₁_mid = p_mid - y₁' := by
      dsimp only [ξ₁_mid, thinSlabHalfLog]
      rw [exp_add, Complex.exp_log hrot_ne, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have h1 := congrArg (spatialGraphProjection 0 1) hgr₁_mid
    have h2 : spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁_mid)) - Y y) =
        spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁_mid))) - y₁' := by
      apply Complex.ext <;> simp [spatialGraphProjection, y₁']
    have h3 : spatialGraphProjection 0 1 (logarithmicGraph th₁.u_h ξ₁_mid) = p_mid - y₁' := by
      rw [← hexp_ξ₁]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    rw [h2, h3] at h1; dsimp only [p_mid] at h1 ⊢; exact (sub_left_inj.mp h1).symm
  have hdist_mid_gt : 4 * s < dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y)) := by
    have hle := norm_spatialGraphProjection_sub_le_dist (Y q_mid) (Y y)
    linarith only [hle, hpmid_norm1_lo, hfar, hs_pos]
  have hbelow_mid := B.oh.below_graph (htilt_g.trans (by norm_num)) q_mid hqmid_sm hdist_mid_gt
    (th₁.w_map ξ₁_mid) hw₁_inner4 hproj_mid
  have hstart_mid : Y y' 2 + th₂.u_h (thinSlabHalfLog y₂' α₂₀ p_mid) <
      Y y 2 + th₁.u_h (thinSlabHalfLog y₁' α₁₀ p_mid) := by
    rw [hhl₂_mid]
    have hY2 : Y q_mid 2 = Y y' 2 + th₂.u_h ξ₂ := by
      have h := congrFun hgr₂ 2; rw [hξ₂_eq] at h
      simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
      linarith only [h]
    have hY1 : Y (g.Ψ (th₁.w_map ξ₁_mid)) 2 = Y y 2 + th₁.u_h ξ₁_mid := by
      have h := congrFun hgr₁_mid 2
      simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
      linarith only [h]
    rw [hY2, hY1] at hbelow_mid; exact hbelow_mid
  exact ⟨p_mid, α₁₀, α₂₀, hζ_re, hpmid_norm2, hα₁₀_lo, hα₁₀_hi, hα₂₀_lo, hα₂₀_hi, hα₁₀_exp, hα₂₀_exp, hstart_mid⟩

theorem thinSlab_nested_ray_order_far
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hbig : (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
      dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out)
    {e_out : ℂ} (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y) =
      (‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * e_out) :
    let D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
    let d₀ : ℝ := ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖
    let r_out : ℝ := (35 / 100 : ℝ) * D
    (25 / 24 : ℝ) * (s' / 4) < r_out ∧ r_out < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) ∧
    (25 / 24 : ℝ) * (s / 4) < d₀ + r_out ∧ d₀ + r_out < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) ∧
    ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Ioo th₁.α_lo th₁.α_hi →
      α₂_r ∈ Icc (th₂.α_lo + 5 * Real.pi) (th₂.α_hi - 5 * Real.pi) →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y' 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y 2 + th₁.u_h ((Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I) := by
  intro D d₀ r_out
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y' 2 - Y y 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, sq_nonneg (Y y' 2 - Y y 2), hd₀_nn, hD_pos]
  obtain ⟨hD32_lt, hR2'_gt⟩ := thinSlab_nested_far_bigOverlap_bounds hp hp' hC₂ hscale B' hR_nest hfar hbig
  have hR2_gt : (15 / 4 : ℝ) * D < R_loc / (2 * C₂) := by
    have heq : R_loc / (5 * C₂) = (2 / 5 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [hD32_lt, heq]
  have hr_out_pos : 0 < r_out := by dsimp [r_out]; positivity
  have hr_out_lo2 : (25 / 24 : ℝ) * (s' / 4) < r_out := by dsimp [r_out]; linarith only [h32, hs'_pos]
  have hr_out_hi2 : r_out < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by dsimp [r_out]; linarith only [hR2'_gt, hD_pos]
  have hr_out_lo1 : (25 / 24 : ℝ) * (s / 4) < d₀ + r_out := by dsimp [r_out]; linarith only [hd₀_nn, hfar, hs_pos]
  have hr_out_hi1 : d₀ + r_out < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by dsimp [r_out]; linarith only [hd₀_le_D, hR2_gt, hD_pos]
  refine ⟨hr_out_lo2, hr_out_hi2, hr_out_lo1, hr_out_hi1, ?_⟩
  have hdz_le_710 : Y y' 2 - Y y 2 ≤ (7 / 10 : ℝ) * D := by
    by_contra hgt; push Not at hgt
    exact thinSlab_nested_far_not_above hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ' B B'
      hy'_sm hfar h32 hD32_lt hR2'_gt hgt
  by_cases hdz_low : Y y' 2 - Y y 2 < -(7 / 10 : ℝ) * D
  · intro α₁_r α₂_r hα₁_r hα₂_r _ _
    exact far_order_subcase_A hp hp' hN hε_pos hε_le hC₂ hscale hscale' hβ hβ' B B' th₁ th₂
      hfar h32 hR2_gt hR2'_gt hdz_low hα₁_r hα₂_r
  · push Not at hdz_low
    have hd₀_gt : (71 / 100 : ℝ) * D < d₀ := by
      have hdz_sq : (Y y' 2 - Y y 2) ^ 2 ≤ ((7 / 10 : ℝ) * D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [hdz_low], hdz_le_710⟩) 2
      nlinarith only [hD_sq, hdz_sq, hd₀_nn, hD_pos]
    obtain ⟨p_mid, α₁₀, α₂₀, hζ_re, hpmid_norm2, hα₁₀_lo, hα₁₀_hi, hα₂₀_lo, hα₂₀_hi,
        hα₁₀_exp, hα₂₀_exp, hstart_mid⟩ :=
      far_order_subcase_B_seed hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ' B B' th₁ th₂
        hy'_sm hfar h32 hD32_lt hR2'_gt hd₀_gt he_norm hy_e
    have he_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
    set w_out : ℂ := y₂' + (r_out : ℂ) * e_out
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        ((1 - t : ℝ) • p_mid + t • w_out) ∈
          thinSlabHalfAnnulus y₁' ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) α₁₀ ∧
        ((1 - t : ℝ) • p_mid + t • w_out) ∈
          thinSlabHalfAnnulus y₂' ((25 / 24 : ℝ) * (s' / 4)) ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) α₂₀ := by
      intro t ht
      set z_t : ℂ := (1 - t : ℝ) • p_mid + t • w_out
      have hrot2 : (z_t - y₂') * exp (-((α₂₀ : ℂ) * I)) =
          ((1 - t : ℝ) : ℂ) * ((p_mid - y₂') * e_out⁻¹) + ((t * r_out : ℝ) : ℂ) := by
        dsimp only [z_t, w_out]; rw [Complex.exp_neg, hα₂₀_exp, Complex.real_smul, Complex.real_smul]
        have hsub : ((1 - t : ℝ) : ℂ) * p_mid + (t : ℂ) * (y₂' + (r_out : ℂ) * e_out) - y₂' =
            ((1 - t : ℝ) : ℂ) * (p_mid - y₂') + ((t * r_out : ℝ) : ℂ) * e_out := by push_cast; ring
        rw [hsub, add_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
      have hre2 : (299 / 1000 : ℝ) * D ≤ ((z_t - y₂') * exp (-((α₂₀ : ℂ) * I))).re := by
        rw [hrot2, add_re, Complex.re_ofReal_mul, ofReal_re]
        change (299 / 1000 : ℝ) * D ≤ ((p_mid - y₂') * e_out⁻¹).re at hζ_re
        dsimp only [r_out]; nlinarith only [hζ_re, ht.1, ht.2, hD_pos]
      have hnorm2_lo : (299 / 1000 : ℝ) * D ≤ ‖z_t - y₂'‖ := by
        have h1 : ‖z_t - y₂'‖ = ‖(z_t - y₂') * exp (-((α₂₀ : ℂ) * I))‖ := by rw [norm_mul, Complex.norm_exp]; simp
        rw [h1]; exact hre2.trans (Complex.re_le_norm _)
      have hnorm2_hi : ‖z_t - y₂'‖ ≤ (35 / 100 : ℝ) * D := by
        have hsub : z_t - y₂' = ((1 - t : ℝ) : ℂ) * (p_mid - y₂') + ((t * r_out : ℝ) : ℂ) * e_out := by
          dsimp only [z_t, w_out]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
        rw [hsub]
        have htri := norm_add_le (((1 - t : ℝ) : ℂ) * (p_mid - y₂')) (((t * r_out : ℝ) : ℂ) * e_out)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [ht.2]),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith only [ht.1, hr_out_pos]), he_norm, mul_one] at htri
        dsimp only [r_out] at htri ⊢; nlinarith only [htri, hpmid_norm2, ht.1, ht.2, hD_pos]
      have hrot1 : (z_t - y₁') * exp (-((α₁₀ : ℂ) * I)) = (d₀ : ℂ) + (z_t - y₂') * exp (-((α₂₀ : ℂ) * I)) := by
        rw [Complex.exp_neg, hα₁₀_exp, Complex.exp_neg, hα₂₀_exp,
          show z_t - y₁' = (y₂' - y₁') + (z_t - y₂') by ring, add_mul, hy_e, mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
      have hre1 : (1009 / 1000 : ℝ) * D ≤ ((z_t - y₁') * exp (-((α₁₀ : ℂ) * I))).re := by
        rw [hrot1, add_re, ofReal_re]; linarith only [hd₀_gt, hre2]
      have hnorm1_lo : (1009 / 1000 : ℝ) * D ≤ ‖z_t - y₁'‖ := by
        have h1 : ‖z_t - y₁'‖ = ‖(z_t - y₁') * exp (-((α₁₀ : ℂ) * I))‖ := by rw [norm_mul, Complex.norm_exp]; simp
        rw [h1]; exact hre1.trans (Complex.re_le_norm _)
      have hnorm1_hi : ‖z_t - y₁'‖ ≤ (135 / 100 : ℝ) * D := by
        have htri := norm_add_le (z_t - y₂') (y₂' - y₁')
        rw [sub_add_sub_cancel] at htri; linarith only [htri, hnorm2_hi, hd₀_le_D]
      exact ⟨⟨lt_of_lt_of_le (by positivity) hre1, by linarith only [hnorm1_lo, hfar, hs_pos],
              by linarith only [hnorm1_hi, hR2_gt, hD_pos]⟩,
             ⟨lt_of_lt_of_le (by positivity) hre2, by linarith only [hnorm2_lo, h32, hs'_pos],
              by linarith only [hnorm2_hi, hR2'_gt, hD_pos]⟩⟩
    have hstep_seg := thinSlab_tight_sheet_lt_halfAnnulus_segment d th₁ th₂ (by positivity) (by positivity)
      (by linarith only [hα₁₀_lo, Real.pi_pos]) (by linarith only [hα₁₀_hi, Real.pi_pos])
      hα₂₀_lo hα₂₀_hi hseg hstart_mid
    have hhl1_out : thinSlabHalfLog y₁' α₁₀ w_out = (Real.log (d₀ + r_out) : ℂ) + (α₁₀ : ℂ) * I := by
      have hrot : (w_out - y₁') * exp (-((α₁₀ : ℂ) * I)) = ((d₀ + r_out : ℝ) : ℂ) := by
        dsimp only [w_out]; rw [Complex.exp_neg, hα₁₀_exp,
          show y₂' + (r_out : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_out : ℂ) * e_out by ring, hy_e]
        rw [show (d₀ : ℂ) * e_out + (r_out : ℂ) * e_out = ((d₀ + r_out : ℝ) : ℂ) * e_out by push_cast; ring,
          mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
      unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hd₀_nn, hr_out_pos])]
    have hhl2_out : thinSlabHalfLog y₂' α₂₀ w_out = (Real.log r_out : ℂ) + (α₂₀ : ℂ) * I := by
      have hrot : (w_out - y₂') * exp (-((α₂₀ : ℂ) * I)) = (r_out : ℂ) := by
        dsimp only [w_out]; rw [add_sub_cancel_left, Complex.exp_neg, hα₂₀_exp, mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
      unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log hr_out_pos.le]
    rw [hhl1_out, hhl2_out] at hstep_seg
    have hfull := thinSlab_tight_sheet_lt_wind_both_small_circles d th₁ th₂ (by positivity) (by positivity)
      (ρ₁ := (25 / 100 : ℝ) * D) (ρ₂ := (25 / 100 : ℝ) * D) he_norm hy_e hr_out_lo2 hr_out_hi2 hr_out_lo1 hr_out_hi1
      (by linarith only [hfar, hs_pos]) (by linarith only [hR2_gt, hD_pos])
      (by linarith only [h32, hs'_pos]) (by linarith only [hR2'_gt, hD_pos])
      (by linarith only [hd₀_gt, hD_pos])
      (by linarith only [hd₀_gt, hfar, hs_pos]) (by linarith only [hd₀_le_D, hR2_gt, hD_pos])
      (by linarith only [hd₀_gt, h32, hs'_pos]) (by linarith only [hd₀_le_D, hR2'_gt, hD_pos])
      (by nlinarith only [th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three])
      (by linarith only [hα₁₀_lo, Real.pi_pos]) (by linarith only [hα₁₀_hi, Real.pi_pos])
      ⟨by linarith only [hα₂₀_lo, Real.pi_pos], by linarith only [hα₂₀_hi, Real.pi_pos]⟩
      hα₁₀_exp hα₂₀_exp hstep_seg
    intro α₁_r α₂_r hα₁_r hα₂_r hα₁_exp hα₂_exp
    exact hfull α₁_r α₂_r hα₁_r ⟨by linarith only [hα₂_r.1, Real.pi_pos], by linarith only [hα₂_r.2, Real.pi_pos]⟩
      hα₁_exp hα₂_exp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_ray_order_far
