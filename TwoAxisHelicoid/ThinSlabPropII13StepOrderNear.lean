import TwoAxisHelicoid.ThinSlabPropII13StepBase
import TwoAxisHelicoid.ThinSlabPropII13StepWind

/-!
# Thin-slab CM IV Prop II.1.3 nesting sheet ordering: Near Big-Overlap

Proves:
1. `thinSlab_frontier_SigmaMinus_in_B8s`: any point of `frontier B.oh.SigmaMinus` at Euclidean
   distance `< 8 * s` from `y` lies in `thinSlabExtrinsicBallComponent Y V y (8 * s)`.
2. `thinSlab_nested_ray_order_near`: in Near Big-Overlap (`D ≤ 4 * s`, `y' ∉ Σ_{y, 8 * s}`,
   `32 * s' ≤ s`, `8 * s ≤ D + B'.base.R_out`), proves strict horizontal sheet ordering
   `g'(w_out, α₂_r) < g(w_out, α₁_r)` at `r_out := (55 / 10) * s - d₀` for ALL
   `α₁_r ∈ Ioo th₁.α_lo th₁.α_hi` and ALL `α₂_r ∈ Icc (th₂.α_lo + 5π) (th₂.α_hi - 5π)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Frontier of `SigmaMinus` inside `B_{8 * s}(y)` lies in `Σ_{y, 8 * s}` -/

theorem thinSlab_frontier_SigmaMinus_in_B8s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {q : M} (hq : q ∈ frontier B.oh.SigmaMinus)
    (hlt8 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s) :
    q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hlt_out : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out := by
    linarith only [hlt8, B.base.R_out_mem.1, hs_out4, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  have hclCore_sub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
      thinSlabExtrinsicBallComponent Y V y (8 * s) := by
    have hCore_sub_D : thinSlabExtrinsicBallComponent Y V y (2 * s) ⊆ B.base.D := by
      rw [B.base.D_eq]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩)
        (fun p hp2 => ⟨(connectedComponentIn_subset _ _ hp2).1,
          mem_ball.mpr ((mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).trans
            (by linarith only [B.base.R_out_mem.1, hs_out4, hs_pos]))⟩)
    have hcl_V : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆ V :=
      (closure_mono hCore_sub_D).trans B.base.D_cl_sub_V
    have hcl_le : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
        {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
      closure_minimal (fun p hp2 => (mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩))
      (fun p hpcl => ⟨hcl_V hpcl, mem_ball.mpr (lt_of_le_of_lt (hcl_le hpcl) (by linarith only [hs_pos]))⟩)
  have hreg1 : ∀ {ρ θ : ℝ}, ρ ∈ Icc ((4 / 5 : ℝ) * s) (B.base.rStar₁ θ) →
      θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) →
      (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun {ρ θ} hρ hθ => by
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
        Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
        Real.log_lt_log hρp (hρ.2.trans_lt ((B.base.rStar₁_spec θ hθ).2.1.trans hR3_lt2))
    · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using
        (by linarith only [hθ.1, Real.pi_pos] : g.α < θ)
    · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using
        (by linarith only [hθ.2, Real.pi_pos] : θ < g.α + 2 * Real.pi * (N : ℝ))
  have hreg2 : ∀ {ρ θ : ℝ}, ρ ∈ Icc ((4 / 5 : ℝ) * s) (B.base.rStar₂ θ) →
      θ ∈ Icc (B.ds.α₂ + Real.pi / 2) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) →
      (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) := fun {ρ θ} hρ hθ => by
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
        Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
        Real.log_lt_log hρp (hρ.2.trans_lt ((B.base.rStar₂_spec θ hθ).2.1.trans (by linarith only [hs_pos])))
    · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using
        (by linarith only [hθ.1, Real.pi_pos] : B.ds.α₂ < θ)
    · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using
        (by linarith only [hθ.2, Real.pi_pos] : θ < B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
  rw [B.SigmaMinus_eq] at hq
  split_ifs at hq with hsign
  · rcases B.sp.frontier_U_low_in_D q hq hlt_out with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl
    · exact B.oh.Ehat_inner_sub_comp _ (B.Ehat_eq ▸ Or.inl (Or.inr ⟨_, hreg1 hρ
        ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩, rfl⟩)) hlt8
    · exact B.oh.Ehat_inner_sub_comp _ (B.Ehat_eq ▸ Or.inr ⟨_, hreg2 hρ
        ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩, rfl⟩) hlt8
    · exact hclCore_sub hcl
  · rcases B.sp.frontier_U_high_in_D q hq hlt_out with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl
    · exact B.oh.Ehat_inner_sub_comp _ (B.Ehat_eq ▸ Or.inl (Or.inr ⟨_, hreg1 hρ
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩, rfl⟩)) hlt8
    · exact B.oh.Ehat_inner_sub_comp _ (B.Ehat_eq ▸ Or.inr ⟨_, hreg2 hρ
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩, rfl⟩) hlt8
    · exact hclCore_sub hcl

/-! ## 2. Near Big-Overlap full-band sheet ordering at `w_out` -/

theorem thinSlab_nested_ray_order_near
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
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hnear : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s)
    (hnot8 : y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s))
    (h32 : 32 * s' ≤ s)
    (hbig : 8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out)
    {e_out : ℂ} (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y) =
      (‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * e_out) :
    let d₀ : ℝ := ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖
    let r_out : ℝ := (55 / 10 : ℝ) * s - d₀
    (25 / 24 : ℝ) * (s' / 4) < r_out ∧ r_out < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) ∧
    (25 / 24 : ℝ) * (s / 4) < d₀ + r_out ∧ d₀ + r_out < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) ∧
    ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Ioo th₁.α_lo th₁.α_hi →
      α₂_r ∈ Icc (th₂.α_lo + 5 * Real.pi) (th₂.α_hi - 5 * Real.pi) →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y' 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y 2 + th₁.u_h ((Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I) := by
  intro d₀ r_out
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y' 2 - Y y 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le_D : d₀ ≤ D := by nlinarith only [hD_sq, sq_nonneg (Y y' 2 - Y y 2), hd₀_nn, dist_nonneg (x := coordinateToEuclidean (Y y')) (y := coordinateToEuclidean (Y y))]
  have hdz_abs : |Y y' 2 - Y y 2| ≤ 4 * s := by
    have h1 : (Y y' 2 - Y y 2) ^ 2 ≤ (4 * s) ^ 2 := by
      have hD2 : D ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ dist_nonneg hnear 2
      nlinarith only [hD_sq, sq_nonneg d₀, hD2]
    exact abs_le_of_sq_le_sq h1 (by positivity)
  have hd₀_le_4s : d₀ ≤ 4 * s := hd₀_le_D.trans hnear
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR2'_gt : 8 * s < R_loc' / (2 * C₂) := by
    have hRout' : 4 * s ≤ B'.base.R_out := by linarith only [hbig, hnear]
    have h4 : B'.base.R_out < R_loc' / (4 * C₂) := by linarith only [B'.base.R_out_mem.2, hs'_pos]
    have heq : R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) := by ring
    linarith only [hRout', h4, heq]
  have hr_out_lo : (15 / 10 : ℝ) * s ≤ r_out := by dsimp [r_out]; linarith only [hd₀_le_4s]
  have hr_out_hi : r_out ≤ (55 / 10 : ℝ) * s := by dsimp [r_out]; linarith only [hd₀_nn]
  have hr_out_pos : 0 < r_out := by linarith only [hr_out_lo, hs_pos]
  have hr_out_lo2 : (25 / 24 : ℝ) * (s' / 4) < r_out := by linarith only [hr_out_lo, h32, hs'_pos]
  have hr_out_hi2 : r_out < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by linarith only [hr_out_hi, hR2'_gt, hs_pos]
  have hr_out_lo1 : (25 / 24 : ℝ) * (s / 4) < d₀ + r_out := by dsimp [r_out]; linarith only [hs_pos]
  have hr_out_hi1 : d₀ + r_out < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by dsimp [r_out]; linarith only [hs_out, hs_pos]
  refine ⟨hr_out_lo2, hr_out_hi2, hr_out_lo1, hr_out_hi1, ?_⟩
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  have htight' := thinSlab_doubleSpiral_tight_height hp' hε_pos hε_milli hN hC₂ hscale' B'.ds
  have hexp_100 : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
    have h1 : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 100 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith only [h2]
  -- Core step: every sheet `α₂_r ∈ Ioo th₂.α_lo th₂.α_hi` at `w_out` lies in `B.oh.SigmaMinus`, hence below all middle sheets of `th₁`!
  have hmid_lt : ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Icc (th₁.α_lo + 4 * Real.pi) (th₁.α_hi - 4 * Real.pi) →
      α₂_r ∈ Ioo th₂.α_lo th₂.α_hi →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y' 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y 2 + th₁.u_h ((Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I) := by
    intro α₁_r α₂_r hα₁_r hα₂_r hα₁_exp hα₂_exp
    set ξ₂ : ℂ := (Real.log r_out : ℂ) + (α₂_r : ℂ) * I
    have hξ₂_mem : ξ₂ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < ξ.re ∧
        ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < ξ.im ∧ ξ.im < th₂.α_hi} :=
      ⟨by simp [ξ₂]; exact Real.log_lt_log (by positivity) hr_out_lo2,
       by simp [ξ₂]; exact Real.log_lt_log hr_out_pos hr_out_hi2,
       by simpa [ξ₂] using hα₂_r.1, by simpa [ξ₂] using hα₂_r.2⟩
    set w₂ : ℂ := th₂.w_map ξ₂
    have hw₂_mem : w₂ ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N := th₂.mapsTo_w hξ₂_mem
    set ρ₂ : ℝ := Real.exp w₂.re
    have hρ₂_pos : 0 < ρ₂ := Real.exp_pos w₂.re
    have hρ₂_lo : (4 / 5 : ℝ) * s' ≤ ρ₂ := by
      have hrc := (abs_le.mp (th₂.re_close ξ₂ hξ₂_mem)).1
      have hre_ξ : ξ₂.re = Real.log r_out := by simp [ξ₂]
      have hexp_m : (98 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
      calc (4 / 5 : ℝ) * s' ≤ r_out * (98 / 100 : ℝ) := by linarith only [hr_out_lo, h32, hs'_pos]
        _ ≤ r_out * Real.exp (-(1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hexp_m hr_out_pos.le
        _ = Real.exp (ξ₂.re - 1 / 100) := by rw [sub_eq_add_neg, Real.exp_add, hre_ξ, Real.exp_log hr_out_pos]
        _ ≤ ρ₂ := Real.exp_le_exp.mpr (by linarith only [hrc])
    have hρ₂_hi : ρ₂ ≤ (102 / 100 : ℝ) * r_out := by
      have hrc := (abs_le.mp (th₂.re_close ξ₂ hξ₂_mem)).2
      have hre_ξ : ξ₂.re = Real.log r_out := by simp [ξ₂]
      calc ρ₂ ≤ Real.exp (ξ₂.re + 1 / 100) := Real.exp_le_exp.mpr (by linarith only [hrc])
        _ = r_out * Real.exp (1 / 100 : ℝ) := by rw [Real.exp_add, hre_ξ, Real.exp_log hr_out_pos]
        _ ≤ (102 / 100 : ℝ) * r_out := by nlinarith only [hexp_100, hr_out_pos]
    have hρ₂_lt : ρ₂ < R_loc' / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hR2'_gt, hs_pos] : (0 : ℝ) < R_loc' / (2 * C₂))]
      exact Real.exp_lt_exp.mpr hw₂_mem.2.1
    -- Radial curve from `(4/5) s'` (inside `Σ_{y', 2 s'}`) to `ρ₂` (`g'.Ψ w₂`), staying in `V ∩ B_{8 s}(y)`.
    let seg : ℝ → M := fun ρ => g'.Ψ ((Real.log ρ : ℂ) + (w₂.im : ℂ) * I)
    have hseg_dom : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s') ρ₂,
        (Real.log ρ : ℂ) + (w₂.im : ℂ) * I ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N := fun ρ hρ => by
      have hρp : 0 < ρ := by linarith only [hρ.1, hs'_pos]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
          Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs'_pos])
      · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
          Real.log_lt_log hρp (hρ.2.trans_lt hρ₂_lt)
      · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using hw₂_mem.2.2.1
      · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] using hw₂_mem.2.2.2
    have hseg_B8 : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s') ρ₂,
        seg ρ ∈ V ∧ dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) < 8 * s := by
      intro ρ hρ
      have hdom := hseg_dom ρ hρ
      have hρp : 0 < ρ := by linarith only [hρ.1, hs'_pos]
      refine ⟨(connectedComponentIn_subset _ _ (g'.mapsTo_comp _ hdom)).1, ?_⟩
      have hu_eq : |g'.u ((Real.log ρ : ℂ) + (w₂.im : ℂ) * I)| = |B'.ds.u_norm ((Real.log ρ : ℂ) + (w₂.im : ℂ) * I)| := by
        rcases B'.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
        · rw [hu]
        · rw [hu]; dsimp only; rw [abs_neg]
      have hu1 := htight'.1 ρ ⟨by linarith only [hρ.1, hs'_pos], hρ.2.trans_lt hρ₂_lt⟩ w₂.im ⟨hw₂_mem.2.2.1, hw₂_mem.2.2.2⟩
      have habs_ρ : |ρ - s'| ≤ ρ + s' := abs_le.mpr ⟨by linarith only [hρp, hs'_pos], by linarith only [hρp, hs'_pos]⟩
      have hρ_le_561 : ρ ≤ (102 / 100 : ℝ) * r_out := hρ.2.trans hρ₂_hi
      have hgu_bd : |g'.u ((Real.log ρ : ℂ) + (w₂.im : ℂ) * I)| ≤ (7 / 100 : ℝ) * s := by
        rw [hu_eq]; linarith only [hu1, habs_ρ, hρ_le_561, hr_out_hi, h32, hs'_pos, hs_pos]
      have hv_dev := g'.vertical_coord_dev_le (htilt_g'.trans (by norm_num)) hdom
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hv_dev
      have hv_le : |Y (seg ρ) 2 - Y y' 2| ≤ (8 / 100 : ℝ) * s := by
        linarith only [hv_dev, hgu_bd, hρ_le_561, hr_out_hi, hs_pos]
      have hsq' := g'.dist_sq_eq hdom
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hsq'
      have hd'_le : dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y')) ≤ ρ + (7 / 100 : ℝ) * s := by
        have hgu2 : g'.u ((Real.log ρ : ℂ) + (w₂.im : ℂ) * I) ^ 2 ≤ ((7 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgu_bd 2
        nlinarith only [hsq', hgu2, hρp, hs_pos,
          dist_nonneg (x := coordinateToEuclidean (Y (seg ρ))) (y := coordinateToEuclidean (Y y'))]
      have hhor_le : ‖spatialGraphProjection 0 1 (Y (seg ρ)) - y₁'‖ ≤ (57 / 10 : ℝ) * s := by
        have h1 := (norm_spatialGraphProjection_sub_le_dist (Y (seg ρ)) (Y y')).trans hd'_le
        have htri := norm_add_le (spatialGraphProjection 0 1 (Y (seg ρ)) - y₂') (y₂' - y₁')
        rw [sub_add_sub_cancel] at htri
        change ‖spatialGraphProjection 0 1 (Y (seg ρ)) - y₁'‖ ≤ ‖spatialGraphProjection 0 1 (Y (seg ρ)) - y₂'‖ + d₀ at htri
        dsimp only [r_out] at hρ_le_561
        linarith only [htri, h1, hρ_le_561, hd₀_nn, hs_pos]
      have hvert_le : |Y (seg ρ) 2 - Y y 2| ≤ (41 / 10 : ℝ) * s := by
        have htri := abs_add_le (Y (seg ρ) 2 - Y y' 2) (Y y' 2 - Y y 2)
        rw [sub_add_sub_cancel] at htri
        linarith only [htri, hv_le, hdz_abs, hs_pos]
      have hsq_y : dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 =
          ‖spatialGraphProjection 0 1 (Y (seg ρ)) - y₁'‖ ^ 2 + (Y (seg ρ) 2 - Y y 2) ^ 2 :=
        thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y (seg ρ)) (Q := Y y)
      have h1sq : ‖spatialGraphProjection 0 1 (Y (seg ρ)) - y₁'‖ ^ 2 ≤ ((57 / 10 : ℝ) * s) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hhor_le 2
      have h2sq : (Y (seg ρ) 2 - Y y 2) ^ 2 ≤ ((41 / 10 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvert_le 2
      have hdist2 : dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 < (8 * s) ^ 2 := by
        nlinarith only [hsq_y, h1sq, h2sq, hs_pos]
      nlinarith only [hdist2, hs_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (seg ρ))) (y := coordinateToEuclidean (Y y))]
    set S_conn : Set M := thinSlabExtrinsicBallComponent Y V y' (2 * s') ∪ seg '' Icc ((4 / 5 : ℝ) * s') ρ₂
    have hS_pre : IsPreconnected S_conn := by
      have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s') ρ₂) :=
        g'.mg.continuous.comp (fun ρ hρ => ((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (by linarith only [hρ.1, hs'_pos] : ρ ≠ 0))).add continuousAt_const).continuousWithinAt)
          hseg_dom
      have hmeet : (thinSlabExtrinsicBallComponent Y V y' (2 * s') ∩ seg '' Icc ((4 / 5 : ℝ) * s') ρ₂).Nonempty :=
        ⟨seg ((4 / 5 : ℝ) * s'), B'.ds.g_in_B2s w₂.im ⟨hw₂_mem.2.2.1, hw₂_mem.2.2.2⟩,
          ⟨(4 / 5 : ℝ) * s', left_mem_Icc.mpr hρ₂_lo, rfl⟩⟩
      exact isPreconnected_connectedComponentIn.union' hmeet (isPreconnected_Icc.image seg hseg_cont)
    have hS_B8 : ∀ q ∈ S_conn, q ∈ V ∧ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s := by
      rintro q (hq2 | ⟨ρ, hρ, rfl⟩)
      · refine ⟨(connectedComponentIn_subset _ _ hq2).1, ?_⟩
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
        have hlt2 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) < 2 * s' :=
          mem_ball.mp (connectedComponentIn_subset _ _ hq2).2
        linarith only [htri, hlt2, hnear, h32, hs'_pos, hs_pos]
      · exact hseg_B8 ρ hρ
    have hS_disj_fr : Disjoint S_conn (frontier B.oh.SigmaMinus) := by
      rw [disjoint_left]; intro q hqS hqfr
      have hq8 : q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) :=
        thinSlab_frontier_SigmaMinus_in_B8s hp hN hC₂ hscale B hqfr (hS_B8 q hqS).2
      have hS_in_8 : S_conn ⊆ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
        have heq := connectedComponentIn_eq hq8
        change S_conn ⊆ connectedComponentIn _ y
        rw [heq]
        exact hS_pre.subset_connectedComponentIn hqS (fun p hpS => ⟨(hS_B8 p hpS).1, mem_ball.mpr (hS_B8 p hpS).2⟩)
      exact hnot8 (hS_in_8 (Or.inl (mem_connectedComponentIn ⟨hp'.memV, mem_ball_self (by positivity)⟩)))
    have hS_sub_sm : S_conn ⊆ B.oh.SigmaMinus :=
      thinSlab_subset_open_of_isPreconnected_disjoint_frontier hS_pre B.oh.open_SigmaMinus
        (Or.inl (mem_connectedComponentIn ⟨hp'.memV, mem_ball_self (by positivity)⟩)) hy'_sm
        (fun q hqS => disjoint_left.mp hS_disj_fr hqS)
    have hq₂_eq : g'.Ψ w₂ = seg ρ₂ := by
      dsimp only [seg, ρ₂]; rw [Real.log_exp, Complex.re_add_im w₂]
    have hq₂_sm : g'.Ψ w₂ ∈ B.oh.SigmaMinus := hq₂_eq ▸ hS_sub_sm (Or.inr ⟨ρ₂, right_mem_Icc.mpr hρ₂_lo, rfl⟩)
    -- `g'.Ψ w₂` projects to `y₂' + r_out * e_out = y₁' + (d₀ + r_out) * e_out`, distance ≥ `5.5 s > 4 s`.
    have hgr₂ := th₂.graph_h ξ₂ hξ₂_mem
    have hexp_ξ₂ : exp ξ₂ = (r_out : ℂ) * e_out := by
      dsimp only [ξ₂]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hr_out_pos, hα₂_exp]
    have hproj₂ : spatialGraphProjection 0 1 (Y (g'.Ψ w₂)) = y₂' + (r_out : ℂ) * e_out := by
      have h1 := congrArg (spatialGraphProjection 0 1) hgr₂
      have h2 : spatialGraphProjection 0 1 (Y (g'.Ψ w₂) - Y y') = spatialGraphProjection 0 1 (Y (g'.Ψ w₂)) - y₂' := by
        apply Complex.ext <;> simp [spatialGraphProjection, y₂']
      have h3 : spatialGraphProjection 0 1 (logarithmicGraph th₂.u_h ξ₂) = (r_out : ℂ) * e_out := by
        rw [← hexp_ξ₂]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [h2, h3] at h1; exact eq_add_of_sub_eq' h1
    have hy_e' : y₂' - y₁' = (d₀ : ℂ) * e_out := hy_e
    have hdist_q₂ : 4 * s < dist (coordinateToEuclidean (Y (g'.Ψ w₂))) (coordinateToEuclidean (Y y)) := by
      have hsub : spatialGraphProjection 0 1 (Y (g'.Ψ w₂)) - y₁' = ((d₀ + r_out : ℝ) : ℂ) * e_out := by
        rw [hproj₂, show y₂' + (r_out : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_out : ℂ) * e_out by ring, hy_e']
        push_cast; ring
      have hn : ‖spatialGraphProjection 0 1 (Y (g'.Ψ w₂)) - y₁'‖ = d₀ + r_out := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hr_out_pos]), he_norm, mul_one]
      have hle := norm_spatialGraphProjection_sub_le_dist (Y (g'.Ψ w₂)) (Y y)
      rw [hn] at hle; dsimp only [r_out] at hle; linarith only [hle, hs_pos]
    set ξ₁ : ℂ := (Real.log (d₀ + r_out) : ℂ) + (α₁_r : ℂ) * I
    have hξ₁_mem : ξ₁ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < ξ.re ∧
        ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < ξ.im ∧ ξ.im < th₁.α_hi} :=
      ⟨by simp [ξ₁]; exact Real.log_lt_log (by positivity) hr_out_lo1,
       by simp [ξ₁]; exact Real.log_lt_log (by linarith only [hd₀_nn, hr_out_pos]) hr_out_hi1,
       by simp [ξ₁]; linarith only [hα₁_r.1, Real.pi_pos],
       by simp [ξ₁]; linarith only [hα₁_r.2, Real.pi_pos]⟩
    have hw₁_inner4 : th₁.w_map ξ₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      th₁.w_map_inner4 ξ₁ hξ₁_mem (by simpa [ξ₁] using hα₁_r.1) (by simpa [ξ₁] using hα₁_r.2)
    have hgr₁ := th₁.graph_h ξ₁ hξ₁_mem
    have hproj_eq : spatialGraphProjection 0 1 (Y (g'.Ψ w₂)) = spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁))) := by
      have hexp_ξ₁ : exp ξ₁ = ((d₀ + r_out : ℝ) : ℂ) * e_out := by
        dsimp only [ξ₁]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith only [hd₀_nn, hr_out_pos]), hα₁_exp]
      have h1 := congrArg (spatialGraphProjection 0 1) hgr₁
      have h2 : spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁)) - Y y) =
          spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁))) - y₁' := by
        apply Complex.ext <;> simp [spatialGraphProjection, y₁']
      have h3 : spatialGraphProjection 0 1 (logarithmicGraph th₁.u_h ξ₁) = ((d₀ + r_out : ℝ) : ℂ) * e_out := by
        rw [← hexp_ξ₁]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [h2, h3] at h1
      have hp1 : spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁))) = y₁' + ((d₀ + r_out : ℝ) : ℂ) * e_out :=
        eq_add_of_sub_eq' h1
      rw [hp1, hproj₂, show y₂' + (r_out : ℂ) * e_out = y₁' + ((y₂' - y₁') + (r_out : ℂ) * e_out) by ring, hy_e']
      push_cast; ring
    have hbelow := B.oh.below_graph (htilt_g.trans (by norm_num)) (g'.Ψ w₂) hq₂_sm hdist_q₂
      (th₁.w_map ξ₁) hw₁_inner4 hproj_eq
    have hY2_2 : Y (g'.Ψ w₂) 2 = Y y' 2 + th₂.u_h ξ₂ := by
      have h := congrFun hgr₂ 2; simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h; linarith only [h]
    have hY1_2 : Y (g.Ψ (th₁.w_map ξ₁)) 2 = Y y 2 + th₁.u_h ξ₁ := by
      have h := congrFun hgr₁ 2; simp only [Pi.sub_apply, logarithmicGraph, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h; linarith only [h]
    rw [hY2_2, hY1_2] at hbelow; exact hbelow
  -- Upgrade to ALL `α₁_r ∈ Ioo th₁.α_lo th₁.α_hi` and ALL `α₂_r ∈ Icc (th₂.α_lo + 5π) (th₂.α_hi - 5π)`!
  have hspan₁ : 12 * Real.pi < th₁.α_hi - th₁.α_lo := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith only [th₁.span_eq, hN24, hpi]
  by_cases hd₀_small : d₀ ≤ (3 / 2 : ℝ) * s
  · exact thinSlab_tight_sheet_lt_wind_big_circle_shifts d th₁ th₂ (by positivity) (by positivity)
      he_norm hy_e hr_out_lo2 (by change 2 * d₀ + r_out < _; dsimp [r_out]; linarith only [hd₀_small, hR2'_gt, hs_pos])
      hr_out_lo1 hr_out_hi1 hspan₁ hmid_lt
  · push Not at hd₀_small
    obtain ⟨α₁₀, hα₁₀_1, hα₁₀_2, hα₁₀_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 5 * Real.pi) he_norm
    obtain ⟨α₂₀, hα₂₀_1, hα₂₀_2, hα₂₀_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 5 * Real.pi) he_norm
    have hα₁₀_mid : α₁₀ ∈ Icc (th₁.α_lo + 4 * Real.pi) (th₁.α_hi - 4 * Real.pi) :=
      ⟨by linarith only [hα₁₀_1, Real.pi_pos], by nlinarith only [hα₁₀_2, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]⟩
    have hα₂₀_oo : α₂₀ ∈ Ioo th₂.α_lo th₂.α_hi :=
      ⟨by linarith only [hα₂₀_1, Real.pi_pos], by nlinarith only [hα₂₀_2, th₂.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]⟩
    have hbase := hmid_lt α₁₀ α₂₀ hα₁₀_mid hα₂₀_oo hα₁₀_exp hα₂₀_exp
    have hfull := thinSlab_tight_sheet_lt_wind_both_small_circles d th₁ th₂ (by positivity) (by positivity)
      (ρ₁ := s / 2) (ρ₂ := s / 4) he_norm hy_e hr_out_lo2 hr_out_hi2 hr_out_lo1 hr_out_hi1
      (by linarith only [hs_pos]) (by linarith only [hs_out, hs_pos])
      (by linarith only [h32, hs'_pos, hs_pos]) (by linarith only [hR2'_gt, hs_pos])
      (by change _ ≤ d₀; linarith only [hd₀_small, hs_pos])
      (by change _ < d₀ - _; linarith only [hd₀_small, hs_pos])
      (by change d₀ + _ < _; linarith only [hd₀_le_4s, hs_out, hs_pos])
      (by change _ < d₀ - _; linarith only [hd₀_small, h32, hs'_pos, hs_pos])
      (by change d₀ + _ < _; linarith only [hd₀_le_4s, hR2'_gt, hs_pos])
      (by linarith only [hspan₁, Real.pi_pos])
      (by linarith only [hα₁₀_mid.1, Real.pi_pos]) (by linarith only [hα₁₀_mid.2, Real.pi_pos])
      hα₂₀_oo hα₁₀_exp hα₂₀_exp hbase
    intro α₁_r α₂_r hα₁_r hα₂_r hα₁_exp hα₂_exp
    exact hfull α₁_r α₂_r hα₁_r ⟨by linarith only [hα₂_r.1, Real.pi_pos], by linarith only [hα₂_r.2, Real.pi_pos]⟩
      hα₁_exp hα₂_exp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_frontier_SigmaMinus_in_B8s
#print axioms TwoAxisHelicoid.thinSlab_nested_ray_order_near
