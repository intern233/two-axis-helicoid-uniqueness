import TwoAxisHelicoid.ThinSlabPropII13NestingAux
import TwoAxisHelicoid.ThinSlabPropII13StepOrder

/-!
# Thin-slab CM IV Prop II.1.3 nesting: Big-Overlap Case A (`NestingBigA`)

Kills ALL three boundary types (Type I `g.Ψ(K₁)`, Type II `B.ds.Ψ₂(K₂)`, Type III `closure B_opp`)
at any point `q ∈ closure B'.oh.SigmaMinus` with `(38 / 10) * s' < dist (Y q) (Y y')` and
`4 * s ≤ dist (Y q) (Y y)` in both Near and Far Big-Overlap regimes:
1. `thinSlab_nested_big_kill_type1`
2. `thinSlab_nested_big_kill_type2`
3. `thinSlab_nested_big_kill_type3`
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Reusable tight-height helper for `th.u_h` -/

private theorem th_u_h_abs_le_a2
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    (th : ThinSlabTightHorizData g.mg)
    {ξ : ℂ}
    (hξ : ξ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < z.re ∧
      z.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th.α_lo < z.im ∧ z.im < th.α_hi}) :
    |th.u_h ξ| ≤ (176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * Real.exp ξ.re := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  set w : ℂ := th.w_map ξ
  have hw_dom : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := th.mapsTo_w hξ
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have hρ_lo : s / 4 < Real.exp w.re := by
    calc s / 4 = Real.exp (Real.log (s / 4)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp w.re := Real.exp_lt_exp.mpr hw_dom.1
  have hρ_hi : Real.exp w.re < R_loc / (2 * C₂) := by
    calc Real.exp w.re < Real.exp (Real.log (R_loc / (2 * C₂))) := Real.exp_lt_exp.mpr hw_dom.2.1
      _ = R_loc / (2 * C₂) := Real.exp_log (by linarith only [hs_out, hs_pos])
  have hu_norm : |B.ds.u_norm w| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp w.re - s| := by
    have h1 := htight.1 (Real.exp w.re) ⟨hρ_lo, hρ_hi⟩ w.im ⟨hw_dom.2.2.1, hw_dom.2.2.2⟩
    rwa [Real.log_exp, Complex.re_add_im] at h1
  have hgu_eq : |g.u w| = |B.ds.u_norm w| := by
    rcases B.ds.choice with ⟨_, _, hu'⟩ | ⟨_, _, hu'⟩
    · rw [hu']
    · rw [hu']; dsimp only; rw [abs_neg]
  have hrc := (abs_le.mp (th.re_close ξ hξ)).2
  have hexp_100 : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
    have h1 : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 100 : ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith only [h2]
  have hρ_le : Real.exp w.re ≤ (102 / 100 : ℝ) * Real.exp ξ.re := by
    calc Real.exp w.re ≤ Real.exp (ξ.re + 1 / 100) := Real.exp_le_exp.mpr (by linarith only [hrc])
      _ = Real.exp ξ.re * Real.exp (1 / 100 : ℝ) := Real.exp_add _ _
      _ ≤ Real.exp ξ.re * (102 / 100 : ℝ) := mul_le_mul_of_nonneg_left hexp_100 (Real.exp_pos _).le
      _ = (102 / 100 : ℝ) * Real.exp ξ.re := by ring
  have hu_eq_h : th.u_h ξ = Y (g.Ψ w) 2 - Y y 2 := by
    have h := congrFun (th.graph_h ξ hξ) 2
    simpa [logarithmicGraph, w] using h.symm
  have habs_sub : |Real.exp w.re - s| ≤ Real.exp w.re + s :=
    abs_le.mpr ⟨by linarith only [Real.exp_pos w.re, hs_pos], by linarith only [Real.exp_pos w.re, hs_pos]⟩
  rw [hu_eq_h]
  have htri : |Y (g.Ψ w) 2 - Y y 2| ≤ |g.u w| + (1 / 2000 : ℝ) * Real.exp w.re := by
    have h1 : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := htilt_g
    have hdot : (Y (g.Ψ w) - Y y) 2 =
        ((exp w).re * g.T ![0, 0, 1] 0 + (exp w).im * g.T ![0, 0, 1] 1) + g.u w * g.T ![0, 0, 1] 2 := by
      have h0 := (g.mg.orthogonal (Y (g.Ψ w) - Y y) ![0, 0, 1]).symm
      rw [g.mg.graph w hw_dom] at h0
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_add, mul_one] at h0
      linarith only [h0]
    have hTe3_unit : (g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2 + (g.T ![0, 0, 1] 2) ^ 2 = 1 := by
      have h2 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h2
      nlinarith only [h2]
    have ha2 : |g.T ![0, 0, 1] 2| ≤ 1 :=
      abs_le_of_sq_le_sq (by nlinarith only [hTe3_unit, sq_nonneg (g.T ![0, 0, 1] 0), sq_nonneg (g.T ![0, 0, 1] 1)]) zero_le_one
    have hcs : |(exp w).re * g.T ![0, 0, 1] 0 + (exp w).im * g.T ![0, 0, 1] 1| ≤
        (1 / 2000 : ℝ) * Real.exp w.re := by
      have h2 : ((exp w).re * g.T ![0, 0, 1] 0 + (exp w).im * g.T ![0, 0, 1] 1) ^ 2 ≤
          ((exp w).re ^ 2 + (exp w).im ^ 2) * ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) := by
        nlinarith only [sq_nonneg ((exp w).re * g.T ![0, 0, 1] 1 - (exp w).im * g.T ![0, 0, 1] 0)]
      have he2 : (exp w).re ^ 2 + (exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have := Complex.sq_norm (exp w); rw [Complex.norm_exp, Complex.normSq_apply] at this; nlinarith only [this]
      rw [he2] at h2
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at h3
      nlinarith only [h3, h1, Real.exp_pos w.re]
    change |Y (g.Ψ w) 2 - Y y 2| ≤ _
    rw [show Y (g.Ψ w) 2 - Y y 2 = (Y (g.Ψ w) - Y y) 2 from rfl, hdot]
    have htr := abs_add_le ((exp w).re * g.T ![0, 0, 1] 0 + (exp w).im * g.T ![0, 0, 1] 1) (g.u w * g.T ![0, 0, 1] 2)
    have ht2 : |g.u w * g.T ![0, 0, 1] 2| ≤ |g.u w| := by
      rw [abs_mul]; nlinarith only [ha2, abs_nonneg (g.u w), abs_nonneg (g.T ![0, 0, 1] 2)]
    linarith only [htr, hcs, ht2]
  linarith only [htri, hgu_eq, hu_norm, habs_sub, hρ_le, Real.exp_pos ξ.re, hs_pos]

/-! ## 2. Big-Overlap helper: `s < B'.base.R_out` and `D + B'.base.R_out < 3 * B'.base.R_out` -/

private theorem bigOverlap_s_and_D_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B' : ThinSlabRegionsBundle d g')
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out))) :
    (29 / 10 : ℝ) * s < B'.base.R_out ∧
    dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < 2 * B'.base.R_out := by
  have hs_pos : 0 < s := hp.s_pos
  rcases hregime with ⟨hD4, -, -, h8⟩ | ⟨hfar, -, h78 | hsub⟩
  · exact ⟨by linarith only [hD4, h8, hs_pos], by linarith only [hD4, h8, hs_pos]⟩
  · exact ⟨by linarith only [hfar, h78, hs_pos], by linarith only [hfar, h78, hs_pos]⟩
  · exact ⟨by linarith only [hfar, hsub, hs_pos], by linarith only [hfar, hsub, hs_pos]⟩

/-! ## 4. Case A Type II kill (`q = B.ds.Ψ₂ w ∈ B'.oh.SigmaMinus`, `3.8 * s' < dist(q, y')`) -/

theorem thinSlab_nested_big_kill_type2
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
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out)))
    {q : M} (hq_sm' : q ∈ B'.oh.SigmaMinus)
    (hq_gt' : (38 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')))
    (hq_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {ρ θ : ℝ} (hρ : ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4))
    (hθ : θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)))
    (hq_eq : q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hs'_out4 : 50 * s' < R_loc' / (4 * C₂) := by
    linarith only [hs'_out, show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have ⟨hrad_lt, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  have ⟨hs_lt_Rout', hD_lt_2Rout'⟩ := bigOverlap_s_and_D_bounds hp B' hregime
  have hqD' : q ∈ B'.base.D := by
    rw [B'.SigmaMinus_eq] at hq_sm'
    split_ifs at hq_sm' with h
    · exact B'.sp.W_low_sub_D (B'.sp.U_low_eq ▸ hq_sm').1
    · exact B'.sp.W_high_sub_D (B'.sp.U_high_eq ▸ hq_sm').1
  have hq_lt_Rout' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) < B'.base.R_out :=
    mem_ball.mp (B'.base.D_maps hqD')
  have hq_lt_Rout : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
    mem_ball.mp (B.base.D_maps (hclD'_sub_D (subset_closure hqD')))
  set w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
  have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
  have hR4_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
    have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
    linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
  have hw_ext : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
    ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
     by simp [w]; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hR4_ext, hs_pos]),
     by simp [w]; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
     by simp [w]; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN2, hN3, Real.pi_pos]⟩
  have hsq_q := thinSlab_dist_sq_Ψ₂_eq B.ds hw_ext
  have hre_w : w.re = Real.log ρ := by simp [w]
  rw [← hq_eq, hre_w, Real.exp_log hρ_pos] at hsq_q
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have hρ_gt3 : 3 * s < ρ := by
    by_contra hle; push Not at hle
    have hu := htight.2 w hw_ext
    rw [hre_w, Real.exp_log hρ_pos] at hu
    have habs : |ρ - s| ≤ 3 * s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hle, hs_pos]⟩
    have hu_sq : B.ds.u₂_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
    have h4sq : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq_ge4 2
    nlinarith only [hsq_q, hu_sq, h4sq, hle, hρ_pos, hs_pos]
  have hρ_lt_R4 : ρ < R_loc / (4 * C₂) := by linarith only [hρ.2, hs_pos]
  have hρ_lt_3Rout' : ρ < 3 * B'.base.R_out := by
    have hρ_le_d : ρ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) :=
      le_of_sq_le_sq (by nlinarith only [hsq_q, sq_nonneg (B.ds.u₂_norm w)]) dist_nonneg
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
      (coordinateToEuclidean (Y y))
    linarith only [hρ_le_d, htri, hq_lt_Rout', hD_lt_2Rout']
  -- Obtain lower `g.Ψ` companion `w_s` with `Δu > 0`.
  obtain ⟨w_s, Δu, hws_re, hws_im, hws_dom, hΔu_pos, hΔu_eq, hΔz_ge, hΔp_le⟩ :=
    thinSlab_Ψ₂_lower_g_companion hp hN hε_pos hε_le hC₂ hscale hβ B hρ.1 hρ.2 hθ.1 hθ.2
  rw [← hq_eq] at hΔz_ge hΔp_le
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  set p : ℂ := spatialGraphProjection 0 1 (Y q)
  set p₁ : ℂ := spatialGraphProjection 0 1 (Y (g.Ψ w_s))
  have hd0_le_D : ‖y₂' - y₁'‖ ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) :=
    norm_spatialGraphProjection_sub_le_dist (Y y') (Y y)
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  -- Bound `‖p - p₁‖ < (1 / 500) * B'.base.R_out` from `Δu ≤ 4 * s + (1 / 250) * ρ`.
  have hΔp_small : ‖p - p₁‖ < (1 / 500 : ℝ) * B'.base.R_out := by
    have hΔu_le : Δu ≤ 4 * s + (1 / 250 : ℝ) * ρ := by
      have hu2 := htight.2 w hw_ext
      rw [hre_w, Real.exp_log hρ_pos] at hu2
      have hρ_lo1 : s / 4 < ρ := by linarith only [hρ_gt3, hs_pos]
      have hρ_hi1 : ρ < R_loc / (2 * C₂) := by
        linarith only [hρ_lt_R4, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
      have hu1 := htight.1 ρ ⟨hρ_lo1, hρ_hi1⟩ w_s.im ⟨hws_dom.2.2.1, hws_dom.2.2.2⟩
      have hws_pol : (Real.log ρ : ℂ) + (w_s.im : ℂ) * I = w_s := by rw [← hws_re]; exact Complex.re_add_im w_s
      rw [hws_pol] at hu1
      have habs_ρ : |ρ - s| ≤ ρ + s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hρ_pos, hs_pos]⟩
      have htri := abs_sub (B.ds.u₂_norm w) (B.ds.u_norm w_s)
      rw [hΔu_eq]; linarith only [htri, hu2, hu1, habs_ρ, hs_pos, hρ_pos]
    have h1 : (1 / 2000 : ℝ) * Δu < (1 / 500 : ℝ) * B'.base.R_out := by
      linarith only [hΔu_le, hs_lt_Rout', hρ_lt_3Rout', hs_pos]
    exact hΔp_le.trans_lt h1
  -- Reusable helper: for any `r ∈ (3 * s, (9/10) * (R_loc / (2 C₂)))` and `φ ∈ [g.α + 3π, g.α + 2π N - 3π]`,
  -- if `p_t := π(Y(g.Ψ (log r + φ i)))` satisfies `(25/24) * (s'/4) < ‖p_t - y₂'‖ < (24/25) * (R_loc' / (2 C₂))`
  -- and `‖y₂' - y₁'‖ + ‖p_t - y₂'‖ < (24/25) * (R_loc / (2 C₂))`, then
  -- `-((176/100) * s' + (2/1000) * ‖p_t - y₂'‖) < Y (g.Ψ (log r + φ i)) 2 - Y y' 2`.
  have hlower_g_at : ∀ {w_t : ℂ},
      Real.log ((11 / 10 : ℝ) * (s / 4)) < w_t.re → w_t.re < Real.log ((9 / 10 : ℝ) * (R_loc / (2 * C₂))) →
      g.α + 3 * Real.pi / 2 ≤ w_t.im → w_t.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi / 2 →
      (25 / 24 : ℝ) * (s' / 4) < ‖spatialGraphProjection 0 1 (Y (g.Ψ w_t)) - y₂'‖ →
      ‖spatialGraphProjection 0 1 (Y (g.Ψ w_t)) - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) →
      ‖y₂' - y₁'‖ + ‖spatialGraphProjection 0 1 (Y (g.Ψ w_t)) - y₂'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) →
      -((176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y (g.Ψ w_t)) - y₂'‖) <
        Y (g.Ψ w_t) 2 - Y y' 2 := by
    intro w_t hre1 hre2 him1 him2 hp_lo hp_hi hsum_hi
    set p_t : ℂ := spatialGraphProjection 0 1 (Y (g.Ψ w_t))
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := th₁.surj_inner2 w_t hre1 hre2 him1 him2
    have hξ₁_dom : ξ₁ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < z.im ∧ z.im < th₁.α_hi} :=
      ⟨hξ₁_mem.1, hξ₁_mem.2.1, by linarith only [hξ₁_mem.2.2.1, Real.pi_pos], by linarith only [hξ₁_mem.2.2.2, Real.pi_pos]⟩
    have hgr1 := th₁.graph_h ξ₁ hξ₁_dom
    rw [hξ₁_eq] at hgr1
    have hp1_exp : p_t - y₁' = exp ξ₁ := by
      have h0 := congrFun hgr1 0; have h1 := congrFun hgr1 1
      apply Complex.ext <;> simpa [p_t, y₁', spatialGraphProjection, logarithmicGraph] using ‹_›
    have hp1_norm : ‖p_t - y₁'‖ = Real.exp ξ₁.re := by rw [hp1_exp, Complex.norm_exp]
    have hp1_lo : (25 / 24 : ℝ) * (s / 4) < ‖p_t - y₁'‖ := by
      rw [hp1_norm]
      calc (25 / 24 : ℝ) * (s / 4) = Real.exp (Real.log ((25 / 24 : ℝ) * (s / 4))) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ξ₁.re := Real.exp_lt_exp.mpr hξ₁_mem.1
    have hp1_pol : p_t - y₁' = (‖p_t - y₁'‖ : ℂ) * exp ((ξ₁.im : ℂ) * I) := by
      rw [hp1_norm, hp1_exp]; conv_lhs => rw [← Complex.re_add_im ξ₁]; rw [exp_add, ← Complex.ofReal_exp]
    have hp2_pos : 0 < ‖p_t - y₂'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s' / 4)).trans hp_lo
    set e2 : ℂ := (p_t - y₂') / (‖p_t - y₂'‖ : ℂ)
    have he2 : ‖e2‖ = 1 := by
      dsimp only [e2]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le, div_self hp2_pos.ne']
    obtain ⟨φ₂, hφ₂_1, hφ₂_2, hφ₂_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2
    have hφ₂_in : φ₂ ∈ Icc (th₂.α_lo + 6 * Real.pi) (th₂.α_hi - 6 * Real.pi) :=
      ⟨hφ₂_1, by nlinarith only [hφ₂_2, th₂.span_eq, hN24, Real.pi_gt_three]⟩
    have hp2_pol : p_t - y₂' = (‖p_t - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
      rw [hφ₂_exp]; dsimp only [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
    have hord := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
      hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
      hp1_lo hp_lo hp_hi hsum_hi hp1_pol hp2_pol ⟨hξ₁_mem.2.2.1, hξ₁_mem.2.2.2⟩ hφ₂_in
    have hY2_t : Y (g.Ψ w_t) 2 = Y y 2 + th₁.u_h ((Real.log ‖p_t - y₁'‖ : ℂ) + (ξ₁.im : ℂ) * I) := by
      have hrew : (Real.log ‖p_t - y₁'‖ : ℂ) + (ξ₁.im : ℂ) * I = ξ₁ := by
        rw [hp1_norm, Real.log_exp]; exact Complex.re_add_im ξ₁
      rw [hrew]; have h2 := congrFun hgr1 2; simp [logarithmicGraph] at h2; linarith only [h2]
    set ξ₂ : ℂ := (Real.log ‖p_t - y₂'‖ : ℂ) + (φ₂ : ℂ) * I
    have hξ₂_dom : ξ₂ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < z.im ∧ z.im < th₂.α_hi} :=
      ⟨by simp [ξ₂]; exact Real.log_lt_log (by positivity) hp_lo,
       by simp [ξ₂]; exact Real.log_lt_log hp2_pos hp_hi,
       by simp [ξ₂]; linarith only [hφ₂_1, Real.pi_pos],
       by simp [ξ₂]; linarith only [hφ₂_in.2, Real.pi_pos]⟩
    have hu2_bd := th_u_h_abs_le_a2 hp' hN hε_pos hε_le hC₂ hscale' hβ' B' th₂ hξ₂_dom
    have hre2 : Real.exp ξ₂.re = ‖p_t - y₂'‖ := by simp [ξ₂, Real.exp_log hp2_pos]
    rw [hre2] at hu2_bd
    linarith only [(abs_le.mp hu2_bd).1, hord, hY2_t]
  -- Helper: radial shift of `w_s` by `4 * s'` when `‖p₁ - y₂'‖ ≤ (25 / 10) * s'`.
  have hshift_ws : ‖p₁ - y₂'‖ ≤ (25 / 10 : ℝ) * s' →
      -(185 / 100 : ℝ) * s' < Y (g.Ψ w_s) 2 - Y y' 2 := by
    intro hp1_le
    have h4s'_lt : 4 * s' < R_loc / (20 * C₂) := by
      have hR'leR : R_loc' ≤ R_loc := by
        nlinarith only [hR_nest, hC₂_pos, hs_pos,
          dist_nonneg (x := coordinateToEuclidean (Y y')) (y := coordinateToEuclidean (Y y))]
      have h1 : 4 * s' < R_loc' / (20 * C₂) := by
        linarith only [hs'_out4, hs'_pos, show R_loc' / (4 * C₂) = 5 * (R_loc' / (20 * C₂)) by ring]
      have h2 : R_loc' / (20 * C₂) ≤ R_loc / (20 * C₂) := div_le_div_of_nonneg_right hR'leR (by positivity)
      linarith only [h1, h2]
    have hρ_shift_hi : ρ + 4 * s' < (9 / 10 : ℝ) * (R_loc / (2 * C₂)) := by
      have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
      linarith only [hρ_lt_R4, h4s'_lt, hpos,
        show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (20 * C₂) = (1 / 20 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
    obtain ⟨hdp_lo, hdp_hi, hdY2⟩ := thinSlab_g_radial_shift_bounds hp hN hε_pos hε_le hC₂ hscale hβ
      (ρ := ρ) (δ := 4 * s') (θ := w_s.im) (by linarith only [hρ_gt3, hs_pos]) (by positivity)
      (by linarith only [hρ_shift_hi, hs_out, hs_pos]) (by linarith only [hws_im.1, Real.pi_pos])
      (by linarith only [hws_im.2, Real.pi_pos])
    have hws_pol : (Real.log ρ : ℂ) + (w_s.im : ℂ) * I = w_s := by rw [← hws_re]; exact Complex.re_add_im w_s
    rw [hws_pol] at hdp_lo hdp_hi hdY2
    set w_ss : ℂ := (Real.log (ρ + 4 * s') : ℂ) + (w_s.im : ℂ) * I
    set p_ss : ℂ := spatialGraphProjection 0 1 (Y (g.Ψ w_ss))
    change (99 / 100 : ℝ) * (4 * s') ≤ ‖p_ss - p₁‖ at hdp_lo
    change ‖p_ss - p₁‖ ≤ (101 / 100 : ℝ) * (4 * s') at hdp_hi
    change |Y (g.Ψ w_ss) 2 - Y (g.Ψ w_s) 2| ≤ (1 / 1000 : ℝ) * (4 * s') at hdY2
    have hpss_lo : (146 / 100 : ℝ) * s' ≤ ‖p_ss - y₂'‖ := by
      have htri := norm_add_le (p_ss - y₂') (y₂' - p₁)
      rw [sub_add_sub_cancel, norm_sub_rev y₂' p₁] at htri
      linarith only [htri, hdp_lo, hp1_le]
    have hpss_hi : ‖p_ss - y₂'‖ ≤ (654 / 100 : ℝ) * s' := by
      have htri := norm_add_le (p_ss - p₁) (p₁ - y₂')
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, hdp_hi, hp1_le]
    have h654_lt : (654 / 100 : ℝ) * s' < B'.base.R_out := by
      linarith only [B'.base.R_out_mem.1, hs'_out4, hs'_pos]
    have hlow := hlower_g_at (w_t := w_ss)
      (by simp [w_ss]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos, hs'_pos]))
      (by simp [w_ss]; exact Real.log_lt_log (by positivity) hρ_shift_hi)
      (by simp [w_ss]; linarith only [hws_im.1, Real.pi_pos])
      (by simp [w_ss]; linarith only [hws_im.2, Real.pi_pos])
      (by linarith only [hpss_lo, hs'_pos])
      (by linarith only [hpss_hi, hs'_out, hs'_pos])
      (by linarith only [hd0_le_D, hpss_hi, h654_lt, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
        show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])
    change -((176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p_ss - y₂'‖) < Y (g.Ψ w_ss) 2 - Y y' 2 at hlow
    linarith only [hlow, (abs_le.mp hdY2).2, hpss_hi, hs'_pos]
  -- Upper bounds on `‖p₁ - y₂'‖` and `‖y₂' - y₁'‖ + ‖p₁ - y₂'‖` (used across Cases 1b, 2, 3).
  have hp1_lt_R2' : ‖p₁ - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
    have htri := norm_add_le (p₁ - p) (p - y₂')
    rw [sub_add_sub_cancel, norm_sub_rev p₁ p] at htri
    have hle : ‖p - y₂'‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) :=
      norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')
    linarith only [htri, hΔp_small, hle, hq_lt_Rout', B'.base.R_out_mem.2, hs'_out4, hs'_pos,
      show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
  have hp1_sum_hi : ‖y₂' - y₁'‖ + ‖p₁ - y₂'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
    have htri := norm_add_le (p₁ - p) (p - y₂')
    rw [sub_add_sub_cancel, norm_sub_rev p₁ p] at htri
    have hle : ‖p - y₂'‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) :=
      norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')
    have hRout'_lt : B'.base.R_out < B.base.R_out := by
      linarith only [hrad_lt, dist_nonneg (x := coordinateToEuclidean (Y y')) (y := coordinateToEuclidean (Y y))]
    linarith only [hd0_le_D, htri, hΔp_small, hle, hq_lt_Rout', hrad_lt, hRout'_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
      show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  -- Split into the 3 cases!
  by_cases hp2_le : ‖p - y₂'‖ ≤ (25 / 10 : ℝ) * s'
  · -- Case 1: `‖p - y₂'‖ ≤ 2.5 * s'` → `Y q 2 < Y y' 2 - 2.86 * s'`.
    have hYq_lt : Y q 2 < Y y' 2 - (286 / 100 : ℝ) * s' := by
      have hsq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 =
          ‖p - y₂'‖ ^ 2 + (Y q 2 - Y y' 2) ^ 2 :=
        thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q) (Q := Y y')
      have h38 : ((38 / 10 : ℝ) * s') ^ 2 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y')), hs'_pos]) hq_gt'
      have hp2_sq : ‖p - y₂'‖ ^ 2 ≤ ((25 / 10 : ℝ) * s') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2_le 2
      have hdz_sq : ((286 / 100 : ℝ) * s') ^ 2 < (Y q 2 - Y y' 2) ^ 2 := by nlinarith only [hsq, h38, hp2_sq, hs'_pos]
      have hub : Y q 2 - Y y' 2 ≤ (176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p - y₂'‖ :=
        thinSlab_SigmaMinus_height_le_3s hp' hN hε_pos hε_le hC₂ hscale' hβ' B' hq_sm' (by linarith only [hq_gt', hs'_pos])
      have hub' : Y q 2 - Y y' 2 < (286 / 100 : ℝ) * s' := by linarith only [hub, hp2_le, hs'_pos]
      nlinarith only [hdz_sq, hub', hs'_pos]
    by_cases hp1_le : ‖p₁ - y₂'‖ ≤ (25 / 10 : ℝ) * s'
    · have hlow := hshift_ws hp1_le
      linarith only [hlow, hYq_lt, hΔz_ge, hΔu_pos, hs'_pos]
    · push Not at hp1_le
      have hp1_ub : ‖p₁ - y₂'‖ ≤ (25 / 10 : ℝ) * s' + (1 / 2000 : ℝ) * Δu := by
        have htri := norm_add_le (p₁ - p) (p - y₂')
        rw [sub_add_sub_cancel, norm_sub_rev p₁ p] at htri
        linarith only [htri, hΔp_le, hp2_le]
      have hlow := hlower_g_at (w_t := w_s)
        (by rw [hws_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos]))
        (by rw [hws_re]; exact Real.log_lt_log hρ_pos (by linarith only [hρ_lt_R4, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
        (by linarith only [hws_im.1, Real.pi_pos]) (by linarith only [hws_im.2, Real.pi_pos])
        (by linarith only [hp1_le, hs'_pos]) hp1_lt_R2' hp1_sum_hi
      change -((176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p₁ - y₂'‖) < Y (g.Ψ w_s) 2 - Y y' 2 at hlow
      linarith only [hlow, hp1_ub, hYq_lt, hΔz_ge, hΔu_pos, hs'_pos]
  · push Not at hp2_le
    by_cases hclose : ‖p - p₁‖ ≤ (1 / 4 : ℝ) * ‖p - y₂'‖
    · -- Case 2: `[p, p₁]` lies in ONE open half-annulus of `th₂` → Lipschitz segment!
      have hp2_pos : 0 < ‖p - y₂'‖ := by linarith only [hp2_le, hs'_pos]
      set e2 : ℂ := (p - y₂') / (‖p - y₂'‖ : ℂ)
      have he2 : ‖e2‖ = 1 := by
        dsimp only [e2]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le, div_self hp2_pos.ne']
      obtain ⟨φ₂, hφ₂_1, hφ₂_2, hφ₂_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 7 * Real.pi) he2
      have hφ₂_hi7 : φ₂ ≤ th₂.α_hi - 7 * Real.pi := by nlinarith only [hφ₂_2, th₂.span_eq, hN24, Real.pi_gt_three]
      have hp2_pol : p - y₂' = (‖p - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
        rw [hφ₂_exp]; dsimp only [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
          p + (t : ℂ) * (p₁ - p) ∈
            thinSlabHalfAnnulus y₂' ((25 / 24 : ℝ) * (s' / 4)) ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) φ₂ := by
        intro t ht
        have ht_norm : ‖(t : ℂ) * (p₁ - p)‖ ≤ (1 / 4 : ℝ) * ‖p - y₂'‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_sub_rev p₁ p]
          nlinarith only [hclose, ht.1, ht.2, norm_nonneg (p - p₁)]
        have hre_pos : 0 < (((p + (t : ℂ) * (p₁ - p)) - y₂') * exp (-((φ₂ : ℂ) * I))).re := by
          have hsp : ((p + (t : ℂ) * (p₁ - p)) - y₂') * exp (-((φ₂ : ℂ) * I)) =
              (‖p - y₂'‖ : ℂ) + (t : ℂ) * (p₁ - p) * exp (-((φ₂ : ℂ) * I)) := by
            conv_lhs =>
              rw [show (p + (t : ℂ) * (p₁ - p)) - y₂' = (p - y₂') + (t : ℂ) * (p₁ - p) by ring,
                add_mul, hp2_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
          rw [hsp, add_re, ofReal_re]
          have hle : |((t : ℂ) * (p₁ - p) * exp (-((φ₂ : ℂ) * I))).re| ≤ (1 / 4 : ℝ) * ‖p - y₂'‖ := by
            calc |((t : ℂ) * (p₁ - p) * exp (-((φ₂ : ℂ) * I))).re|
                ≤ ‖(t : ℂ) * (p₁ - p) * exp (-((φ₂ : ℂ) * I))‖ := Complex.abs_re_le_norm _
              _ = ‖(t : ℂ) * (p₁ - p)‖ := by rw [norm_mul, Complex.norm_exp]; simp
              _ ≤ (1 / 4 : ℝ) * ‖p - y₂'‖ := ht_norm
          linarith only [(abs_le.mp hle).1, hp2_pos]
        have hlo : (25 / 24 : ℝ) * (s' / 4) < ‖(p + (t : ℂ) * (p₁ - p)) - y₂'‖ := by
          have htri := norm_add_le ((p + (t : ℂ) * (p₁ - p)) - y₂') (-((t : ℂ) * (p₁ - p)))
          rw [show ((p + (t : ℂ) * (p₁ - p)) - y₂') + -((t : ℂ) * (p₁ - p)) = p - y₂' by ring, norm_neg] at htri
          linarith only [htri, ht_norm, hp2_le, hs'_pos]
        have hhi : ‖(p + (t : ℂ) * (p₁ - p)) - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
          have htri := norm_add_le (p - y₂') ((t : ℂ) * (p₁ - p))
          rw [show (p - y₂') + (t : ℂ) * (p₁ - p) = (p + (t : ℂ) * (p₁ - p)) - y₂' by ring] at htri
          have hle_p : ‖p - y₂'‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) :=
            norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')
          have ht_sm : ‖(t : ℂ) * (p₁ - p)‖ ≤ ‖p - p₁‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_sub_rev p₁ p]
            nlinarith only [ht.2, norm_nonneg (p - p₁)]
          linarith only [htri, hle_p, hq_lt_Rout', ht_sm, hΔp_small, B'.base.R_out_mem.2, hs'_out4, hs'_pos,
            show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
        exact ⟨hre_pos, hlo, hhi⟩
      have hlip := thinSlab_tight_u_h_lipschitz_segment hp' hN hε_pos hε_le hC₂ hscale' hβ' th₂
        (by linarith only [hφ₂_1, Real.pi_pos]) (by linarith only [hφ₂_hi7, Real.pi_pos]) hseg
      set L₂ : ℂ → ℂ := thinSlabHalfLog y₂' φ₂
      -- At `p`: `Y q 2 < Y y' 2 + th₂.u_h (L₂ p)`.
      have hL2_p : L₂ p = (Real.log ‖p - y₂'‖ : ℂ) + (φ₂ : ℂ) * I := by
        conv_lhs =>
          dsimp only [L₂, thinSlabHalfLog]
          rw [hp2_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one, ← Complex.ofReal_log hp2_pos.le]
      have hξ₂p_dom : L₂ p ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < z.re ∧
          z.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < z.im ∧ z.im < th₂.α_hi} := by
        have h1 := hseg 0 (left_mem_Icc.mpr zero_le_one)
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
        rw [hL2_p]
        exact ⟨by simp; exact Real.log_lt_log (by positivity) h1.2.1,
          by simp; exact Real.log_lt_log hp2_pos h1.2.2,
          by simp; linarith only [hφ₂_1, Real.pi_pos],
          by simp; linarith only [hφ₂_hi7, Real.pi_pos]⟩
      have hw₂p_in4 := th₂.w_map_inner4 (L₂ p) hξ₂p_dom
        (by rw [hL2_p]; simp; linarith only [hφ₂_1, Real.pi_pos])
        (by rw [hL2_p]; simp; linarith only [hφ₂_hi7, Real.pi_pos])
      have hgr2p := th₂.graph_h (L₂ p) hξ₂p_dom
      have hproj2p : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g'.Ψ (th₂.w_map (L₂ p)))) := by
        have hexp2 : exp (L₂ p) = p - y₂' := by
          rw [hL2_p, exp_add, ← Complex.ofReal_exp, Real.exp_log hp2_pos, ← hp2_pol]
        have h0 := congrFun hgr2p 0; have h1 := congrFun hgr2p 1
        simp only [Pi.sub_apply, logarithmicGraph, hexp2] at h0 h1
        apply Complex.ext
        · simp [spatialGraphProjection, p, y₂'] at h0 ⊢; linarith only [h0]
        · simp [spatialGraphProjection, p, y₂'] at h1 ⊢; linarith only [h1]
      have hbelow_p := thinSlab_below_graph_ambient_3s hp' hε_pos hε_milli hN hC₂ hscale' B'.sp
        (htilt_g'.trans (by norm_num)) (B'.SigmaMinus_eq ▸ hq_sm') (by linarith only [hq_gt', hs'_pos]) hw₂p_in4 hproj2p
      have hYq_lt_L2p : Y q 2 < Y y' 2 + th₂.u_h (L₂ p) := by
        have h2 := congrFun hgr2p 2; simp [logarithmicGraph] at h2; linarith only [hbelow_p, h2]
      -- At `p₁`: `Y y' 2 + th₂.u_h (L₂ p₁) < Y (g.Ψ w_s) 2`.
      have hp1_inU := hseg 1 (right_mem_Icc.mpr zero_le_one)
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hp1_inU
      have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp1_inU.1))
      have hre_L2p1 : (L₂ p₁).re = Real.log ‖p₁ - y₂'‖ := by
        simp [L₂, thinSlabHalfLog, Complex.log_re, Complex.norm_exp]
      have him_L2p1 : (L₂ p₁).im = Complex.arg ((p₁ - y₂') * exp (-((φ₂ : ℂ) * I))) + φ₂ := by
        simp [L₂, thinSlabHalfLog, Complex.log_im]
      have hζ1_ne : (p₁ - y₂') * exp (-((φ₂ : ℂ) * I)) ≠ 0 := by
        intro h0; have h1 := hp1_inU.1; rw [h0, zero_re] at h1; exact lt_irrefl 0 h1
      have hp1_pol2 : p₁ - y₂' = (‖p₁ - y₂'‖ : ℂ) * exp (((L₂ p₁).im : ℂ) * I) := by
        have hexp1 : exp (L₂ p₁) = p₁ - y₂' := by
          dsimp only [L₂, thinSlabHalfLog]; rw [exp_add, Complex.exp_log hζ1_ne, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        conv_lhs =>
          rw [← hexp1, ← Complex.re_add_im (L₂ p₁), exp_add, hre_L2p1, ← Complex.ofReal_exp,
            Real.exp_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s' / 4)).trans hp1_inU.2.1)]
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := th₁.surj_inner2 w_s
        (by rw [hws_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos]))
        (by rw [hws_re]; exact Real.log_lt_log hρ_pos (by linarith only [hρ_lt_R4, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
        (by linarith only [hws_im.1, Real.pi_pos]) (by linarith only [hws_im.2, Real.pi_pos])
      have hξ₁_dom : ξ₁ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < z.re ∧
          z.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < z.im ∧ z.im < th₁.α_hi} :=
        ⟨hξ₁_mem.1, hξ₁_mem.2.1, by linarith only [hξ₁_mem.2.2.1, Real.pi_pos], by linarith only [hξ₁_mem.2.2.2, Real.pi_pos]⟩
      have hgr1 := th₁.graph_h ξ₁ hξ₁_dom
      rw [hξ₁_eq] at hgr1
      have hp1_exp1 : p₁ - y₁' = exp ξ₁ := by
        have h0 := congrFun hgr1 0; have h1 := congrFun hgr1 1
        apply Complex.ext <;> simpa [p₁, y₁', spatialGraphProjection, logarithmicGraph] using ‹_›
      have hp1_norm1 : ‖p₁ - y₁'‖ = Real.exp ξ₁.re := by rw [hp1_exp1, Complex.norm_exp]
      have hp1_lo1 : (25 / 24 : ℝ) * (s / 4) < ‖p₁ - y₁'‖ := by
        rw [hp1_norm1]
        calc (25 / 24 : ℝ) * (s / 4) = Real.exp (Real.log ((25 / 24 : ℝ) * (s / 4))) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ξ₁.re := Real.exp_lt_exp.mpr hξ₁_mem.1
      have hp1_pol1 : p₁ - y₁' = (‖p₁ - y₁'‖ : ℂ) * exp ((ξ₁.im : ℂ) * I) := by
        rw [hp1_norm1, hp1_exp1]; conv_lhs => rw [← Complex.re_add_im ξ₁]; rw [exp_add, ← Complex.ofReal_exp]
      have hord1 := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
        hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
        hp1_lo1 hp1_inU.2.1 hp1_inU.2.2 hp1_sum_hi hp1_pol1 hp1_pol2
        ⟨hξ₁_mem.2.2.1, hξ₁_mem.2.2.2⟩
        ⟨by linarith only [him_L2p1, harg1.1, hφ₂_1, Real.pi_pos],
         by linarith only [him_L2p1, harg1.2, hφ₂_hi7, Real.pi_pos]⟩
      have hrew_L2p1 : (Real.log ‖p₁ - y₂'‖ : ℂ) + ((L₂ p₁).im : ℂ) * I = L₂ p₁ := by
        rw [← hre_L2p1]; exact Complex.re_add_im (L₂ p₁)
      have hrew_ξ1 : (Real.log ‖p₁ - y₁'‖ : ℂ) + (ξ₁.im : ℂ) * I = ξ₁ := by
        rw [hp1_norm1, Real.log_exp]; exact Complex.re_add_im ξ₁
      rw [hrew_L2p1, hrew_ξ1] at hord1
      have hY2_ws : Y (g.Ψ w_s) 2 = Y y 2 + th₁.u_h ξ₁ := by
        have h2 := congrFun hgr1 2; simp [logarithmicGraph] at h2; linarith only [h2]
      rw [norm_sub_rev p₁ p] at hlip
      linarith only [hΔz_ge, hYq_lt_L2p, (abs_le.mp hlip).1, hΔp_le, hord1, hY2_ws, hΔu_pos]
    · -- Case 3: `(1/4) * ‖p - y₂'‖ < ‖p - p₁‖ ≤ (1/2000) * Δu` → `s' < (1/1250) * Δu`!
      push Not at hclose
      have hs'_small : s' < (1 / 1250 : ℝ) * Δu := by linarith only [hp2_le, hclose, hΔp_le]
      have hp2_small : ‖p - y₂'‖ < (1 / 500 : ℝ) * Δu := by linarith only [hclose, hΔp_le]
      have hp1_small : ‖p₁ - y₂'‖ < (1 / 400 : ℝ) * Δu := by
        have htri := norm_add_le (p₁ - p) (p - y₂')
        rw [sub_add_sub_cancel, norm_sub_rev p₁ p] at htri
        linarith only [htri, hΔp_le, hp2_small]
      have hub_q : Y q 2 - Y y' 2 ≤ (176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p - y₂'‖ :=
        thinSlab_SigmaMinus_height_le_3s hp' hN hε_pos hε_le hC₂ hscale' hβ' B' hq_sm' (by linarith only [hq_gt', hs'_pos])
      have hYq_ub : Y q 2 - Y y' 2 < (2 / 1000 : ℝ) * Δu := by linarith only [hub_q, hs'_small, hp2_small, hΔu_pos]
      by_cases hp1_le : ‖p₁ - y₂'‖ ≤ (25 / 10 : ℝ) * s'
      · have hlow := hshift_ws hp1_le
        linarith only [hlow, hYq_ub, hΔz_ge, hs'_small, hΔu_pos]
      · push Not at hp1_le
        have hlow := hlower_g_at (w_t := w_s)
          (by rw [hws_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos]))
          (by rw [hws_re]; exact Real.log_lt_log hρ_pos (by linarith only [hρ_lt_R4, hs_out4, hs_pos,
            show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
          (by linarith only [hws_im.1, Real.pi_pos]) (by linarith only [hws_im.2, Real.pi_pos])
          (by linarith only [hp1_le, hs'_pos]) hp1_lt_R2' hp1_sum_hi
        change -((176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p₁ - y₂'‖) < Y (g.Ψ w_s) 2 - Y y' 2 at hlow
        linarith only [hlow, hYq_ub, hΔz_ge, hs'_small, hp1_small, hΔu_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_big_kill_type2
