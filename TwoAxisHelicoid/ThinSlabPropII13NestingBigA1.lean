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

private theorem th_u_h_abs_le_a1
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

/-! ## 3. Case A Type I kill (`q = g.Ψ w ∈ B'.oh.SigmaMinus`, `3.8 * s' < dist(q, y')`) -/

theorem thinSlab_nested_big_kill_type1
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
    {ρ θ : ℝ} (hρ : ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)))
    (hθ : θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)))
    (hq_eq : q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) :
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
  have ⟨hrad_lt, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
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
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hw_dom : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
     by simp [w]; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hR3_lt2),
     by simp [w]; linarith only [hθ.1, Real.pi_pos],
     by simp [w]; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
  have hsq_q := thinSlab_dist_sq_g_eq B.ds hw_dom
  have hre_w : w.re = Real.log ρ := by simp [w]
  rw [← hq_eq, hre_w, Real.exp_log hρ_pos] at hsq_q
  have hρ_gt3 : 3 * s < ρ := by
    by_contra hle; push Not at hle
    have hu := B.ds.height_3s ρ ⟨by linarith only [hρ.1, hs_pos], hle⟩ θ ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hu_sq : B.ds.u_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h4sq : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq_ge4 2
    nlinarith only [hsq_q, hu_sq, h4sq, hle, hρ_pos, hs_pos]
  have hρ_lt_R4 : ρ < R_loc / (4 * C₂) := by
    have hρ_le_d : ρ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) :=
      le_of_sq_le_sq (by nlinarith only [hsq_q, sq_nonneg (B.ds.u_norm w)]) dist_nonneg
    linarith only [hρ_le_d, hq_lt_Rout, B.base.R_out_mem.2, hs_pos]
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  set p : ℂ := spatialGraphProjection 0 1 (Y q)
  have hd0_le_D : ‖y₂' - y₁'‖ ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) :=
    norm_spatialGraphProjection_sub_le_dist (Y y') (Y y)
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  by_cases hp2_gt : (25 / 10 : ℝ) * s' < ‖p - y₂'‖
  · -- Subcase A1: `2.5 * s' < ‖p - y₂'‖` → direct comparison via `th₁.surj_inner2` and `below_graph_ambient_3s`.
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := th₁.surj_inner2 w
      (by rw [hre_w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos]))
      (by rw [hre_w]; exact Real.log_lt_log hρ_pos (by linarith only [hρ_lt_R4, hs_out4, hs_pos,
        show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
      (by simp [w]; linarith only [hθ.1, Real.pi_pos])
      (by simp [w]; nlinarith only [hθ.2, hN1, Real.pi_pos])
    have hξ₁_dom : ξ₁ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < z.im ∧ z.im < th₁.α_hi} :=
      ⟨hξ₁_mem.1, hξ₁_mem.2.1, by linarith only [hξ₁_mem.2.2.1, Real.pi_pos], by linarith only [hξ₁_mem.2.2.2, Real.pi_pos]⟩
    have hgr1 := th₁.graph_h ξ₁ hξ₁_dom
    rw [hξ₁_eq, ← hq_eq] at hgr1
    have hp1_exp : p - y₁' = exp ξ₁ := by
      have h0 := congrFun hgr1 0; have h1 := congrFun hgr1 1
      apply Complex.ext <;> simpa [p, y₁', spatialGraphProjection, logarithmicGraph] using ‹_›
    have hp1_norm : ‖p - y₁'‖ = Real.exp ξ₁.re := by rw [hp1_exp, Complex.norm_exp]
    have hp1_lo : (25 / 24 : ℝ) * (s / 4) < ‖p - y₁'‖ := by
      rw [hp1_norm]
      calc (25 / 24 : ℝ) * (s / 4) = Real.exp (Real.log ((25 / 24 : ℝ) * (s / 4))) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ξ₁.re := Real.exp_lt_exp.mpr hξ₁_mem.1
    have hp1_pol : p - y₁' = (‖p - y₁'‖ : ℂ) * exp ((ξ₁.im : ℂ) * I) := by
      rw [hp1_norm, hp1_exp]; conv_lhs => rw [← Complex.re_add_im ξ₁]; rw [exp_add, ← Complex.ofReal_exp]
    have hp2_pos : 0 < ‖p - y₂'‖ := by linarith only [hp2_gt, hs'_pos]
    have hp2_hi : ‖p - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
      have hle : ‖p - y₂'‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) :=
        norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')
      linarith only [hle, hq_lt_Rout', B'.base.R_out_mem.2, hs'_out4, hs'_pos,
        show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
    have hp1_sum_hi : ‖y₂' - y₁'‖ + ‖p - y₂'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
      have hle : ‖p - y₂'‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) :=
        norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')
      linarith only [hd0_le_D, hle, hq_lt_Rout', hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
        show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    set e2 : ℂ := (p - y₂') / (‖p - y₂'‖ : ℂ)
    have he2 : ‖e2‖ = 1 := by
      dsimp only [e2]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le, div_self hp2_pos.ne']
    obtain ⟨φ₂, hφ₂_1, hφ₂_2, hφ₂_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2
    have hφ₂_in : φ₂ ∈ Icc (th₂.α_lo + 6 * Real.pi) (th₂.α_hi - 6 * Real.pi) :=
      ⟨hφ₂_1, by nlinarith only [hφ₂_2, th₂.span_eq, hN24, Real.pi_gt_three]⟩
    have hp2_pol : p - y₂' = (‖p - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
      rw [hφ₂_exp]; dsimp only [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
    set ξ₂ : ℂ := (Real.log ‖p - y₂'‖ : ℂ) + (φ₂ : ℂ) * I
    have hξ₂_dom : ξ₂ ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < z.im ∧ z.im < th₂.α_hi} :=
      ⟨by simp [ξ₂]; exact Real.log_lt_log (by positivity) (by linarith only [hp2_gt, hs'_pos]),
       by simp [ξ₂]; exact Real.log_lt_log hp2_pos hp2_hi,
       by simp [ξ₂]; linarith only [hφ₂_1, Real.pi_pos],
       by simp [ξ₂]; linarith only [hφ₂_in.2, Real.pi_pos]⟩
    have hw₂_in4 := th₂.w_map_inner4 ξ₂ hξ₂_dom
      (by simp [ξ₂]; linarith only [hφ₂_1, Real.pi_pos])
      (by simp [ξ₂]; linarith only [hφ₂_in.2, Real.pi_pos])
    have hgr2 := th₂.graph_h ξ₂ hξ₂_dom
    have hproj2 : spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g'.Ψ (th₂.w_map ξ₂))) := by
      have hexp2 : exp ξ₂ = p - y₂' := by
        dsimp only [ξ₂]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hp2_pos, ← hp2_pol]
      have h0 := congrFun hgr2 0; have h1 := congrFun hgr2 1
      apply Complex.ext
      · simp [spatialGraphProjection, p, y₂', logarithmicGraph, hexp2] at h0 ⊢; linarith only [h0]
      · simp [spatialGraphProjection, p, y₂', logarithmicGraph, hexp2] at h1 ⊢; linarith only [h1]
    have hbelow := thinSlab_below_graph_ambient_3s hp' hε_pos hε_milli hN hC₂ hscale' B'.sp
      (htilt_g'.trans (by norm_num)) (B'.SigmaMinus_eq ▸ hq_sm') (by linarith only [hq_gt', hs'_pos]) hw₂_in4 hproj2
    have hY2_g' : Y (g'.Ψ (th₂.w_map ξ₂)) 2 = Y y' 2 + th₂.u_h ξ₂ := by
      have h2 := congrFun hgr2 2; simp [logarithmicGraph] at h2; linarith only [h2]
    have hY2_q : Y q 2 = Y y 2 + th₁.u_h ((Real.log ‖p - y₁'‖ : ℂ) + (ξ₁.im : ℂ) * I) := by
      have hrew : (Real.log ‖p - y₁'‖ : ℂ) + (ξ₁.im : ℂ) * I = ξ₁ := by
        rw [hp1_norm, Real.log_exp]; exact Complex.re_add_im ξ₁
      rw [hrew]; have h2 := congrFun hgr1 2; simp [logarithmicGraph] at h2; linarith only [h2]
    have hord := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
      hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
      hp1_lo (by linarith only [hp2_gt, hs'_pos]) hp2_hi hp1_sum_hi hp1_pol hp2_pol
      ⟨hξ₁_mem.2.2.1, hξ₁_mem.2.2.2⟩ hφ₂_in
    linarith only [hbelow, hY2_g', hY2_q, hord]
  · -- Subcase A2: `‖p - y₂'‖ ≤ 2.5 * s'` → `Y q 2 < Y y' 2 - 2.86 * s'`; radial shift by `4 * s'`.
    push Not at hp2_gt
    have hYq_lt : Y q 2 < Y y' 2 - (286 / 100 : ℝ) * s' := by
      have hsq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 =
          ‖p - y₂'‖ ^ 2 + (Y q 2 - Y y' 2) ^ 2 :=
        thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q) (Q := Y y')
      have h38 : ((38 / 10 : ℝ) * s') ^ 2 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y')), hs'_pos]) hq_gt'
      have hp2_sq : ‖p - y₂'‖ ^ 2 ≤ ((25 / 10 : ℝ) * s') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2_gt 2
      have hdz_sq : ((286 / 100 : ℝ) * s') ^ 2 < (Y q 2 - Y y' 2) ^ 2 := by nlinarith only [hsq, h38, hp2_sq, hs'_pos]
      have hub : Y q 2 - Y y' 2 ≤ (176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p - y₂'‖ :=
        thinSlab_SigmaMinus_height_le_3s hp' hN hε_pos hε_le hC₂ hscale' hβ' B' hq_sm' (by linarith only [hq_gt', hs'_pos])
      have hub' : Y q 2 - Y y' 2 < (286 / 100 : ℝ) * s' := by linarith only [hub, hp2_gt, hs'_pos]
      nlinarith only [hdz_sq, hub', hs'_pos]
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
      (ρ := ρ) (δ := 4 * s') (θ := θ) (by linarith only [hρ_gt3, hs_pos]) (by positivity)
      (by linarith only [hρ_shift_hi, hs_out, hs_pos]) (by linarith only [hθ.1, Real.pi_pos])
      (by nlinarith only [hθ.2, hN1, Real.pi_pos])
    set w' : ℂ := (Real.log (ρ + 4 * s') : ℂ) + (θ : ℂ) * I
    set q' : M := g.Ψ w'
    set p' : ℂ := spatialGraphProjection 0 1 (Y q')
    rw [← hq_eq] at hdp_lo hdp_hi hdY2
    change (99 / 100 : ℝ) * (4 * s') ≤ ‖p' - p‖ at hdp_lo
    change ‖p' - p‖ ≤ (101 / 100 : ℝ) * (4 * s') at hdp_hi
    change |Y q' 2 - Y q 2| ≤ (1 / 1000 : ℝ) * (4 * s') at hdY2
    have hp'2_lo : (146 / 100 : ℝ) * s' ≤ ‖p' - y₂'‖ := by
      have htri := norm_sub_le (p' - p) (y₂' - p)
      rw [show (p' - p) - (y₂' - p) = p' - y₂' by ring, norm_sub_rev y₂' p] at htri
      have htri2 := norm_add_le (p' - y₂') (y₂' - p)
      rw [sub_add_sub_cancel, norm_sub_rev y₂' p] at htri2
      linarith only [htri2, hdp_lo, hp2_gt]
    have hp'2_hi : ‖p' - y₂'‖ ≤ (654 / 100 : ℝ) * s' := by
      have htri := norm_add_le (p' - p) (p - y₂')
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, hdp_hi, hp2_gt]
    obtain ⟨ξ₁', hξ₁'_mem, hξ₁'_eq⟩ := th₁.surj_inner2 w'
      (by simp [w']; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt3, hs_pos, hs'_pos]))
      (by simp [w']; exact Real.log_lt_log (by positivity) hρ_shift_hi)
      (by simp [w']; linarith only [hθ.1, Real.pi_pos])
      (by simp [w']; nlinarith only [hθ.2, hN1, Real.pi_pos])
    have hξ₁'_dom : ξ₁' ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < z.im ∧ z.im < th₁.α_hi} :=
      ⟨hξ₁'_mem.1, hξ₁'_mem.2.1, by linarith only [hξ₁'_mem.2.2.1, Real.pi_pos], by linarith only [hξ₁'_mem.2.2.2, Real.pi_pos]⟩
    have hgr1' := th₁.graph_h ξ₁' hξ₁'_dom
    rw [hξ₁'_eq] at hgr1'
    have hp'1_exp : p' - y₁' = exp ξ₁' := by
      have h0 := congrFun hgr1' 0; have h1 := congrFun hgr1' 1
      apply Complex.ext <;> simpa [p', q', y₁', spatialGraphProjection, logarithmicGraph] using ‹_›
    have hp'1_norm : ‖p' - y₁'‖ = Real.exp ξ₁'.re := by rw [hp'1_exp, Complex.norm_exp]
    have hp'1_lo : (25 / 24 : ℝ) * (s / 4) < ‖p' - y₁'‖ := by
      rw [hp'1_norm]
      calc (25 / 24 : ℝ) * (s / 4) = Real.exp (Real.log ((25 / 24 : ℝ) * (s / 4))) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ξ₁'.re := Real.exp_lt_exp.mpr hξ₁'_mem.1
    have hp'1_pol : p' - y₁' = (‖p' - y₁'‖ : ℂ) * exp ((ξ₁'.im : ℂ) * I) := by
      rw [hp'1_norm, hp'1_exp]; conv_lhs => rw [← Complex.re_add_im ξ₁']; rw [exp_add, ← Complex.ofReal_exp]
    have hp'2_pos : 0 < ‖p' - y₂'‖ := by linarith only [hp'2_lo, hs'_pos]
    set e2' : ℂ := (p' - y₂') / (‖p' - y₂'‖ : ℂ)
    have he2' : ‖e2'‖ = 1 := by
      dsimp only [e2']; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp'2_pos.le, div_self hp'2_pos.ne']
    obtain ⟨φ₂', hφ₂'_1, hφ₂'_2, hφ₂'_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2'
    have hφ₂'_in : φ₂' ∈ Icc (th₂.α_lo + 6 * Real.pi) (th₂.α_hi - 6 * Real.pi) :=
      ⟨hφ₂'_1, by nlinarith only [hφ₂'_2, th₂.span_eq, hN24, Real.pi_gt_three]⟩
    have hp'2_pol : p' - y₂' = (‖p' - y₂'‖ : ℂ) * exp ((φ₂' : ℂ) * I) := by
      rw [hφ₂'_exp]; dsimp only [e2']; field_simp [Complex.ofReal_ne_zero.mpr hp'2_pos.ne']
    have hp'2_lt_R2' : ‖p' - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
      linarith only [hp'2_hi, hs'_out, hs'_pos]
    have hp'1_sum_hi : ‖y₂' - y₁'‖ + ‖p' - y₂'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
      have h654_lt : (654 / 100 : ℝ) * s' < B'.base.R_out := by
        linarith only [B'.base.R_out_mem.1, hs'_out4, hs'_pos]
      linarith only [hd0_le_D, hp'2_hi, h654_lt, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
        show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hord' := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
      hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
      hp'1_lo (by linarith only [hp'2_lo, hs'_pos]) hp'2_lt_R2' hp'1_sum_hi hp'1_pol hp'2_pol
      ⟨hξ₁'_mem.2.2.1, hξ₁'_mem.2.2.2⟩ hφ₂'_in
    have hY2_q' : Y q' 2 = Y y 2 + th₁.u_h ((Real.log ‖p' - y₁'‖ : ℂ) + (ξ₁'.im : ℂ) * I) := by
      have hrew : (Real.log ‖p' - y₁'‖ : ℂ) + (ξ₁'.im : ℂ) * I = ξ₁' := by
        rw [hp'1_norm, Real.log_exp]; exact Complex.re_add_im ξ₁'
      rw [hrew]; have h2 := congrFun hgr1' 2; simp [logarithmicGraph] at h2; linarith only [h2]
    set ξ₂' : ℂ := (Real.log ‖p' - y₂'‖ : ℂ) + (φ₂' : ℂ) * I
    have hξ₂'_dom : ξ₂' ∈ {z : ℂ | Real.log ((25 / 24 : ℝ) * (s' / 4)) < z.re ∧
        z.re < Real.log ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) ∧ th₂.α_lo < z.im ∧ z.im < th₂.α_hi} :=
      ⟨by simp [ξ₂']; exact Real.log_lt_log (by positivity) (by linarith only [hp'2_lo, hs'_pos]),
       by simp [ξ₂']; exact Real.log_lt_log hp'2_pos hp'2_lt_R2',
       by simp [ξ₂']; linarith only [hφ₂'_1, Real.pi_pos],
       by simp [ξ₂']; linarith only [hφ₂'_in.2, Real.pi_pos]⟩
    have hu2_bd := th_u_h_abs_le_a1 hp' hN hε_pos hε_le hC₂ hscale' hβ' B' th₂ hξ₂'_dom
    have hre2' : Real.exp ξ₂'.re = ‖p' - y₂'‖ := by simp [ξ₂', Real.exp_log hp'2_pos]
    rw [hre2'] at hu2_bd
    have hlow_u2 : -(180 / 100 : ℝ) * s' ≤ th₂.u_h ξ₂' := by linarith only [(abs_le.mp hu2_bd).1, hp'2_hi, hs'_pos]
    linarith only [hYq_lt, (abs_le.mp hdY2).2, hY2_q', hord', hlow_u2, hs'_pos]


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_big_kill_type1
