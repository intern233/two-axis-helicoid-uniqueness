import TwoAxisHelicoid.ThinSlabPropII13NestingAux
import TwoAxisHelicoid.ThinSlabPropII13StepOrder

/-!
# Thin-slab CM IV Prop II.1.3 nesting: Big-Overlap Case A Type III (`NestingBigA3`)

Kills Type III (`q ∈ closure B'.oh.SigmaMinus ∩ closure B_opp`, where `B_opp` is the side of `B`
opposite to `B.oh.SigmaMinus`) at any point with `(38 / 10) * s' < dist (Y q) (Y y')` and
`4 * s ≤ dist (Y q) (Y y)` in both Near and Far Big-Overlap regimes.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem th_u_h_abs_le_a3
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
    rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw_dom.1
  have hρ_hi : Real.exp w.re < R_loc / (2 * C₂) := by
    rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw_dom.2.1
  have hu_norm : |B.ds.u_norm w| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp w.re - s| := by
    have h1 := htight.1 (Real.exp w.re) ⟨hρ_lo, hρ_hi⟩ w.im ⟨hw_dom.2.2.1, hw_dom.2.2.2⟩
    rwa [Real.log_exp, Complex.re_add_im] at h1
  have hgu_eq : |g.u w| = |B.ds.u_norm w| := by
    rcases B.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
    · rw [hu]
    · rw [hu]; dsimp only; rw [abs_neg]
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
    have hdot := (g.mg.orthogonal (Y (g.Ψ w) - Y y) ![0, 0, 1]).symm
    rw [g.mg.graph w hw_dom] at hdot
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_add, mul_one] at hdot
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
        have := Complex.sq_norm (exp w); rw [Complex.norm_exp, Complex.normSq_apply] at this; linarith only [this]
      rw [he2] at h2
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at h3
      nlinarith only [h3, htilt_g, Real.exp_pos w.re]
    change |Y (g.Ψ w) 2 - Y y 2| ≤ _
    rw [show Y (g.Ψ w) 2 - Y y 2 = (Y (g.Ψ w) - Y y) 2 from rfl, hdot]
    have htr := abs_add_le ((exp w).re * g.T ![0, 0, 1] 0 + (exp w).im * g.T ![0, 0, 1] 1) (g.u w * g.T ![0, 0, 1] 2)
    have ht2 : |g.u w * g.T ![0, 0, 1] 2| ≤ |g.u w| := by
      rw [abs_mul]; nlinarith only [ha2, abs_nonneg (g.u w), abs_nonneg (g.T ![0, 0, 1] 2)]
    linarith only [htr, hcs, ht2]
  linarith only [htri, hgu_eq, hu_norm, habs_sub, hρ_le, Real.exp_pos ξ.re, hs_pos]

/-- Limit version of `thinSlab_below_graph_ambient_3s` for `q ∈ closure B.oh.SigmaMinus`. -/
private theorem closure_SigmaMinus_le_th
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
    {q : M} (hq_cl : q ∈ closure B.oh.SigmaMinus)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {φ : ℝ} (hφ1 : th.α_lo + 6 * Real.pi ≤ φ) (hφ2 : φ ≤ th.α_hi - 6 * Real.pi)
    (hp_lo : (25 / 24 : ℝ) * (s / 4) < ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖)
    (hp_hi : ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)))
    (hp_pol : spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y) =
      (‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * exp ((φ : ℂ) * I)) :
    Y q 2 ≤ Y y 2 + th.u_h ((Real.log ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ : ℂ) + (φ : ℂ) * I) := by
  have hs_pos : 0 < s := hp.s_pos
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  let instFC : FirstCountableTopology M := d.closedEmbedding.isEmbedding.firstCountableTopology
  obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp hq_cl
  set y' : ℂ := spatialGraphProjection 0 1 (Y y)
  set U : Set ℂ := thinSlabHalfAnnulus y' ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) φ
  set L : ℂ → ℂ := thinSlabHalfLog y' φ
  obtain ⟨hL_mem, _, hf_sm, hY_eq⟩ := thinSlab_tight_horiz_sheet_on_halfplane th (by positivity)
    (θ_mid := φ) (by linarith only [hφ1, Real.pi_pos]) (by linarith only [hφ2, Real.pi_pos])
  have hU_open : IsOpen U := isOpen_thinSlabHalfAnnulus _ _ _ _
  have hp_pos : 0 < ‖spatialGraphProjection 0 1 (Y q) - y'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s / 4)).trans hp_lo
  have hq_inU : spatialGraphProjection 0 1 (Y q) ∈ U := by
    refine ⟨?_, hp_lo, hp_hi⟩
    rw [hp_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]; simp [hp_pos]
  have hπ_tend : Tendsto (fun n => spatialGraphProjection 0 1 (Y (q_seq n))) atTop
      (𝓝 (spatialGraphProjection 0 1 (Y q))) :=
    ((spatialGraphProjection 0 1).continuous.comp d.closedEmbedding.continuous).continuousAt.tendsto.comp hq_tend
  have hdist_tend : Tendsto (fun n => dist (coordinateToEuclidean (Y (q_seq n))) (coordinateToEuclidean (Y y)))
      atTop (𝓝 (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))) :=
    ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousAt.tendsto.comp hq_tend
  have hev_le : ∀ᶠ n in atTop, Y (q_seq n) 2 ≤ Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))) := by
    filter_upwards [hπ_tend.eventually (hU_open.mem_nhds hq_inU),
      hdist_tend.eventually (Ioi_mem_nhds hq_gt)] with n hnU hnd
    have hLn_mem := hL_mem _ hnU
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hnU.1))
    have him_L : (L (spatialGraphProjection 0 1 (Y (q_seq n)))).im =
        Complex.arg ((spatialGraphProjection 0 1 (Y (q_seq n)) - y') * exp (-((φ : ℂ) * I))) + φ := by
      simp only [L, thinSlabHalfLog, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    have hwn_in4 := th.w_map_inner4 _ hLn_mem
      (by rw [him_L]; linarith only [harg.1, hφ1, Real.pi_pos])
      (by rw [him_L]; linarith only [harg.2, hφ2, Real.pi_pos])
    have hYeq_n := hY_eq _ hnU
    have hproj_n : spatialGraphProjection 0 1 (Y (q_seq n)) =
        spatialGraphProjection 0 1 (Y (g.Ψ (th.w_map (L (spatialGraphProjection 0 1 (Y (q_seq n))))))) := by
      change _ = spatialGraphProjection 0 1 (Y ((g.Ψ ∘ th.w_map) (L (spatialGraphProjection 0 1 (Y (q_seq n))))))
      rw [hYeq_n]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
    have hlt := thinSlab_below_graph_ambient_3s hp hε_pos hε_milli hN hC₂ hscale B.sp
      (htilt_g.trans (by norm_num)) (B.SigmaMinus_eq ▸ hq_mem n) hnd hwn_in4 hproj_n
    have hY2_eq : Y (g.Ψ (th.w_map (L (spatialGraphProjection 0 1 (Y (q_seq n)))))) 2 =
        Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))) := by
      change Y ((g.Ψ ∘ th.w_map) (L (spatialGraphProjection 0 1 (Y (q_seq n))))) 2 = _
      rw [hYeq_n]; dsimp only [L, y']; simp [euclideanGraph]
    linarith only [hlt, hY2_eq]
  have hlim_l : Tendsto (fun n => Y (q_seq n) 2) atTop (𝓝 (Y q 2)) :=
    ((continuous_apply (2 : Fin 3)).comp d.closedEmbedding.continuous).continuousAt.tendsto.comp hq_tend
  have hlim_r : Tendsto (fun n => Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))))
      atTop (𝓝 (Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y q))))) :=
    (hf_sm _ hq_inU).continuousAt.tendsto.comp hπ_tend
  have hle := le_of_tendsto_of_tendsto hlim_l hlim_r hev_le
  have hLq : L (spatialGraphProjection 0 1 (Y q)) =
      (Real.log ‖spatialGraphProjection 0 1 (Y q) - y'‖ : ℂ) + (φ : ℂ) * I := by
    dsimp only [L, thinSlabHalfLog]
    conv_lhs => rw [hp_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [Complex.ofReal_log hp_pos.le]
  rwa [hLq] at hle

/-- Limit version of `thinSlab_above_graph_ambient_3s` for `q ∈ closure B_opp`. -/
private theorem closure_opp_ge_th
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
    {q : M} (hq_cl : q ∈ closure (if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low))
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {φ : ℝ} (hφ1 : th.α_lo + 6 * Real.pi ≤ φ) (hφ2 : φ ≤ th.α_hi - 6 * Real.pi)
    (hp_lo : (25 / 24 : ℝ) * (s / 4) < ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖)
    (hp_hi : ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)))
    (hp_pol : spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y) =
      (‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * exp ((φ : ℂ) * I)) :
    Y y 2 + th.u_h ((Real.log ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ : ℂ) + (φ : ℂ) * I) ≤ Y q 2 := by
  have hs_pos : 0 < s := hp.s_pos
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  let instFC : FirstCountableTopology M := d.closedEmbedding.isEmbedding.firstCountableTopology
  obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp hq_cl
  set y' : ℂ := spatialGraphProjection 0 1 (Y y)
  set U : Set ℂ := thinSlabHalfAnnulus y' ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) φ
  set L : ℂ → ℂ := thinSlabHalfLog y' φ
  obtain ⟨hL_mem, _, hf_sm, hY_eq⟩ := thinSlab_tight_horiz_sheet_on_halfplane th (by positivity)
    (θ_mid := φ) (by linarith only [hφ1, Real.pi_pos]) (by linarith only [hφ2, Real.pi_pos])
  have hU_open : IsOpen U := isOpen_thinSlabHalfAnnulus _ _ _ _
  have hp_pos : 0 < ‖spatialGraphProjection 0 1 (Y q) - y'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s / 4)).trans hp_lo
  have hq_inU : spatialGraphProjection 0 1 (Y q) ∈ U := by
    refine ⟨?_, hp_lo, hp_hi⟩
    rw [hp_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]; simp [hp_pos]
  have hπ_tend : Tendsto (fun n => spatialGraphProjection 0 1 (Y (q_seq n))) atTop
      (𝓝 (spatialGraphProjection 0 1 (Y q))) :=
    ((spatialGraphProjection 0 1).continuous.comp d.closedEmbedding.continuous).continuousAt.tendsto.comp hq_tend
  have hdist_tend : Tendsto (fun n => dist (coordinateToEuclidean (Y (q_seq n))) (coordinateToEuclidean (Y y)))
      atTop (𝓝 (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))) :=
    ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousAt.tendsto.comp hq_tend
  have hev_ge : ∀ᶠ n in atTop, Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))) ≤ Y (q_seq n) 2 := by
    filter_upwards [hπ_tend.eventually (hU_open.mem_nhds hq_inU),
      hdist_tend.eventually (Ioi_mem_nhds hq_gt)] with n hnU hnd
    have hLn_mem := hL_mem _ hnU
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hnU.1))
    have him_L : (L (spatialGraphProjection 0 1 (Y (q_seq n)))).im =
        Complex.arg ((spatialGraphProjection 0 1 (Y (q_seq n)) - y') * exp (-((φ : ℂ) * I))) + φ := by
      simp only [L, thinSlabHalfLog, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    have hwn_in4 := th.w_map_inner4 _ hLn_mem
      (by rw [him_L]; linarith only [harg.1, hφ1, Real.pi_pos])
      (by rw [him_L]; linarith only [harg.2, hφ2, Real.pi_pos])
    have hYeq_n := hY_eq _ hnU
    have hproj_n : spatialGraphProjection 0 1 (Y (q_seq n)) =
        spatialGraphProjection 0 1 (Y (g.Ψ (th.w_map (L (spatialGraphProjection 0 1 (Y (q_seq n))))))) := by
      change _ = spatialGraphProjection 0 1 (Y ((g.Ψ ∘ th.w_map) (L (spatialGraphProjection 0 1 (Y (q_seq n))))))
      rw [hYeq_n]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
    have hgt := thinSlab_above_graph_ambient_3s hp hε_pos hε_milli hN hC₂ hscale B.sp
      (htilt_g.trans (by norm_num)) (hq_mem n) hnd hwn_in4 hproj_n
    have hY2_eq : Y (g.Ψ (th.w_map (L (spatialGraphProjection 0 1 (Y (q_seq n)))))) 2 =
        Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))) := by
      change Y ((g.Ψ ∘ th.w_map) (L (spatialGraphProjection 0 1 (Y (q_seq n))))) 2 = _
      rw [hYeq_n]; dsimp only [L, y']; simp [euclideanGraph]
    linarith only [hgt, hY2_eq]
  have hlim_l : Tendsto (fun n => Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y (q_seq n)))))
      atTop (𝓝 (Y y 2 + th.u_h (L (spatialGraphProjection 0 1 (Y q))))) :=
    (hf_sm _ hq_inU).continuousAt.tendsto.comp hπ_tend
  have hlim_r : Tendsto (fun n => Y (q_seq n) 2) atTop (𝓝 (Y q 2)) :=
    ((continuous_apply (2 : Fin 3)).comp d.closedEmbedding.continuous).continuousAt.tendsto.comp hq_tend
  have hle := le_of_tendsto_of_tendsto hlim_l hlim_r hev_ge
  have hLq : L (spatialGraphProjection 0 1 (Y q)) =
      (Real.log ‖spatialGraphProjection 0 1 (Y q) - y'‖ : ℂ) + (φ : ℂ) * I := by
    dsimp only [L, thinSlabHalfLog]
    conv_lhs => rw [hp_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [Complex.ofReal_log hp_pos.le]
  rwa [hLq] at hle

theorem thinSlab_nested_big_kill_type3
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
    {q : M} (hq_cl' : q ∈ closure B'.oh.SigmaMinus)
    (hq_cl_opp : q ∈ closure (if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low))
    (hq_gt' : (38 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')))
    (hq_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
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
  have ⟨hrad_lt, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  have hq_clD' : q ∈ closure B'.base.D := by
    refine closure_mono (fun m hm => ?_) hq_cl'
    rw [B'.SigmaMinus_eq] at hm
    split_ifs at hm with h
    · exact B'.sp.W_low_sub_D (B'.sp.U_low_eq ▸ hm).1
    · exact B'.sp.W_high_sub_D (B'.sp.U_high_eq ▸ hm).1
  have hq_le_Rout' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ≤ B'.base.R_out :=
    closure_minimal (fun m hm => (mem_ball.mp (B'.base.D_maps hm)).le)
      (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hq_clD'
  have hq_lt_Rout : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
    mem_ball.mp (B.base.D_maps (hclD'_sub_D hq_clD'))
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  set p : ℂ := spatialGraphProjection 0 1 (Y q)
  have hd0_le_D : ‖y₂' - y₁'‖ ≤ D := norm_spatialGraphProjection_sub_le_dist (Y y') (Y y)
  have hp2_le_R : ‖p - y₂'‖ ≤ B'.base.R_out := (norm_spatialGraphProjection_sub_le_dist (Y q) (Y y')).trans hq_le_Rout'
  have hp1_le_R : ‖p - y₁'‖ < B.base.R_out := (norm_spatialGraphProjection_sub_le_dist (Y q) (Y y)).trans_lt hq_lt_Rout
  -- Closure height bounds at `q`.
  let instFC : FirstCountableTopology M := d.closedEmbedding.isEmbedding.firstCountableTopology
  have hYq_ub' : Y q 2 - Y y' 2 ≤ (176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p - y₂'‖ := by
    obtain ⟨qn, hqn_m, hqn_t⟩ := mem_closure_iff_seq_limit.mp hq_cl'
    have hdt : Tendsto (fun n => dist (coordinateToEuclidean (Y (qn n))) (coordinateToEuclidean (Y y'))) atTop
        (𝓝 (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')))) :=
      ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousAt.tendsto.comp hqn_t
    have hev : ∀ᶠ n in atTop, Y (qn n) 2 - Y y' 2 ≤ (176 / 100 : ℝ) * s' +
        (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y (qn n)) - y₂'‖ := by
      filter_upwards [hdt.eventually (Ioi_mem_nhds (by linarith only [hq_gt', hs'_pos] : 3 * s' < _))] with n hnd
      exact thinSlab_SigmaMinus_height_le_3s hp' hN hε_pos hε_le hC₂ hscale' hβ' B' (hqn_m n) hnd
    have htl : Tendsto (fun n => Y (qn n) 2 - Y y' 2) atTop (𝓝 (Y q 2 - Y y' 2)) :=
      (((continuous_apply (2 : Fin 3)).comp d.closedEmbedding.continuous).sub continuous_const).continuousAt.tendsto.comp hqn_t
    have htr : Tendsto (fun n => (176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y (qn n)) - y₂'‖)
        atTop (𝓝 ((176 / 100 : ℝ) * s' + (2 / 1000 : ℝ) * ‖p - y₂'‖)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp
        ((((spatialGraphProjection 0 1).continuous.comp d.closedEmbedding.continuous).sub continuous_const).continuousAt.tendsto.comp hqn_t)))
    exact le_of_tendsto_of_tendsto htl htr hev
  have hYq_lb : -((176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * ‖p - y₁'‖) ≤ Y q 2 - Y y 2 := by
    obtain ⟨qn, hqn_m, hqn_t⟩ := mem_closure_iff_seq_limit.mp hq_cl_opp
    have hdt : Tendsto (fun n => dist (coordinateToEuclidean (Y (qn n))) (coordinateToEuclidean (Y y))) atTop
        (𝓝 (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))) :=
      ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousAt.tendsto.comp hqn_t
    have hev : ∀ᶠ n in atTop, -((176 / 100 : ℝ) * s +
        (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y (qn n)) - y₁'‖) ≤ Y (qn n) 2 - Y y 2 := by
      filter_upwards [hdt.eventually (Ioi_mem_nhds (by linarith only [hq_ge4, hs_pos] : 3 * s < _))] with n hnd
      exact thinSlab_opposite_height_ge_3s hp hN hε_pos hε_le hC₂ hscale hβ B (hqn_m n) hnd
    have htl : Tendsto (fun n => -((176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y (qn n)) - y₁'‖))
        atTop (𝓝 (-((176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * ‖p - y₁'‖))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp
        ((((spatialGraphProjection 0 1).continuous.comp d.closedEmbedding.continuous).sub continuous_const).continuousAt.tendsto.comp hqn_t)))).neg
    have htr : Tendsto (fun n => Y (qn n) 2 - Y y 2) atTop (𝓝 (Y q 2 - Y y 2)) :=
      (((continuous_apply (2 : Fin 3)).comp d.closedEmbedding.continuous).sub continuous_const).continuousAt.tendsto.comp hqn_t
    exact le_of_tendsto_of_tendsto htl htr hev
  -- Split into the 3 subcases on `‖p - y₁'‖` and `‖p - y₂'‖`!
  by_cases hp1_gt : (25 / 24 : ℝ) * (s / 4) < ‖p - y₁'‖
  · by_cases hp2_gt : (25 / 10 : ℝ) * s' < ‖p - y₂'‖
    · -- Subcase 1: both horizontal radii large → direct contradiction from `th₂ < th₁`!
      have hp1_pos : 0 < ‖p - y₁'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s / 4)).trans hp1_gt
      have hp2_pos : 0 < ‖p - y₂'‖ := by linarith only [hp2_gt, hs'_pos]
      set e1 : ℂ := (p - y₁') / (‖p - y₁'‖ : ℂ)
      set e2 : ℂ := (p - y₂') / (‖p - y₂'‖ : ℂ)
      have he1 : ‖e1‖ = 1 := by dsimp [e1]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp1_pos.le, div_self hp1_pos.ne']
      have he2 : ‖e2‖ = 1 := by dsimp [e2]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le, div_self hp2_pos.ne']
      obtain ⟨φ₁, hφ₁_1, hφ₁_2, hφ₁_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 6 * Real.pi) he1
      obtain ⟨φ₂, hφ₂_1, hφ₂_2, hφ₂_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2
      have hφ₁_hi : φ₁ ≤ th₁.α_hi - 6 * Real.pi := by nlinarith only [hφ₁_2, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hφ₂_hi : φ₂ ≤ th₂.α_hi - 6 * Real.pi := by nlinarith only [hφ₂_2, th₂.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hp1_pol : p - y₁' = (‖p - y₁'‖ : ℂ) * exp ((φ₁ : ℂ) * I) := by
        rw [hφ₁_exp]; dsimp [e1]; field_simp [Complex.ofReal_ne_zero.mpr hp1_pos.ne']
      have hp2_pol : p - y₂' = (‖p - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
        rw [hφ₂_exp]; dsimp [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
      have hp1_hi : ‖p - y₁'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
        linarith only [hp1_le_R, B.base.R_out_mem.2, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
      have hp2_hi : ‖p - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
        linarith only [hp2_le_R, B'.base.R_out_mem.2, hs'_out4, hs'_pos,
          show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
      have hsum_hi : ‖y₂' - y₁'‖ + ‖p - y₂'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
        linarith only [hd0_le_D, hp2_le_R, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
      have hle2 := closure_SigmaMinus_le_th hp' hN hε_pos hε_le hC₂ hscale' hβ' B' th₂ hq_cl'
        (by linarith only [hq_gt', hs'_pos]) hφ₂_1 hφ₂_hi (by linarith only [hp2_gt, hs'_pos]) hp2_hi hp2_pol
      have hge1 := closure_opp_ge_th hp hN hε_pos hε_le hC₂ hscale hβ B th₁ hq_cl_opp
        (by linarith only [hq_ge4, hs_pos]) hφ₁_1 hφ₁_hi hp1_gt hp1_hi hp1_pol
      have hord := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
        hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
        hp1_gt (by linarith only [hp2_gt, hs'_pos]) hp2_hi hsum_hi hp1_pol hp2_pol
        ⟨by linarith only [hφ₁_1, Real.pi_pos], by linarith only [hφ₁_hi, Real.pi_pos]⟩ ⟨hφ₂_1, hφ₂_hi⟩
      linarith only [hle2, hge1, hord]
    · -- Subcase 3: `‖p - y₂'‖ ≤ 2.5 * s'` and `(25/24) * (s/4) < ‖p - y₁'‖`: shift `p` outward along `p - y₁'` by `4 * s'`.
      push Not at hp2_gt
      have hYq_lt : Y q 2 < Y y' 2 - (286 / 100 : ℝ) * s' := by
        have hsq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 =
            ‖p - y₂'‖ ^ 2 + (Y q 2 - Y y' 2) ^ 2 :=
          thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q) (Q := Y y')
        have h38 : ((38 / 10 : ℝ) * s') ^ 2 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y')), hs'_pos]) hq_gt'
        have hp2_sq : ‖p - y₂'‖ ^ 2 ≤ ((25 / 10 : ℝ) * s') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2_gt 2
        have hdz_sq : ((286 / 100 : ℝ) * s') ^ 2 < (Y q 2 - Y y' 2) ^ 2 := by nlinarith only [hsq, h38, hp2_sq, hs'_pos]
        have hub' : Y q 2 - Y y' 2 < (286 / 100 : ℝ) * s' := by linarith only [hYq_ub', hp2_gt, hs'_pos]
        nlinarith only [hdz_sq, hub', hs'_pos]
      have hp1_pos : 0 < ‖p - y₁'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s / 4)).trans hp1_gt
      set e1 : ℂ := (p - y₁') / (‖p - y₁'‖ : ℂ)
      have he1 : ‖e1‖ = 1 := by dsimp [e1]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp1_pos.le, div_self hp1_pos.ne']
      obtain ⟨φ₁, hφ₁_1, hφ₁_2, hφ₁_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 6 * Real.pi) he1
      have hφ₁_hi : φ₁ ≤ th₁.α_hi - 6 * Real.pi := by nlinarith only [hφ₁_2, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hp1_pol : p - y₁' = (‖p - y₁'‖ : ℂ) * exp ((φ₁ : ℂ) * I) := by
        rw [hφ₁_exp]; dsimp [e1]; field_simp [Complex.ofReal_ne_zero.mpr hp1_pos.ne']
      set p_sh : ℂ := p + ((4 * s' : ℝ) : ℂ) * e1
      have hp_sh_sub1 : p_sh - y₁' = ((‖p - y₁'‖ + 4 * s' : ℝ) : ℂ) * e1 := by
        dsimp only [p_sh]; push_cast
        have h1 : p - y₁' = (‖p - y₁'‖ : ℂ) * e1 := by dsimp [e1]; field_simp [Complex.ofReal_ne_zero.mpr hp1_pos.ne']
        linear_combination h1
      have hp_sh_norm1 : ‖p_sh - y₁'‖ = ‖p - y₁'‖ + 4 * s' := by
        rw [hp_sh_sub1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he1, mul_one]
      have hp_sh_norm2_lo : (15 / 10 : ℝ) * s' ≤ ‖p_sh - y₂'‖ := by
        have htri := norm_add_le (p_sh - y₂') (y₂' - p)
        rw [sub_add_sub_cancel, norm_sub_rev y₂' p] at htri
        have hd_sh : ‖p_sh - p‖ = 4 * s' := by
          dsimp [p_sh]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he1, mul_one]
        linarith only [htri, hd_sh, hp2_gt]
      have hp_sh_norm2_hi : ‖p_sh - y₂'‖ ≤ (65 / 10 : ℝ) * s' := by
        have htri := norm_add_le (p_sh - p) (p - y₂')
        rw [sub_add_sub_cancel] at htri
        have hd_sh : ‖p_sh - p‖ = 4 * s' := by
          dsimp [p_sh]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he1, mul_one]
        linarith only [htri, hd_sh, hp2_gt]
      have h65_lt : (65 / 10 : ℝ) * s' < B'.base.R_out := by linarith only [B'.base.R_out_mem.1, hs'_out4, hs'_pos]
      have hp_sh_hi1 : ‖p_sh - y₁'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
        have h1 : ‖p - y₁'‖ ≤ D + (25 / 10 : ℝ) * s' := by
          have htri := norm_add_le (p - y₂') (y₂' - y₁')
          rw [sub_add_sub_cancel] at htri; linarith only [htri, hp2_gt, hd0_le_D]
        linarith only [hp_sh_norm1, h1, h65_lt, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
      have hseg1 : ∀ t ∈ Icc (0 : ℝ) 1, p + (t : ℂ) * (p_sh - p) ∈
          thinSlabHalfAnnulus y₁' ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) φ₁ := by
        intro t ht
        have hsub : (p + (t : ℂ) * (p_sh - p)) - y₁' = ((‖p - y₁'‖ + t * (4 * s') : ℝ) : ℂ) * e1 := by
          dsimp only [p_sh]; push_cast
          have h1 : p - y₁' = (‖p - y₁'‖ : ℂ) * e1 := by dsimp [e1]; field_simp [Complex.ofReal_ne_zero.mpr hp1_pos.ne']
          linear_combination h1
        have hrad_t : 0 < ‖p - y₁'‖ + t * (4 * s') := by nlinarith only [hp1_pos, ht.1, hs'_pos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hsub, ← hφ₁_exp, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]; simp [hrad_t]
        · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_t.le, he1, mul_one]
          nlinarith only [hp1_gt, ht.1, hs'_pos]
        · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_t.le, he1, mul_one]
          nlinarith only [hp_sh_norm1, hp_sh_hi1, ht.2, hs'_pos]
      have hlip1 := thinSlab_tight_u_h_lipschitz_segment hp hN hε_pos hε_le hC₂ hscale hβ th₁
        (by linarith only [hφ₁_1, Real.pi_pos]) (by linarith only [hφ₁_hi, Real.pi_pos]) hseg1
      have hdp_sh : ‖p_sh - p‖ = 4 * s' := by
        dsimp [p_sh]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he1, mul_one]
      rw [hdp_sh] at hlip1
      have hL1_p : thinSlabHalfLog y₁' φ₁ p = (Real.log ‖p - y₁'‖ : ℂ) + (φ₁ : ℂ) * I := by
        dsimp only [thinSlabHalfLog]
        conv_lhs => rw [hp1_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        rw [Complex.ofReal_log hp1_pos.le]
      have hL1_psh : thinSlabHalfLog y₁' φ₁ p_sh = (Real.log ‖p_sh - y₁'‖ : ℂ) + (φ₁ : ℂ) * I := by
        dsimp only [thinSlabHalfLog]
        conv_lhs => rw [hp_sh_sub1, ← hp_sh_norm1, ← hφ₁_exp, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        rw [Complex.ofReal_log (by linarith only [hp_sh_norm1, hp1_pos, hs'_pos])]
      rw [hL1_p, hL1_psh] at hlip1
      have hge1 := closure_opp_ge_th hp hN hε_pos hε_le hC₂ hscale hβ B th₁ hq_cl_opp
        (by linarith only [hq_ge4, hs_pos]) hφ₁_1 hφ₁_hi hp1_gt (by linarith only [hp_sh_norm1, hp_sh_hi1, hs'_pos]) hp1_pol
      have hp_sh_pos2 : 0 < ‖p_sh - y₂'‖ := by linarith only [hp_sh_norm2_lo, hs'_pos]
      set e2' : ℂ := (p_sh - y₂') / (‖p_sh - y₂'‖ : ℂ)
      have he2' : ‖e2'‖ = 1 := by dsimp [e2']; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp_sh_pos2.le, div_self hp_sh_pos2.ne']
      obtain ⟨φ₂', hφ₂'_1, hφ₂'_2, hφ₂'_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2'
      have hφ₂'_hi : φ₂' ≤ th₂.α_hi - 6 * Real.pi := by nlinarith only [hφ₂'_2, th₂.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hp_sh_pol2 : p_sh - y₂' = (‖p_sh - y₂'‖ : ℂ) * exp ((φ₂' : ℂ) * I) := by
        rw [hφ₂'_exp]; dsimp [e2']; field_simp [Complex.ofReal_ne_zero.mpr hp_sh_pos2.ne']
      have hp_sh_pol1 : p_sh - y₁' = (‖p_sh - y₁'‖ : ℂ) * exp ((φ₁ : ℂ) * I) := by
        rw [hp_sh_norm1, hφ₁_exp]; exact hp_sh_sub1
      have hord := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
        hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
        (by linarith only [hp_sh_norm1, hp1_gt, hs'_pos]) (by linarith only [hp_sh_norm2_lo, hs'_pos])
        (by linarith only [hp_sh_norm2_hi, hs'_out, hs'_pos])
        (by linarith only [hd0_le_D, hp_sh_norm2_hi, h65_lt, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])
        hp_sh_pol1 hp_sh_pol2
        ⟨by linarith only [hφ₁_1, Real.pi_pos], by linarith only [hφ₁_hi, Real.pi_pos]⟩ ⟨hφ₂'_1, hφ₂'_hi⟩
      set ξ₂' : ℂ := (Real.log ‖p_sh - y₂'‖ : ℂ) + (φ₂' : ℂ) * I
      have hu2_bd := th_u_h_abs_le_a3 hp' hN hε_pos hε_le hC₂ hscale' hβ' B' th₂
        (ξ := ξ₂') ⟨by simp [ξ₂']; exact Real.log_lt_log (by positivity) (by linarith only [hp_sh_norm2_lo, hs'_pos]),
          by simp [ξ₂']; exact Real.log_lt_log hp_sh_pos2 (by linarith only [hp_sh_norm2_hi, hs'_out, hs'_pos]),
          by simp [ξ₂']; linarith only [hφ₂'_1, Real.pi_pos],
          by simp [ξ₂']; linarith only [hφ₂'_hi, Real.pi_pos]⟩
      have hre2' : Real.exp ξ₂'.re = ‖p_sh - y₂'‖ := by simp [ξ₂', Real.exp_log hp_sh_pos2]
      rw [hre2'] at hu2_bd
      linarith only [hYq_lt, hge1, (abs_le.mp hlip1).2, hord, (abs_le.mp hu2_bd).1, hp_sh_norm2_hi, hs'_pos]
  · -- Subcase 2: `‖p - y₁'‖ ≤ (25/24) * (s/4) < s` → `Y q 2 - Y y 2 > +3.8 * s`.
    push Not at hp1_gt
    have hp1_lt_s : ‖p - y₁'‖ < s := by linarith only [hp1_gt, hs_pos]
    have hYq_gt_38s : (38 / 10 : ℝ) * s < Y q 2 - Y y 2 := by
      have hsq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 =
          ‖p - y₁'‖ ^ 2 + (Y q 2 - Y y 2) ^ 2 :=
        thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q) (Q := Y y)
      have h4sq : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_ge4 2
      have hp1_sq : ‖p - y₁'‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1_lt_s.le 2
      have hdz_sq : ((38 / 10 : ℝ) * s) ^ 2 < (Y q 2 - Y y 2) ^ 2 := by nlinarith only [hsq, h4sq, hp1_sq, hs_pos]
      have hlb' : -((38 / 10 : ℝ) * s) < Y q 2 - Y y 2 := by linarith only [hYq_lb, hp1_lt_s, hs_pos]
      nlinarith only [hdz_sq, hlb', hs_pos]
    by_cases hp2_le10 : ‖p - y₂'‖ ≤ 10 * s
    · -- Subcase 2a: `‖p - y₂'‖ ≤ 10 * s` ⇒ `‖y₂' - y₁'‖ < 11 * s`; direct height comparison!
      have hd0_lt11 : ‖y₂' - y₁'‖ < 11 * s := by
        have htri := norm_add_le (y₂' - p) (p - y₁')
        rw [sub_add_sub_cancel, norm_sub_rev y₂' p] at htri; linarith only [htri, hp2_le10, hp1_lt_s]
      by_cases hD_le3 : D ≤ 3 * s
      · have hs'_le : 32 * s' ≤ s := by
          rcases hregime with ⟨-, -, h32, -⟩ | ⟨hfar, -, -⟩
          · exact h32
          · exfalso; linarith only [hfar, hD_le3, hs_pos]
        have hdz_y' : Y y' 2 - Y y 2 ≤ 3 * s := by
          have hsq : D ^ 2 = ‖y₂' - y₁'‖ ^ 2 + (Y y' 2 - Y y 2) ^ 2 :=
            thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y') (Q := Y y)
          have h1 : Y y' 2 - Y y 2 ≤ D := by
            have h2 := le_abs_self (Y y' 2 - Y y 2)
            have h3 : |Y y' 2 - Y y 2| ≤ D := abs_le_of_sq_le_sq (by nlinarith only [hsq, sq_nonneg ‖y₂' - y₁'‖]) dist_nonneg
            exact h2.trans h3
          linarith only [h1, hD_le3]
        linarith only [hYq_gt_38s, hYq_ub', hp2_le10, hs'_le, hdz_y', hs_pos]
      · push Not at hD_le3
        have hs'_le_D : 32 * s' ≤ D := by
          rcases hregime with ⟨-, -, h32, -⟩ | ⟨-, h32, -⟩
          · linarith only [h32, hD_le3, hs_pos]
          · exact h32
        have hy'_ub := thinSlab_SigmaMinus_height_le_3s hp hN hε_pos hε_le hC₂ hscale hβ B hy'_sm hD_le3
        have hy'_ub' : Y y' 2 - Y y 2 ≤ (180 / 100 : ℝ) * s := by linarith only [hy'_ub, hd0_lt11, hs_pos]
        have hD_le_sum : D ≤ ‖y₂' - y₁'‖ + |Y y' 2 - Y y 2| := by
          have hsq : D ^ 2 = ‖y₂' - y₁'‖ ^ 2 + (Y y' 2 - Y y 2) ^ 2 :=
            thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y') (Q := Y y)
          refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
          have habs_sq : |Y y' 2 - Y y 2| ^ 2 = (Y y' 2 - Y y 2) ^ 2 := sq_abs _
          nlinarith only [hsq, habs_sq, norm_nonneg (y₂' - y₁'), abs_nonneg (Y y' 2 - Y y 2)]
        by_cases hdz_nn : 0 ≤ Y y' 2 - Y y 2
        · rw [abs_of_nonneg hdz_nn] at hD_le_sum
          linarith only [hYq_gt_38s, hYq_ub', hp2_le10, hs'_le_D, hD_le_sum, hd0_lt11, hy'_ub', hs_pos]
        · push Not at hdz_nn
          rw [abs_of_neg hdz_nn] at hD_le_sum
          linarith only [hYq_gt_38s, hYq_ub', hp2_le10, hs'_le_D, hD_le_sum, hd0_lt11, hdz_nn, hs_pos]
    · -- Subcase 2b: `10 * s < ‖p - y₂'‖` → shift `p` toward `y₂'` by `3 * s`, compare `th₂ < th₁`!
      push Not at hp2_le10
      -- First rule out `Y y' 2 - Y y 2 < -(7/10) * D` in Far Big-Overlap.
      have hp2_gt_s' : (25 / 24 : ℝ) * (s' / 4) < ‖p - y₂'‖ - 3 * s := by
        rcases hregime with ⟨-, -, h32, -⟩ | ⟨hfar, h32, hbig⟩
        · linarith only [hp2_le10, h32, hs_pos, hs'_pos]
        · have ⟨hD32_lt, hR2'_gt⟩ := thinSlab_nested_far_bigOverlap_bounds hp hp' hC₂ hscale B' hR_nest hfar hbig
          have hdz_ub : Y y' 2 - Y y 2 ≤ (7 / 10 : ℝ) * D := by
            by_contra hgt; push Not at hgt
            exact thinSlab_nested_far_not_above hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ' B B'
              hy'_sm hfar h32 hD32_lt hR2'_gt hgt
          have hdz_lb : -((7 / 10 : ℝ) * D) ≤ Y y' 2 - Y y 2 := by
            by_contra hlt; push Not at hlt
            have hp2_le_Ds : ‖p - y₂'‖ ≤ D + s := by
              have htri := norm_add_le (p - y₁') (y₁' - y₂')
              rw [sub_add_sub_cancel, norm_sub_rev y₁' y₂'] at htri; linarith only [htri, hp1_lt_s, hd0_le_D]
            linarith only [hYq_gt_38s, hYq_ub', hlt, hp2_le_Ds, h32, hfar, hs_pos]
          have hd0_gt : (7 / 10 : ℝ) * D < ‖y₂' - y₁'‖ := by
            have hsq : D ^ 2 = ‖y₂' - y₁'‖ ^ 2 + (Y y' 2 - Y y 2) ^ 2 :=
              thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y') (Q := Y y)
            have hdz_sq : (Y y' 2 - Y y 2) ^ 2 ≤ ((7 / 10 : ℝ) * D) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hdz_lb, hdz_ub⟩) 2
            nlinarith only [hsq, hdz_sq, norm_nonneg (y₂' - y₁'), hfar, hs_pos]
          have hp2_ge_d0 : ‖y₂' - y₁'‖ - s < ‖p - y₂'‖ := by
            have htri := norm_add_le (y₂' - p) (p - y₁')
            rw [sub_add_sub_cancel, norm_sub_rev y₂' p] at htri; linarith only [htri, hp1_lt_s]
          linarith only [hp2_le10, hp2_ge_d0, hd0_gt, h32, hfar, hs_pos, hs'_pos]
      have hp2_pos : 0 < ‖p - y₂'‖ := by linarith only [hp2_le10, hs_pos]
      set e2 : ℂ := (p - y₂') / (‖p - y₂'‖ : ℂ)
      have he2 : ‖e2‖ = 1 := by dsimp [e2]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le, div_self hp2_pos.ne']
      obtain ⟨φ₂, hφ₂_1, hφ₂_2, hφ₂_exp⟩ := thin_slab_exists_angle_in_band (th₂.α_lo + 6 * Real.pi) he2
      have hφ₂_hi : φ₂ ≤ th₂.α_hi - 6 * Real.pi := by nlinarith only [hφ₂_2, th₂.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hp2_pol : p - y₂' = (‖p - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
        rw [hφ₂_exp]; dsimp [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
      set p_sh : ℂ := p - ((3 * s : ℝ) : ℂ) * e2
      have hp_sh_sub2 : p_sh - y₂' = ((‖p - y₂'‖ - 3 * s : ℝ) : ℂ) * e2 := by
        dsimp only [p_sh]; push_cast
        have h1 : p - y₂' = (‖p - y₂'‖ : ℂ) * e2 := by dsimp [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
        linear_combination h1
      have hp_sh_norm2 : ‖p_sh - y₂'‖ = ‖p - y₂'‖ - 3 * s := by
        rw [hp_sh_sub2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hp2_le10, hs_pos]), he2, mul_one]
      have hp_sh_norm1_lo : 2 * s < ‖p_sh - y₁'‖ := by
        have htri := norm_add_le (p_sh - y₁') (y₁' - p)
        rw [sub_add_sub_cancel, norm_sub_rev y₁' p] at htri
        have hd_sh : ‖p_sh - p‖ = 3 * s := by
          dsimp [p_sh]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he2, mul_one]
        linarith only [htri, hd_sh, hp1_lt_s]
      have hp_sh_norm1_hi : ‖p_sh - y₁'‖ < 4 * s := by
        have htri := norm_add_le (p_sh - p) (p - y₁')
        rw [sub_add_sub_cancel] at htri
        have hd_sh : ‖p_sh - p‖ = 3 * s := by
          dsimp [p_sh]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he2, mul_one]
        linarith only [htri, hd_sh, hp1_lt_s]
      have hp2_hi : ‖p - y₂'‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)) := by
        linarith only [hp2_le_R, B'.base.R_out_mem.2, hs'_out4, hs'_pos,
          show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
      have hseg2 : ∀ t ∈ Icc (0 : ℝ) 1, p + (t : ℂ) * (p_sh - p) ∈
          thinSlabHalfAnnulus y₂' ((25 / 24 : ℝ) * (s' / 4)) ((24 / 25 : ℝ) * (R_loc' / (2 * C₂))) φ₂ := by
        intro t ht
        have hsub : (p + (t : ℂ) * (p_sh - p)) - y₂' = ((‖p - y₂'‖ - t * (3 * s) : ℝ) : ℂ) * e2 := by
          dsimp only [p_sh]; push_cast
          have h1 : p - y₂' = (‖p - y₂'‖ : ℂ) * e2 := by dsimp [e2]; field_simp [Complex.ofReal_ne_zero.mpr hp2_pos.ne']
          linear_combination h1
        have hrad_t : (25 / 24 : ℝ) * (s' / 4) < ‖p - y₂'‖ - t * (3 * s) := by
          nlinarith only [hp2_gt_s', ht.2, hs_pos]
        have hrad_pos : 0 < ‖p - y₂'‖ - t * (3 * s) := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * (s' / 4)).trans hrad_t
        refine ⟨?_, ?_, ?_⟩
        · rw [hsub, ← hφ₂_exp, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]; simp [hrad_pos]
        · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le, he2, mul_one]; exact hrad_t
        · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le, he2, mul_one]
          nlinarith only [hp2_hi, ht.1, hs_pos]
      have hlip2 := thinSlab_tight_u_h_lipschitz_segment hp' hN hε_pos hε_le hC₂ hscale' hβ' th₂
        (by linarith only [hφ₂_1, Real.pi_pos]) (by linarith only [hφ₂_hi, Real.pi_pos]) hseg2
      have hdp_sh : ‖p_sh - p‖ = 3 * s := by
        dsimp [p_sh]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he2, mul_one]
      rw [hdp_sh] at hlip2
      have hL2_p : thinSlabHalfLog y₂' φ₂ p = (Real.log ‖p - y₂'‖ : ℂ) + (φ₂ : ℂ) * I := by
        dsimp only [thinSlabHalfLog]
        conv_lhs => rw [hp2_pol, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        rw [Complex.ofReal_log hp2_pos.le]
      have hL2_psh : thinSlabHalfLog y₂' φ₂ p_sh = (Real.log ‖p_sh - y₂'‖ : ℂ) + (φ₂ : ℂ) * I := by
        dsimp only [thinSlabHalfLog]
        conv_lhs => rw [hp_sh_sub2, ← hp_sh_norm2, ← hφ₂_exp, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        rw [Complex.ofReal_log (by linarith only [hp_sh_norm2, hp2_le10, hs_pos])]
      rw [hL2_p, hL2_psh] at hlip2
      have hle2 := closure_SigmaMinus_le_th hp' hN hε_pos hε_le hC₂ hscale' hβ' B' th₂ hq_cl'
        (by linarith only [hq_gt', hs'_pos]) hφ₂_1 hφ₂_hi (by linarith only [hp2_gt_s', hs_pos]) hp2_hi hp2_pol
      have hp_sh_pos1 : 0 < ‖p_sh - y₁'‖ := by linarith only [hp_sh_norm1_lo, hs_pos]
      set e1' : ℂ := (p_sh - y₁') / (‖p_sh - y₁'‖ : ℂ)
      have he1' : ‖e1'‖ = 1 := by dsimp [e1']; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp_sh_pos1.le, div_self hp_sh_pos1.ne']
      obtain ⟨φ₁', hφ₁'_1, hφ₁'_2, hφ₁'_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 6 * Real.pi) he1'
      have hφ₁'_hi : φ₁' ≤ th₁.α_hi - 6 * Real.pi := by nlinarith only [hφ₁'_2, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]
      have hp_sh_pol1 : p_sh - y₁' = (‖p_sh - y₁'‖ : ℂ) * exp ((φ₁' : ℂ) * I) := by
        rw [hφ₁'_exp]; dsimp [e1']; field_simp [Complex.ofReal_ne_zero.mpr hp_sh_pos1.ne']
      have hp_sh_pol2 : p_sh - y₂' = (‖p_sh - y₂'‖ : ℂ) * exp ((φ₂ : ℂ) * I) := by
        rw [hp_sh_norm2, hφ₂_exp]; exact hp_sh_sub2
      have hord := thinSlab_nested_sheet_lt_everywhere hp hp' hN hε_pos hε_le hNε hC₁ hC₂
        hscale hscale' hβ hβ' B B' th₁ th₂ hR_nest hy'_sm hregime
        (by linarith only [hp_sh_norm1_lo, hs_pos]) (by rw [hp_sh_norm2]; exact hp2_gt_s')
        (by linarith only [hp_sh_norm2, hp2_hi, hs_pos])
        (by linarith only [hd0_le_D, hp_sh_norm2, hp2_le_R, hrad_lt, B.base.R_out_mem.2, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])
        hp_sh_pol1 hp_sh_pol2
        ⟨by linarith only [hφ₁'_1, Real.pi_pos], by linarith only [hφ₁'_hi, Real.pi_pos]⟩ ⟨hφ₂_1, hφ₂_hi⟩
      set ξ₁' : ℂ := (Real.log ‖p_sh - y₁'‖ : ℂ) + (φ₁' : ℂ) * I
      have hu1_bd := th_u_h_abs_le_a3 hp hN hε_pos hε_le hC₂ hscale hβ B th₁
        (ξ := ξ₁') ⟨by simp [ξ₁']; exact Real.log_lt_log (by positivity) (by linarith only [hp_sh_norm1_lo, hs_pos]),
          by simp [ξ₁']; exact Real.log_lt_log hp_sh_pos1 (by linarith only [hp_sh_norm1_hi, hs_out, hs_pos]),
          by simp [ξ₁']; linarith only [hφ₁'_1, Real.pi_pos],
          by simp [ξ₁']; linarith only [hφ₁'_hi, Real.pi_pos]⟩
      have hre1' : Real.exp ξ₁'.re = ‖p_sh - y₁'‖ := by simp [ξ₁', Real.exp_log hp_sh_pos1]
      rw [hre1'] at hu1_bd
      linarith only [hYq_gt_38s, hle2, (abs_le.mp hlip2).1, hord, (abs_le.mp hu1_bd).2, hp_sh_norm1_hi, hs_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_big_kill_type3
