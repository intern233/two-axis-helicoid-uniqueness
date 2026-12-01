import TwoAxisHelicoid.ThinSlabPropII13NestingEasyAux

/-!
# Thin-slab CM IV Prop II.1.3 nesting: Easy Subcases 1 & 2 (`NestingEasy`)

Re-exports `thinSlab_nested_easy_near` from `TwoAxisHelicoid.ThinSlabPropII13NestingEasyAux` and proves
`thinSlab_nested_easy_far` (Easy Subcase 2).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem easy_far_kill_low
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hy'_sm : y' ∈ B.oh.SigmaMinus) (hy'_not_Ehat : y' ∉ B.oh.Ehat)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    {e_L : ℂ} (he_L : ‖e_L‖ = 1)
    (hd_L_pos : 0 < ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y))‖)
    (hzy'_e : spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y)) * e_L⁻¹ =
      (‖spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y))‖ : ℂ))
    (hz_prop : ∀ m ∈ B'.base.D,
      0 < (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹).re ∧
      s < ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ ∧
      ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ < R_loc / (4 * C₂))
    (hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2)
    {q : M} (hqD : q ∈ B'.base.D)
    (hge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (htypes :
      (q ∈ if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
        ∃ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
          q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
        ∃ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
          q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) : False := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR4_lt2 : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR4_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
    have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
    linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  let P : M → Fin 3 → ℝ := fun m => B.ds.L_norm (Y m - Y y)
  let z : M → ℂ := fun m => spatialGraphProjection 0 1 (P m)
  set d_L : ℝ := ‖z y'‖
  have hP_inj : Function.Injective P := fun a b h =>
    d.closedEmbedding.injective (sub_left_inj.mp (B.ds.L_norm.injective h))
  obtain ⟨_, hd_lo, hd_hi⟩ := hz_prop y' B'.base.y_in_D
  obtain ⟨θ_L, hθL1, hθL2, hθL_exp⟩ :=
    thin_slab_exists_angle_in_band (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi) he_L
  let L_log : M → ℂ := fun m => Complex.log (z m * e_L⁻¹) + (θ_L : ℂ) * I
  obtain ⟨hL_prop_raw, hsign_all_raw⟩ := thinSlab_easy_far_L_log_and_sign hp hC₂ hscale B B' he_L hθL_exp
    (by nlinarith only [hθL1, hN24, hN1, Real.pi_pos])
    (by nlinarith only [hθL2, hN1, Real.pi_pos]) hz_prop
  have hL_prop : ∀ m ∈ B'.base.D,
      (L_log m).re = Real.log ‖z m‖ ∧
      θ_L - Real.pi / 2 < (L_log m).im ∧ (L_log m).im < θ_L + Real.pi / 2 ∧
      exp (L_log m) = z m ∧
      L_log m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := hL_prop_raw
  have hsign_all : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * P y' 2 < σ * B.ds.u_norm (L_log y') →
      ∀ m ∈ B'.base.D, σ * P m 2 < σ * B.ds.u_norm (L_log m) := hsign_all_raw
  have hL_y' : L_log y' = (Real.log d_L : ℂ) + (θ_L : ℂ) * I := by
    dsimp only [L_log]; rw [hzy'_e, Complex.ofReal_log hd_L_pos.le]
  have hy'_Ul : y' ∈ B.sp.U_low := by rw [B.SigmaMinus_eq] at hy'_sm; simpa only [hL, ↓reduceIte] using hy'_sm
  have hPy'_lt : P y' 2 < B.ds.u_norm (L_log y') := by
    have hstep_below : ∀ (w_c : ℂ), w_c.re = Real.log d_L →
        w_c.im ∈ Ioo (B.ds.α₂) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) →
        exp w_c = z y' →
        P y' 2 < B.ds.u_norm w_c →
        P y' 2 < B.ds.u_norm (w_c + logarithmicGraphStep) := by
      intro w_c hre_c him_c hexp_c hlt_c
      by_contra hge; push Not at hge
      have hw_p : w_c + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp [logarithmicGraphStep, hre_c]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
         by simp [logarithmicGraphStep, hre_c]; exact Real.log_lt_log (hs_pos.trans hd_lo) (hd_hi.trans hR4_lt2),
         by simp [logarithmicGraphStep]; rw [B.ds.α₂_eq] at him_c; linarith only [him_c.1, Real.pi_pos],
         by simp [logarithmicGraphStep]; rw [B.ds.α₂_eq] at him_c; nlinarith only [him_c.2, hN1, hN2, Real.pi_pos]⟩
      rcases eq_or_lt_of_le hge with hEq | hlt_p
      · have hy'_eq : y' = g.Ψ (w_c + logarithmicGraphStep) := hP_inj (by
          change P y' = B.ds.L_norm (Y (g.Ψ (w_c + logarithmicGraphStep)) - Y y)
          rw [B.ds.mg_norm.graph _ hw_p]
          have hexp_p : exp (w_c + logarithmicGraphStep) = z y' := by
            rw [logarithmicGraphStep, exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_c]
          ext j; fin_cases j
          · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hexp_p.symm
          · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hexp_p.symm
          · simp [logarithmicGraph, hEq])
        exact hy'_not_Ehat (B.Ehat_eq ▸ Or.inl (Or.inr ⟨_, hw_p, hy'_eq.symm⟩))
      · have hpol : (Real.log d_L : ℂ) + (w_c.im : ℂ) * I = w_c := by rw [← hre_c]; exact Complex.re_add_im w_c
        have hstep_pol : (Real.log d_L : ℂ) + ((w_c.im + 2 * Real.pi : ℝ) : ℂ) * I = w_c + logarithmicGraphStep := by
          apply Complex.ext <;> simp [logarithmicGraphStep, hre_c]
        have hproj_pol : spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y)) = (d_L : ℂ) * exp ((w_c.im : ℂ) * I) := by
          change z y' = _; rw [← hexp_c]; conv_lhs => rw [← Complex.re_add_im w_c]
          rw [exp_add, hre_c, ← Complex.ofReal_exp, Real.exp_log hd_L_pos]
        have hy'_Ψ₂ := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale B.ds hp'.memV
          ⟨by linarith only [hd_lo, hs_pos], hd_hi.trans hR4_ext⟩
          ⟨by rw [B.ds.α₂_eq] at him_c; linarith only [him_c.1, Real.pi_pos],
           by rw [B.ds.α₂_eq] at him_c; nlinarith only [him_c.2, hN2, Real.pi_pos]⟩
          hproj_pol (by rw [hstep_pol]; exact hlt_p) (by rw [hpol]; exact hlt_c)
        exact hy'_not_Ehat (B.Ehat_eq ▸ Or.inr ⟨w_c,
          ⟨by rw [hre_c]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
           by rw [hre_c]; exact Real.log_lt_log (hs_pos.trans hd_lo) hd_hi, him_c.1, him_c.2⟩,
          by rw [← hpol]; exact hy'_Ψ₂.symm⟩)
    set w_4 : ℂ := (Real.log d_L : ℂ) + ((θ_L - 4 * Real.pi : ℝ) : ℂ) * I
    set w_2 : ℂ := (Real.log d_L : ℂ) + ((θ_L - 2 * Real.pi : ℝ) : ℂ) * I
    have hw4_in : w_4 ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      ⟨by simp [w_4]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
       by simp [w_4]; exact Real.log_lt_log (hs_pos.trans hd_lo) (hd_hi.trans hR4_lt2),
       by simp [w_4]; nlinarith only [hθL1, hN24, hN1, Real.pi_pos],
       by simp [w_4]; nlinarith only [hθL2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
    have hexp4 : exp w_4 = z y' := by
      have h1 : w_4 = L_log y' - 2 * logarithmicGraphStep := by
        rw [hL_y']; apply Complex.ext <;> simp [w_4, logarithmicGraphStep]; ring
      rw [h1, exp_sub, (hL_prop y' B'.base.y_in_D).2.2.2.1,
        show (2 : ℂ) * logarithmicGraphStep = ((2 : ℕ) : ℂ) * (2 * Real.pi * I) by norm_num [logarithmicGraphStep],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
    have hlt4 : P y' 2 < B.ds.u_norm w_4 :=
      B.sp.U_low_below_g_inner2 y' hy'_Ul (by linarith only [hfar, hs_pos]) w_4 hw4_in hexp4.symm
    have hw4_step : w_4 + logarithmicGraphStep = w_2 := by
      apply Complex.ext <;> simp [w_4, w_2, logarithmicGraphStep]; ring
    have hw2_step : w_2 + logarithmicGraphStep = L_log y' := by
      rw [hL_y']; apply Complex.ext <;> simp [w_2, logarithmicGraphStep]
    have hlt2 : P y' 2 < B.ds.u_norm w_2 := by
      rw [← hw4_step]
      exact hstep_below w_4 (by simp [w_4])
        ⟨by simp [w_4]; rw [B.ds.α₂_eq]; nlinarith only [hθL1, hN24, hN1, Real.pi_pos],
         by simp [w_4]; rw [B.ds.α₂_eq]; nlinarith only [hθL2, hN1, hN2, Real.pi_pos]⟩ hexp4 hlt4
    rw [← hw2_step]
    exact hstep_below w_2 (by simp [w_2])
      ⟨by simp [w_2]; rw [B.ds.α₂_eq]; nlinarith only [hθL1, hN24, hN1, Real.pi_pos],
       by simp [w_2]; rw [B.ds.α₂_eq]; nlinarith only [hθL2, hN1, hN2, Real.pi_pos]⟩
      (by rw [← hw4_step, logarithmicGraphStep, exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp4]) hlt2
  have hPq_lt : P q 2 < B.ds.u_norm (L_log q) := by
    simpa only [one_mul] using hsign_all 1 (Or.inl rfl) (by simpa only [one_mul] using hPy'_lt) q hqD
  obtain ⟨_, him1_q, him2_q, hexp_q, hdom_q⟩ := hL_prop q hqD
  rcases htypes with hUh | ⟨ρ, hρ, θ, hθ, hq_eq⟩ | ⟨ρ, hρ, θ, hθ, hq_eq⟩
  · simp only [hL, ↓reduceIte] at hUh
    set w_q4 : ℂ := L_log q - 2 * logarithmicGraphStep
    have him_q4 : w_q4.im = (L_log q).im - 4 * Real.pi := by simp [w_q4, logarithmicGraphStep]; ring
    have hwq4_in : w_q4 ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      ⟨by simpa [w_q4, logarithmicGraphStep] using hdom_q.1,
       by simpa [w_q4, logarithmicGraphStep] using hdom_q.2.1,
       by rw [him_q4]; nlinarith only [him1_q, hθL1, hN24, hN1, Real.pi_pos],
       by rw [him_q4]; nlinarith only [him2_q, hθL2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
    have hexp4 : z q = exp w_q4 := by
      rw [← hexp_q]; dsimp only [w_q4]
      rw [exp_sub, show (2 : ℂ) * logarithmicGraphStep = ((2 : ℕ) : ℂ) * (2 * Real.pi * I) by norm_num [logarithmicGraphStep],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
    have habv : B.ds.u_norm w_q4 < P q 2 :=
      B.sp.U_high_above_g_inner2 q hUh (by linarith only [hge4, hs_pos]) w_q4 hwq4_in hexp4
    have hle := thinSlab_u_norm_shift_le_of_nat B.ds 2
      ⟨hwq4_in.1, hwq4_in.2.1, by linarith only [hwq4_in.2.2.1, Real.pi_pos],
       by nlinarith only [hwq4_in.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
      (by simpa [w_q4] using hdom_q)
    have hrew : w_q4 + ((2 : ℕ) : ℂ) * logarithmicGraphStep = L_log q := by simp [w_q4]
    rw [hrew] at hle
    linarith only [hPq_lt, habv, hle]
  · set w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hw_dom : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w]; exact Real.log_lt_log hρp (hρ.2.trans_lt hR3_lt2),
       by simp [w]; linarith only [hθ.1, Real.pi_pos],
       by simp [w]; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hgr := B.ds.mg_norm.graph w hw_dom
    have hexp_eq : exp w = exp (L_log q) := by
      rw [hexp_q]; dsimp only [z, P]; rw [hq_eq, hgr]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : θ = (L_log q).im + (k_int : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp [w] at this; linarith only [this]
    have hk_le0 : k_int ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hge1 : (1 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast hpos
      nlinarith only [him_eq, hθ.2, him1_q, hθL1, hge1, Real.pi_pos]
    let k_nat : ℕ := (-k_int).toNat
    have hk_eq : (k_int : ℂ) = -(k_nat : ℂ) := by exact_mod_cast (by omega : k_int = -(k_nat : ℤ))
    have hw_shift : w + (k_nat : ℂ) * logarithmicGraphStep = L_log q := by
      rw [hk_eq] at hk; rw [logarithmicGraphStep]; linear_combination hk
    have hle := thinSlab_u_norm_shift_le_of_nat B.ds k_nat hw_dom (hw_shift ▸ hdom_q)
    rw [hw_shift] at hle
    have hP2_eq : P q 2 = B.ds.u_norm w := by dsimp only [P]; rw [hq_eq, hgr]; simp [logarithmicGraph]
    linarith only [hPq_lt, hle, hP2_eq]
  · set w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hw_ext : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w]; exact Real.log_lt_log hρp (by linarith only [hρ.2, hR4_ext, hs_pos]),
       by simp [w]; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp [w]; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN2, hN3, Real.pi_pos]⟩
    have hgr := B.ds.Ψ₂_graph_ext w hw_ext
    have hexp_eq : exp w = exp (L_log q) := by
      rw [hexp_q]; dsimp only [z, P]; rw [hq_eq, hgr]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : θ = (L_log q).im + (k_int : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp [w] at this; linarith only [this]
    have hk_le_m1 : k_int ≤ -1 := by
      by_contra hgt; push Not at hgt
      have hge0 : (0 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k_int by omega)
      rw [B.ds.α₂_eq] at hθ
      nlinarith only [him_eq, hθ.2, him1_q, hθL1, hge0, hN2, hN3, Real.pi_pos]
    let k_nat : ℕ := (-(k_int + 1)).toNat
    have hwp_dom : w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp [w, logarithmicGraphStep]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w, logarithmicGraphStep]; exact Real.log_lt_log hρp (by linarith only [hρ.2, hR4_lt2, hs_pos]),
       by simp [w, logarithmicGraphStep]; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp [w, logarithmicGraphStep]; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN1, hN2, hN3, Real.pi_pos]⟩
    have hw_shift : (w + logarithmicGraphStep) + (k_nat : ℂ) * logarithmicGraphStep = L_log q := by
      have hk1 : (k_int : ℂ) = -((k_nat : ℂ) + 1) := by exact_mod_cast (by omega : k_int = -((k_nat : ℤ) + 1))
      rw [hk1] at hk; rw [logarithmicGraphStep]; linear_combination hk
    have hle := thinSlab_u_norm_shift_le_of_nat B.ds k_nat hwp_dom (hw_shift ▸ hdom_q)
    rw [hw_shift] at hle
    have hbt := (B.ds.Ψ₂_between_ext w hw_ext).1
    have hP2_eq : P q 2 = B.ds.u₂_norm w := by dsimp only [P]; rw [hq_eq, hgr]; simp [logarithmicGraph]
    linarith only [hPq_lt, hle, hbt, hP2_eq]

private theorem easy_far_kill_high
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hy'_sm : y' ∈ B.oh.SigmaMinus) (hy'_not_Ehat : y' ∉ B.oh.Ehat)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    {e_L : ℂ} (he_L : ‖e_L‖ = 1)
    (hd_L_pos : 0 < ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y))‖)
    (hzy'_e : spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y)) * e_L⁻¹ =
      (‖spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y))‖ : ℂ))
    (hz_prop : ∀ m ∈ B'.base.D,
      0 < (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹).re ∧
      s < ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ ∧
      ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ < R_loc / (4 * C₂))
    (hL : ¬0 ≤ B.ds.L_norm ![0, 0, 1] 2)
    {q : M} (hqD : q ∈ B'.base.D)
    (hge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (htypes :
      (q ∈ if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
        ∃ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
          q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
        ∃ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
          q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) : False := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR4_lt2 : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR4_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
    have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
    linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  let P : M → Fin 3 → ℝ := fun m => B.ds.L_norm (Y m - Y y)
  let z : M → ℂ := fun m => spatialGraphProjection 0 1 (P m)
  set d_L : ℝ := ‖z y'‖
  have hP_inj : Function.Injective P := fun a b h =>
    d.closedEmbedding.injective (sub_left_inj.mp (B.ds.L_norm.injective h))
  obtain ⟨_, hd_lo, hd_hi⟩ := hz_prop y' B'.base.y_in_D
  obtain ⟨θ_L, hθL1, hθL2, hθL_exp⟩ :=
    thin_slab_exists_angle_in_band (g.α + (5 / 4 : ℝ) * Real.pi) he_L
  let L_log : M → ℂ := fun m => Complex.log (z m * e_L⁻¹) + (θ_L : ℂ) * I
  obtain ⟨hL_prop_raw, hsign_all_raw⟩ := thinSlab_easy_far_L_log_and_sign hp hC₂ hscale B B' he_L hθL_exp
    (by linarith only [hθL1, Real.pi_pos])
    (by nlinarith only [hθL2, hN24, Real.pi_pos]) hz_prop
  have hL_prop : ∀ m ∈ B'.base.D,
      (L_log m).re = Real.log ‖z m‖ ∧
      θ_L - Real.pi / 2 < (L_log m).im ∧ (L_log m).im < θ_L + Real.pi / 2 ∧
      exp (L_log m) = z m ∧
      L_log m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := hL_prop_raw
  have hsign_all : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * P y' 2 < σ * B.ds.u_norm (L_log y') →
      ∀ m ∈ B'.base.D, σ * P m 2 < σ * B.ds.u_norm (L_log m) := hsign_all_raw
  have hL_y' : L_log y' = (Real.log d_L : ℂ) + (θ_L : ℂ) * I := by
    dsimp only [L_log]; rw [hzy'_e, Complex.ofReal_log hd_L_pos.le]
  have hy'_Uh : y' ∈ B.sp.U_high := by rw [B.SigmaMinus_eq] at hy'_sm; simpa only [hL, ↓reduceIte] using hy'_sm
  have hPy'_gt : B.ds.u_norm (L_log y') < P y' 2 := by
    have hstep_above : ∀ (w_c : ℂ), w_c.re = Real.log d_L →
        w_c.im ∈ Ioo (B.ds.α₂) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) →
        exp w_c = z y' →
        B.ds.u_norm (w_c + logarithmicGraphStep) < P y' 2 →
        B.ds.u_norm w_c < P y' 2 := by
      intro w_c hre_c him_c hexp_c hgt_c
      by_contra hle; push Not at hle
      have hw_dom : w_c ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by rw [hre_c]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
         by rw [hre_c]; exact Real.log_lt_log (hs_pos.trans hd_lo) (hd_hi.trans hR4_lt2),
         by rw [B.ds.α₂_eq] at him_c; linarith only [him_c.1, Real.pi_pos],
         by rw [B.ds.α₂_eq] at him_c; nlinarith only [him_c.2, hN1, hN2, Real.pi_pos]⟩
      rcases eq_or_lt_of_le hle with hEq | hlt_c
      · have hy'_eq : y' = g.Ψ w_c := hP_inj (by
          change P y' = B.ds.L_norm (Y (g.Ψ w_c) - Y y)
          rw [B.ds.mg_norm.graph _ hw_dom]
          ext j; fin_cases j
          · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hexp_c.symm
          · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hexp_c.symm
          · simp [logarithmicGraph, hEq])
        exact hy'_not_Ehat (B.Ehat_eq ▸ Or.inl (Or.inr ⟨_, hw_dom, hy'_eq.symm⟩))
      · have hpol : (Real.log d_L : ℂ) + (w_c.im : ℂ) * I = w_c := by rw [← hre_c]; exact Complex.re_add_im w_c
        have hstep_pol : (Real.log d_L : ℂ) + ((w_c.im + 2 * Real.pi : ℝ) : ℂ) * I = w_c + logarithmicGraphStep := by
          apply Complex.ext <;> simp [logarithmicGraphStep, hre_c]
        have hproj_pol : spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y)) = (d_L : ℂ) * exp ((w_c.im : ℂ) * I) := by
          change z y' = _; rw [← hexp_c]; conv_lhs => rw [← Complex.re_add_im w_c]
          rw [exp_add, hre_c, ← Complex.ofReal_exp, Real.exp_log hd_L_pos]
        have hy'_Ψ₂ := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale B.ds hp'.memV
          ⟨by linarith only [hd_lo, hs_pos], hd_hi.trans hR4_ext⟩
          ⟨by rw [B.ds.α₂_eq] at him_c; linarith only [him_c.1, Real.pi_pos],
           by rw [B.ds.α₂_eq] at him_c; nlinarith only [him_c.2, hN2, Real.pi_pos]⟩
          hproj_pol (by rw [hstep_pol]; exact hgt_c) (by rw [hpol]; exact hlt_c)
        exact hy'_not_Ehat (B.Ehat_eq ▸ Or.inr ⟨w_c,
          ⟨by rw [hre_c]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
           by rw [hre_c]; exact Real.log_lt_log (hs_pos.trans hd_lo) hd_hi, him_c.1, him_c.2⟩,
          by rw [← hpol]; exact hy'_Ψ₂.symm⟩)
    set w_2 : ℂ := L_log y' + logarithmicGraphStep
    set w_4 : ℂ := w_2 + logarithmicGraphStep
    have hw4_in : w_4 ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      ⟨by simp [w_4, w_2, hL_y', logarithmicGraphStep]; exact Real.log_lt_log (by positivity) (by linarith only [hd_lo, hs_pos]),
       by simp [w_4, w_2, hL_y', logarithmicGraphStep]; exact Real.log_lt_log (hs_pos.trans hd_lo) (hd_hi.trans hR4_lt2),
       by simp [w_4, w_2, hL_y', logarithmicGraphStep]; linarith only [hθL1, Real.pi_pos],
       by simp [w_4, w_2, hL_y', logarithmicGraphStep]; nlinarith only [hθL2, hN24, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
    have hexp_y' : exp (L_log y') = z y' := (hL_prop y' B'.base.y_in_D).2.2.2.1
    have hexp2 : exp w_2 = z y' := by
      dsimp only [w_2]; rw [logarithmicGraphStep, exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_y']
    have hexp4 : exp w_4 = z y' := by
      dsimp only [w_4]; rw [logarithmicGraphStep, exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp2]
    have hgt4 : B.ds.u_norm w_4 < P y' 2 :=
      B.sp.U_high_above_g_inner2 y' hy'_Uh (by linarith only [hfar, hs_pos]) w_4 hw4_in hexp4.symm
    have hgt2 : B.ds.u_norm w_2 < P y' 2 :=
      hstep_above w_2 (by simp [w_2, hL_y', logarithmicGraphStep])
        ⟨by simp [w_2, hL_y', logarithmicGraphStep]; rw [B.ds.α₂_eq]; linarith only [hθL1, Real.pi_pos],
         by simp [w_2, hL_y', logarithmicGraphStep]; rw [B.ds.α₂_eq]; nlinarith only [hθL2, hN24, hN1, hN2, Real.pi_pos]⟩
        hexp2 hgt4
    exact hstep_above (L_log y') (by simp [hL_y'])
      ⟨by simp [hL_y']; rw [B.ds.α₂_eq]; linarith only [hθL1, Real.pi_pos],
       by simp [hL_y']; rw [B.ds.α₂_eq]; nlinarith only [hθL2, hN24, hN1, hN2, Real.pi_pos]⟩
      hexp_y' hgt2
  have hPq_gt : B.ds.u_norm (L_log q) < P q 2 := by
    have h := hsign_all (-1) (Or.inr rfl) (by linarith only [hPy'_gt]) q hqD
    linarith only [h]
  obtain ⟨_, him1_q, him2_q, hexp_q, hdom_q⟩ := hL_prop q hqD
  rcases htypes with hUl | ⟨ρ, hρ, θ, hθ, hq_eq⟩ | ⟨ρ, hρ, θ, hθ, hq_eq⟩
  · simp only [hL, ↓reduceIte] at hUl
    set w_q4 : ℂ := L_log q + ((2 : ℕ) : ℂ) * logarithmicGraphStep
    have him_q4 : w_q4.im = (L_log q).im + 4 * Real.pi := by simp [w_q4, logarithmicGraphStep]; ring
    have hwq4_in : w_q4 ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      ⟨by simpa [w_q4, logarithmicGraphStep] using hdom_q.1,
       by simpa [w_q4, logarithmicGraphStep] using hdom_q.2.1,
       by rw [him_q4]; linarith only [him1_q, hθL1, Real.pi_pos],
       by rw [him_q4]; nlinarith only [him2_q, hθL2, hN24, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
    have hexp4 : z q = exp w_q4 := by
      rw [← hexp_q]; dsimp only [w_q4]; symm
      rw [exp_add, show ((2 : ℕ) : ℂ) * logarithmicGraphStep = ((2 : ℕ) : ℂ) * (2 * Real.pi * I) by rfl,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hblw : P q 2 < B.ds.u_norm w_q4 :=
      B.sp.U_low_below_g_inner2 q hUl (by linarith only [hge4, hs_pos]) w_q4 hwq4_in hexp4
    have hle : B.ds.u_norm w_q4 ≤ B.ds.u_norm (L_log q) := thinSlab_u_norm_shift_le_of_nat B.ds 2 hdom_q
      ⟨hwq4_in.1, hwq4_in.2.1, by linarith only [hwq4_in.2.2.1, Real.pi_pos],
       by nlinarith only [hwq4_in.2.2.2, hN1, hN2, hN3, hN4, Real.pi_pos]⟩
    linarith only [hPq_gt, hblw, hle]
  · set w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hw_dom : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w]; exact Real.log_lt_log hρp (hρ.2.trans_lt hR3_lt2),
       by simp [w]; linarith only [hθ.1, Real.pi_pos],
       by simp [w]; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hgr := B.ds.mg_norm.graph w hw_dom
    have hexp_eq : exp w = exp (L_log q) := by
      rw [hexp_q]; dsimp only [z, P]; rw [hq_eq, hgr]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : θ = (L_log q).im + (k_int : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp [w] at this; linarith only [this]
    have hk_ge0 : 0 ≤ k_int := by
      by_contra hneg; push Not at hneg
      have hle_m1 : (k_int : ℝ) ≤ -1 := by exact_mod_cast (show k_int ≤ -1 by omega)
      nlinarith only [him_eq, hθ.1, him2_q, hθL2, hle_m1, Real.pi_pos]
    let k_nat : ℕ := k_int.toNat
    have hk_eq : (k_int : ℂ) = (k_nat : ℂ) := by exact_mod_cast (by omega : k_int = (k_nat : ℤ))
    have hw_shift : L_log q + (k_nat : ℂ) * logarithmicGraphStep = w := by
      rw [hk_eq] at hk; rw [logarithmicGraphStep]; linear_combination -hk
    have hle := thinSlab_u_norm_shift_le_of_nat B.ds k_nat hdom_q (hw_shift ▸ hw_dom)
    rw [hw_shift] at hle
    have hP2_eq : P q 2 = B.ds.u_norm w := by dsimp only [P]; rw [hq_eq, hgr]; simp [logarithmicGraph]
    linarith only [hPq_gt, hle, hP2_eq]
  · set w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hw_ext : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w]; exact Real.log_lt_log hρp (by linarith only [hρ.2, hR4_ext, hs_pos]),
       by simp [w]; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp [w]; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN2, hN3, Real.pi_pos]⟩
    have hgr := B.ds.Ψ₂_graph_ext w hw_ext
    have hexp_eq : exp w = exp (L_log q) := by
      rw [hexp_q]; dsimp only [z, P]; rw [hq_eq, hgr]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : θ = (L_log q).im + (k_int : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp [w] at this; linarith only [this]
    have hk_ge0 : 0 ≤ k_int := by
      by_contra hneg; push Not at hneg
      have hle_m1 : (k_int : ℝ) ≤ -1 := by exact_mod_cast (show k_int ≤ -1 by omega)
      rw [B.ds.α₂_eq] at hθ
      nlinarith only [him_eq, hθ.1, him2_q, hθL2, hle_m1, Real.pi_pos]
    let k_nat : ℕ := k_int.toNat
    have hk_eq : (k_int : ℂ) = (k_nat : ℂ) := by exact_mod_cast (by omega : k_int = (k_nat : ℤ))
    have hw_dom : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp [w]; exact Real.log_lt_log hρp (by linarith only [hρ.2, hR4_lt2, hs_pos]),
       by simp [w]; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp [w]; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN1, hN2, hN3, Real.pi_pos]⟩
    have hw_shift : L_log q + (k_nat : ℂ) * logarithmicGraphStep = w := by
      rw [hk_eq] at hk; rw [logarithmicGraphStep]; linear_combination -hk
    have hle := thinSlab_u_norm_shift_le_of_nat B.ds k_nat hdom_q (hw_shift ▸ hw_dom)
    rw [hw_shift] at hle
    have hbt := (B.ds.Ψ₂_between_ext w hw_ext).2
    have hP2_eq : P q 2 = B.ds.u₂_norm w := by dsimp only [P]; rw [hq_eq, hgr]; simp [logarithmicGraph]
    linarith only [hPq_gt, hle, hbt, hP2_eq]

/-! ## 3. Easy Subcase 2 (`thinSlab_nested_easy_far`) -/

theorem thinSlab_nested_easy_far
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hsmall1 : B'.base.R_out < (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hsmall2 : B'.base.R_out < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s) :
    B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  have ⟨_, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  have hy'_not_Ehat : y' ∉ B.oh.Ehat :=
    thinSlab_nested_y'_not_Ehat_all_far hp hp' hN hε_pos hε_milli hC₁ hC₂ hscale B hfar h32
  let P : M → Fin 3 → ℝ := fun q => B.ds.L_norm (Y q - Y y)
  let z : M → ℂ := fun q => spatialGraphProjection 0 1 (P q)
  have hP_dist : ∀ q₁ q₂ : M,
      ‖coordinateToEuclidean (P q₁ - P q₂)‖ = dist (coordinateToEuclidean (Y q₁)) (coordinateToEuclidean (Y q₂)) := by
    intro q₁ q₂
    rw [show P q₁ - P q₂ = B.ds.L_norm (Y q₁ - Y q₂) by simp [P, ← map_sub],
      orthogonal_coord_norm_eq B.ds.L_orth, map_sub, dist_eq_norm]
  have hP_norm_sq : ∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 =
      ‖z q‖ ^ 2 + (P q 2) ^ 2 := by
    intro q
    have h1 := hP_dist q y
    have hPy : P y = 0 := by simp [P]
    rw [hPy, sub_zero] at h1
    rw [← h1, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    have h2 : ‖z q‖ ^ 2 = (P q 0) ^ 2 + (P q 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, spatialGraphProjection]; ring
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith only [h2]
  have hPy'_2 : |P y' 2| < (1 / 1000 : ℝ) * D :=
    thinSlab_easy_far_Py'_2_lt hp hp' hN hε_pos hε_le hC₂ hscale hscale' hβ hβ' B B' hD_pos hsmall1
  set d_L : ℝ := ‖z y'‖
  have hd_L_gt : (999 / 1000 : ℝ) * D < d_L := by
    have hsq : D ^ 2 = d_L ^ 2 + (P y' 2) ^ 2 := hP_norm_sq y'
    have h2sq : (P y' 2) ^ 2 < ((1 / 1000 : ℝ) * D) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith only [abs_nonneg (P y' 2), hD_pos]) hPy'_2
    nlinarith only [hsq, h2sq, norm_nonneg (z y'), hD_pos]
  have hd_L_pos : 0 < d_L := by linarith only [hd_L_gt, hD_pos]
  set e_L : ℂ := z y' / (d_L : ℂ)
  have he_L : ‖e_L‖ = 1 := by
    dsimp only [e_L]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_L_pos.le, div_self hd_L_pos.ne']
  have hzy'_e : z y' * e_L⁻¹ = (d_L : ℂ) := by
    have hzy'_ne : z y' ≠ 0 := norm_pos_iff.mp hd_L_pos
    dsimp only [e_L]; rw [inv_div, ← mul_div_assoc, mul_comm (z y'), mul_div_cancel_right₀ _ hzy'_ne]
  have hz_prop : ∀ q ∈ B'.base.D, 0 < (z q * e_L⁻¹).re ∧ s < ‖z q‖ ∧ ‖z q‖ < R_loc / (4 * C₂) := by
    intro q hq
    have hdiff_lt : ‖z q - z y'‖ < B'.base.R_out := by
      have h1 : ‖z q - z y'‖ ≤ ‖coordinateToEuclidean (P q - P y')‖ := by
        have hsq1 : ‖z q - z y'‖ ^ 2 = (P q 0 - P y' 0) ^ 2 + (P q 1 - P y' 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, spatialGraphProjection]; ring
        have hsq2 : ‖coordinateToEuclidean (P q - P y')‖ ^ 2 =
            (P q 0 - P y' 0) ^ 2 + (P q 1 - P y' 1) ^ 2 + (P q 2 - P y' 2) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp [dotProduct, Fin.sum_univ_three]; ring
        exact le_of_sq_le_sq (by nlinarith only [hsq1, hsq2, sq_nonneg (P q 2 - P y' 2)]) (norm_nonneg _)
      rw [hP_dist q y'] at h1
      exact h1.trans_lt (mem_ball.mp (B'.base.D_maps hq))
    have hre_pos : 0 < (z q * e_L⁻¹).re := by
      have hsplit : z q * e_L⁻¹ = (d_L : ℂ) + (z q - z y') * e_L⁻¹ := by
        rw [← hzy'_e]; ring
      rw [hsplit, add_re, ofReal_re]
      have hle : |((z q - z y') * e_L⁻¹).re| ≤ ‖z q - z y'‖ := by
        calc |((z q - z y') * e_L⁻¹).re| ≤ ‖(z q - z y') * e_L⁻¹‖ := Complex.abs_re_le_norm _
          _ = ‖z q - z y'‖ := by rw [norm_mul, norm_inv, he_L, inv_one, mul_one]
      linarith only [(abs_le.mp hle).1, hdiff_lt, hsmall1, hd_L_gt, hD_pos]
    have hnorm_gt : s < ‖z q‖ := by
      have htri := norm_sub_norm_le (z y') (z q)
      rw [norm_sub_rev] at htri
      change d_L - ‖z q‖ ≤ ‖z q - z y'‖ at htri
      have hlb : (999 / 1000 : ℝ) * D - B'.base.R_out < ‖z q‖ := by linarith only [htri, hdiff_lt, hd_L_gt]
      by_cases hD50 : D ≤ 50 * s
      · linarith only [hlb, hsmall2, hD50, hs_pos]
      · push Not at hD50; linarith only [hlb, hsmall1, hD50, hs_pos]
    have hnorm_lt : ‖z q‖ < R_loc / (4 * C₂) := by
      have hsq := hP_norm_sq q
      have hle_d : ‖z q‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) :=
        le_of_sq_le_sq (by nlinarith only [hsq, sq_nonneg (P q 2)]) dist_nonneg
      have hD_q : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
        mem_ball.mp (B.base.D_maps (hclD'_sub_D (subset_closure hq)))
      linarith only [hle_d, hD_q, B.base.R_out_mem.2, hs_pos]
    exact ⟨hre_pos, hnorm_gt, hnorm_lt⟩
  have hD'_conn : IsPreconnected B'.base.D := by
    rw [B'.base.D_eq]; exact isPreconnected_connectedComponentIn
  -- Main sign-preserving sheet separation argument on `B'.base.D`.
  have hno_fr : Disjoint B'.base.D (frontier (B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
    rw [disjoint_left]
    intro q hqD hqfr
    obtain ⟨hge4, htypes⟩ := thinSlab_easy_far_fr_decomp hp hN hε_pos hε_milli hC₂ hscale B B' hclD'_sub_D hqD hqfr
    by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
    · exact easy_far_kill_low hp hp' hN hC₂ hscale B B' hy'_sm hy'_not_Ehat hfar he_L hd_L_pos hzy'_e hz_prop hL hqD hge4 htypes
    · exact easy_far_kill_high hp hp' hN hC₂ hscale B B' hy'_sm hy'_not_Ehat hfar he_L hd_L_pos hzy'_e hz_prop hL hqD hge4 htypes
  -- Conclude `B'.base.D ⊆ B.oh.SigmaMinus ∪ Σ_{y, 4 * s}` by connectedness of `B'.base.D`.
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let U_targ : Set M := B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)
  have hUtarg_open : IsOpen U_targ :=
    B.oh.open_SigmaMinus.union
      ((d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
        isOpen_ball)).connectedComponentIn)
  have hD'_sub : B'.base.D ⊆ U_targ := by
    intro q hqD
    by_contra hnot
    have h1 : (B'.base.D ∩ U_targ).Nonempty := ⟨y', B'.base.y_in_D, Or.inl hy'_sm⟩
    have h2 : (B'.base.D ∩ (closure U_targ)ᶜ).Nonempty :=
      ⟨q, hqD, fun hcl => disjoint_left.mp hno_fr hqD ⟨hcl, by rwa [hUtarg_open.interior_eq]⟩⟩
    have hcov : B'.base.D ⊆ U_targ ∪ (closure U_targ)ᶜ := by
      intro m hm
      by_cases hmU : m ∈ U_targ
      · exact Or.inl hmU
      · exact Or.inr (fun hcl => disjoint_left.mp hno_fr hm ⟨hcl, by rwa [hUtarg_open.interior_eq]⟩)
    obtain ⟨m, -, hmU, hmNot⟩ := hD'_conn U_targ (closure U_targ)ᶜ
      hUtarg_open isClosed_closure.isOpen_compl hcov h1 h2
    exact hmNot (subset_closure hmU)
  intro q hq
  have hqD : q ∈ B'.base.D := by
    rw [B'.SigmaMinus_eq] at hq
    split_ifs at hq with h
    · exact B'.sp.W_low_sub_D (B'.sp.U_low_eq ▸ hq).1
    · exact B'.sp.W_high_sub_D (B'.sp.U_high_eq ▸ hq).1
  exact hD'_sub hqD

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_easy_near
#print axioms TwoAxisHelicoid.thinSlab_nested_easy_far
