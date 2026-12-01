import TwoAxisHelicoid.ThinSlabPropII13DiskCore
import TwoAxisHelicoid.PStarDirectT5Assembly

/-!
# Thin-slab CM IV Prop II.1.3 separator ordering on `U_low` and `U_high`

Proves `thinSlab_U_low_below_sep` and `thinSlab_U_high_above_sep` outside `B̄_{3 * s}(y)`
via `pstar_c2_below_graph_outside_B4s`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem thinSlab_U_low_below_sep
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {W_low : Set M} {C_bot : Set (sphere (0 : ℂ) 1)}
    (hWl_open : IsOpen W_low) (hWl_sub : W_low ⊆ base.D)
    (hCb_conn : IsPreconnected C_bot)
    (hCb_disj : Disjoint C_bot (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)))
    (hCb1 : base.τ₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∈ closure C_bot)
    (hfr_Wl : frontier W_low ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
        C_bot ∪ base.τ₂ '' Icc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)))
    (hdisj_E : Disjoint (W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))) :
    ∀ q ∈ W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)),
      3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ds.L_norm (Y q - Y y) 2 ≤
        thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂))
          (g.α + 2 * Real.pi * ((N - 5 : ℕ) : ℝ)) q := by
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
  have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_gt48 : 48 * s < base.R_out := by linarith only [base.R_out_mem.1, hs_out4, hs_pos]
  have h19 : (19 : ℝ) ≤ ((N - 5 : ℕ) : ℝ) := by exact_mod_cast (show 19 ≤ N - 5 by omega)
  have hN5 : ((N - 5 : ℕ) : ℝ) + 5 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 5 ≤ N)
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 3 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 3 ≤ N)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N)
  let Y_norm : M → Fin 3 → ℝ := fun q => ds.L_norm (Y q - Y y)
  have hYn_cont : Continuous Y_norm := ds.L_norm.continuous.comp (d.closedEmbedding.continuous.sub continuous_const)
  have hYn_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := fun q z hz => by
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_norm ∘ (chartAt ℂ q).symm) z =
        ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (ds.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact ds.L_norm.injective.comp hinj
  have hYn_min : ∀ q : M, coordinateMeanCurvature (Y_norm ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have heq : Y_norm ∘ (chartAt ℂ q).symm = fun w => (-ds.L_norm (Y y)) + ds.L_norm ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; change ds.L_norm (Y ((chartAt ℂ q).symm w) - Y y) = _; simp only [Function.comp_apply, map_sub]; abel
    rw [heq]; exact coordinate_minimal_orthogonal_affine ds.L_norm ds.L_orth (-ds.L_norm (Y y)) (d.minimal q)
  have hdist_eq : ∀ q : M, dist (coordinateToEuclidean (Y_norm q)) 0 =
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := fun q => by
    rw [dist_zero_right, orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
  set θ₀ := g.α + 2 * Real.pi * ((N - 5 : ℕ) : ℝ)
  let h := thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ₀
  have hh_cont : Continuous h := thinSlab_cappedSep_continuous hp hC₂ hscale ds
    (by dsimp [θ₀]; nlinarith only [h19, Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN5, Real.pi_pos])
  have hprop := thinSlab_cappedSep_properties hp hN hC₂ hscale ds (θ₀ := θ₀)
    (by dsimp [θ₀]; nlinarith only [h19, Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN5, hN1, Real.pi_pos])
  let U_low := W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  have hUl_open : IsOpen U_low := hWl_open.sdiff isClosed_closure
  have hUl_cl_sub : closure U_low ⊆ closure base.D := closure_mono (sdiff_subset.trans hWl_sub)
  have hUl_comp : IsCompact (closure U_low) := base.D_compact.of_isClosed_subset isClosed_closure hUl_cl_sub
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, hN1, Real.pi_pos]⟩
  have hg_below : ∀ θ ∈ Icc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        3 * s < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) →
        Y_norm (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 2 < h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
    intro θ hθ ρ hρ hgt3
    have hθ_cc : θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by nlinarith only [hθ.1, h19, hN5, hN1, Real.pi_pos], hθ.2⟩
    have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans_lt ((base.rStar₁_spec θ hθ_cc).2.1.trans hR3_lt2)),
       by simp; linarith only [hθ_cc.1, Real.pi_pos], by simp; linarith only [hθ_cc.2, Real.pi_pos]⟩
    have hρ_ge_s : s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.1 ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans_lt ((base.rStar₁_spec θ hθ_cc).2.1.trans hR3_lt2)⟩
        θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_g_eq ds hdom
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hsq
      have hnn : 0 ≤ dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := dist_nonneg
      have h3 : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [hnn, hs_pos]) hgt3
      nlinarith only [hsq, hu_sq, h3, hlt, hρ.1, hs_pos]
    have hρ_le : ρ ≤ R_loc / (4 * C₂) := hρ.2.trans ((base.rStar₁_spec θ hθ_cc).1.2.trans (by linarith only [base.R_out_mem.2, hs_pos]))
    have hord := (hprop.2.1 ρ ⟨hρ_ge_s, hρ_le⟩ θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩).1
      (by dsimp [θ₀]; nlinarith only [hθ.1, hN5, hN1, Real.pi_pos])
    dsimp only [Y_norm]; rw [ds.mg_norm.graph _ hdom]
    simpa [logarithmicGraph] using hord
  have hΨ₂_below : ∀ θ ∈ Icc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))
        (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        3 * s < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) →
        Y_norm (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 2 < h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
    intro θ hθ ρ hρ hgt3
    have hθ_cc : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by nlinarith only [hθ.1, h19, hN5, hN3, Real.pi_pos], hθ.2⟩
    have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans_lt ((base.rStar₂_spec θ hθ_cc).2.1.trans (by linarith only [hs_pos]))),
       by simp; linarith only [hθ_cc.1, Real.pi_pos], by simp; linarith only [hθ_cc.2, Real.pi_pos]⟩
    have hρ_ge_s : s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.2 _ (hreg₂_sub_ext _ hdom)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hu
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hsq
      have hdn : 0 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := dist_nonneg
      have h3 : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [hdn, hs_pos]) hgt3
      nlinarith only [hsq, hu_sq, h3, hlt, hρ.1, hs_pos]
    have hρ_le : ρ ≤ R_loc / (4 * C₂) := hρ.2.trans ((base.rStar₂_spec θ hθ_cc).1.2.trans (by linarith only [base.R_out_mem.2, hs_pos]))
    have hord := (hprop.2.2 ρ ⟨hρ_ge_s, hρ_le⟩ θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩).1
      (by dsimp [θ₀]; rw [ds.α₂_eq] at hθ; nlinarith only [hθ.1, hN5, hN3, Real.pi_pos])
    dsimp only [Y_norm]; rw [ds.Ψ₂_graph_ext _ (hreg₂_sub_ext _ hdom)]
    simpa [logarithmicGraph] using hord
  have hCbot_below : ∀ z ∈ C_bot, Y_norm (base.eC z).1 2 < h (base.eC z).1 := by
    let G : sphere (0 : ℂ) 1 → ℝ := fun z => Y_norm (base.eC z).1 2 - h (base.eC z).1
    have hG_cont : Continuous G :=
      (((continuous_apply 2).comp hYn_cont).sub hh_cont).comp (continuous_subtype_val.comp base.eC.continuous)
    have hG_ne0 : ∀ z ∈ C_bot, G z ≠ 0 := by
      intro z hz h0
      have hqV : (base.eC z).1 ∈ V := base.D_cl_sub_V (frontier_subset_closure (base.eC z).2)
      have hqd : dist (coordinateToEuclidean (Y (base.eC z).1)) (coordinateToEuclidean (Y y)) = base.R_out :=
        base.D_fr_sphere _ (base.eC z).2
      obtain ⟨ρ, hρ, hq1 | ⟨θ, hθ, hq2⟩⟩ := hprop.1 (base.eC z).1 hqV
        (by rw [hqd]; linarith only [hR_out_gt48, hs_pos])
        (by rw [hqd]; linarith only [base.R_out_mem.2, hs_pos]) (sub_eq_zero.mp h0)
      · have hθm : θ₀ + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
          ⟨by dsimp [θ₀]; nlinarith only [h19, Real.pi_pos], by dsimp [θ₀]; nlinarith only [hN5, Real.pi_pos]⟩
        have hdom : (Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) (hρ.2.trans hR_cap_lt),
           by simp; linarith only [hθm.1, Real.pi_pos], by simp; linarith only [hθm.2, Real.pi_pos]⟩
        have hsq := thinSlab_dist_sq_g_eq ds hdom
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hs_pos.trans hρ.1)] at hsq
        rw [← hq1, hqd] at hsq
        have hρ_eq := thinSlab_rStar₁_unique_of_sq_eq hp hε_pos hε_milli hC₂ hscale base hθm hρ hsq
        exact disjoint_left.mp hCb_disj hz (Or.inl ⟨θ₀ + 2 * Real.pi, hθm,
          base.eC.injective (Subtype.ext (by rw [base.τ₁_eq _ hθm, ← hρ_eq, hq1]))⟩)
      · have hθm : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
          ⟨by rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [hθ.1, h19, Real.pi_pos],
           by rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [hθ.2, hN5, hN2, Real.pi_pos]⟩
        have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) hρ.2,
           by simp; linarith only [hθm.1, Real.pi_pos], by simp; linarith only [hθm.2, Real.pi_pos]⟩
        have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hs_pos.trans hρ.1)] at hsq
        rw [← hq2, hqd] at hsq
        have hρ_eq := thinSlab_rStar₂_unique_of_sq_eq hp hε_pos hε_milli hN hC₂ hscale base hθm hρ hsq
        exact disjoint_left.mp hCb_disj hz (Or.inr ⟨θ, hθm,
          base.eC.injective (Subtype.ext (by rw [base.τ₂_eq θ hθm, ← hρ_eq, hq2]))⟩)
    have hG_end : G (base.τ₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi)) < 0 := by
      set θb := g.α + 2 * Real.pi * (N : ℝ) - Real.pi
      have hθb_cc : θb ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by dsimp [θb]; nlinarith only [h19, hN5, Real.pi_pos], le_rfl⟩
      have hθb_lo : θb ∈ Icc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by dsimp [θb]; nlinarith only [hN1, Real.pi_pos], le_rfl⟩
      dsimp only [G]; rw [base.τ₁_eq θb hθb_cc]
      have hlt := hg_below θb hθb_lo (base.rStar₁ θb) ⟨(base.rStar₁_spec θb hθb_cc).1.1.le, le_rfl⟩
        (by rw [base.D_fr_sphere _ (base.g_end_fr θb hθb_cc)]; linarith only [hR_out_gt48, hs_pos])
      linarith only [hlt]
    intro z hz
    by_contra hge; push Not at hge
    have hpos : 0 < G z := lt_of_le_of_ne (sub_nonneg.mpr hge) (hG_ne0 z hz).symm
    obtain ⟨w, hw_neg, hw_Cb⟩ := mem_closure_iff.mp hCb1 (G ⁻¹' Iio 0) (isOpen_Iio.preimage hG_cont) hG_end
    have himg : IsPreconnected (G '' C_bot) := hCb_conn.image G hG_cont.continuousOn
    obtain ⟨u, hu_Cb, hu0⟩ := himg.Icc_subset ⟨w, hw_Cb, rfl⟩ ⟨z, hz, rfl⟩ ⟨(mem_preimage.mp hw_neg).le, hpos.le⟩
    exact hG_ne0 u hu_Cb hu0
  have hbelow := pstar_c2_below_graph_outside_B4s hYn_cont hYn_reg hYn_min hUl_open hUl_comp hdisj_E
    (0 : 𝔼) (s := 3 * s / 4) hh_cont
    (fun q hq_cl hq_gt hq_eq => by
      rw [hdist_eq] at hq_gt
      have hgt3 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by linarith only [hq_gt]
      have hq_clD : q ∈ closure base.D := hUl_cl_sub hq_cl
      have hqV : q ∈ V := base.D_cl_sub_V hq_clD
      have hq_leR : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ base.R_out :=
        closure_minimal (fun p hp => (mem_ball.mp (base.D_maps hp)).le)
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hq_clD
      obtain ⟨ρ, hρ, rfl | ⟨θ, hθ, rfl⟩⟩ := hprop.1 q hqV hgt3 (hq_leR.trans_lt (by linarith only [base.R_out_mem.2, hs_pos])) hq_eq
      · left; exact ⟨(Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) (hρ.2.trans hR_cap_lt),
           by simp; dsimp [θ₀]; nlinarith only [h19, Real.pi_pos],
           by simp; dsimp [θ₀]; nlinarith only [hN5, hN2, Real.pi_pos]⟩, rfl⟩
      · right; exact ⟨(Real.log ρ : ℂ) + (θ : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) hρ.2,
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [h19, hθ.1, Real.pi_pos],
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [hN5, hN4, hθ.2, Real.pi_pos]⟩, rfl⟩)
    (fun q hq_fr hq_gt => by
      rw [hdist_eq] at hq_gt
      have hgt3 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by linarith only [hq_gt]
      have hnot_clCore : q ∉ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := fun hcl => by
        have hsub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
            {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
          closure_minimal (fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le)
            (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
        have h1 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s := hsub hcl
        linarith only [h1, hgt3, hs_pos]
      have hq_frW : q ∈ frontier W_low := by
        refine ⟨closure_mono sdiff_subset hq_fr.1, fun hint => hq_fr.2 ?_⟩
        rw [hUl_open.interior_eq]; exact ⟨hWl_open.interior_eq ▸ hint, hnot_clCore⟩
      rcases hfr_Wl hq_frW with ((⟨ρ, hρ, rfl⟩ | hCore) | ⟨ρ, hρ, rfl⟩) | ⟨z, hz, rfl⟩
      · exact hg_below _ ⟨le_rfl, by nlinarith only [hN1, Real.pi_pos]⟩ ρ hρ hgt3
      · exact absurd (subset_closure hCore) hnot_clCore
      · exact hΨ₂_below _ ⟨le_rfl, by nlinarith only [hN3, hN2, Real.pi_pos]⟩ ρ hρ hgt3
      · rcases hz with (⟨θ, hθ, rfl⟩ | hz_Cb) | ⟨θ, hθ, rfl⟩
        · have hθ_cc : θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
            ⟨by nlinarith only [hθ.1, h19, hN5, hN1, Real.pi_pos], hθ.2⟩
          dsimp only at hgt3 ⊢
          rw [base.τ₁_eq θ hθ_cc] at hgt3 ⊢
          exact hg_below θ hθ (base.rStar₁ θ) ⟨(base.rStar₁_spec θ hθ_cc).1.1.le, le_rfl⟩ hgt3
        · exact hCbot_below z hz_Cb
        · have hθ_cc : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
            ⟨by nlinarith only [hθ.1, h19, hN5, hN3, Real.pi_pos], hθ.2⟩
          dsimp only at hgt3 ⊢
          rw [base.τ₂_eq θ hθ_cc] at hgt3 ⊢
          exact hΨ₂_below θ hθ (base.rStar₂ θ) ⟨(base.rStar₂_spec θ hθ_cc).1.1.le, le_rfl⟩ hgt3)
  intro q hq hgt3
  exact hbelow q hq (by rw [hdist_eq]; linarith only [hgt3])

theorem thinSlab_U_high_above_sep
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {W_high : Set M} {C_top : Set (sphere (0 : ℂ) 1)}
    (hWh_open : IsOpen W_high) (hWh_sub : W_high ⊆ base.D)
    (hCt_conn : IsPreconnected C_top)
    (hCt_disj : Disjoint C_top (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)))
    (hCt1 : base.τ₁ (g.α + Real.pi) ∈ closure C_top)
    (hfr_Wh : frontier W_high ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi) ∪
        C_top ∪ base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi)))
    (hdisj_E : Disjoint (W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))) :
    ∀ q ∈ W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)),
      3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) (g.α + 6 * Real.pi) q ≤
        ds.L_norm (Y q - Y y) 2 := by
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
  have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_gt48 : 48 * s < base.R_out := by linarith only [base.R_out_mem.1, hs_out4, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN23 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  let L_flip : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := ds.L_norm.trans utsMgHeightFlip
  have hLf_orth : ∀ u v, L_flip u ⬝ᵥ L_flip v = u ⬝ᵥ v := fun u v => by
    dsimp [L_flip]; rw [uts_mg_height_flip_orth, ds.L_orth]
  let Y_flip : M → Fin 3 → ℝ := fun q => L_flip (Y q - Y y)
  have hYf2 : ∀ q : M, Y_flip q 2 = -ds.L_norm (Y q - Y y) 2 := fun _ => rfl
  have hYf_cont : Continuous Y_flip := L_flip.continuous.comp (d.closedEmbedding.continuous.sub continuous_const)
  have hYf_reg : ∀ q : M, RegularImmersionChart Y_flip (chartAt ℂ q) := fun q z hz => by
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨L_flip.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_flip ∘ (chartAt ℂ q).symm) z =
        L_flip.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (L_flip.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact L_flip.injective.comp hinj
  have hYf_min : ∀ q : M, coordinateMeanCurvature (Y_flip ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have heq : Y_flip ∘ (chartAt ℂ q).symm = fun w => (-L_flip (Y y)) + L_flip ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; change L_flip (Y ((chartAt ℂ q).symm w) - Y y) = _; simp only [Function.comp_apply, map_sub]; abel
    rw [heq]; exact coordinate_minimal_orthogonal_affine L_flip hLf_orth (-L_flip (Y y)) (d.minimal q)
  have hdist_eq : ∀ q : M, dist (coordinateToEuclidean (Y_flip q)) 0 =
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := fun q => by
    rw [dist_zero_right, orthogonal_coord_norm_eq hLf_orth, map_sub, dist_eq_norm]
  set θ₀ := g.α + 6 * Real.pi
  let h := thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ₀
  have hh_cont : Continuous h := thinSlab_cappedSep_continuous hp hC₂ hscale ds
    (by dsimp [θ₀]; linarith only [Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN24, Real.pi_pos])
  have hprop := thinSlab_cappedSep_properties hp hN hC₂ hscale ds (θ₀ := θ₀)
    (by dsimp [θ₀]; linarith only [Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN23, Real.pi_pos])
  let U_high := W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  have hUh_open : IsOpen U_high := hWh_open.sdiff isClosed_closure
  have hUh_cl_sub : closure U_high ⊆ closure base.D := closure_mono (sdiff_subset.trans hWh_sub)
  have hUh_comp : IsCompact (closure U_high) := base.D_compact.of_isClosed_subset isClosed_closure hUh_cl_sub
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, Real.pi_pos]⟩
  have hg_above : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi),
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        3 * s < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) →
        h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) < ds.L_norm (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - Y y) 2 := by
    intro θ hθ ρ hρ hgt3
    have hθ_cc : θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨hθ.1, by nlinarith only [hθ.2, hN24, Real.pi_pos]⟩
    have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans_lt ((base.rStar₁_spec θ hθ_cc).2.1.trans hR3_lt2)),
       by simp; linarith only [hθ_cc.1, Real.pi_pos], by simp; linarith only [hθ_cc.2, Real.pi_pos]⟩
    have hρ_ge_s : s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.1 ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans_lt ((base.rStar₁_spec θ hθ_cc).2.1.trans hR3_lt2)⟩
        θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_g_eq ds hdom
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hsq
      have hnn : 0 ≤ dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := dist_nonneg
      have h3 : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [hnn, hs_pos]) hgt3
      nlinarith only [hsq, hu_sq, h3, hlt, hρ.1, hs_pos]
    have hρ_le : ρ ≤ R_loc / (4 * C₂) := hρ.2.trans ((base.rStar₁_spec θ hθ_cc).1.2.trans (by linarith only [base.R_out_mem.2, hs_pos]))
    have hord := (hprop.2.1 ρ ⟨hρ_ge_s, hρ_le⟩ θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩).2
      (by dsimp [θ₀]; linarith only [hθ.2, Real.pi_pos])
    rw [ds.mg_norm.graph _ hdom]; simpa [logarithmicGraph] using hord
  have hΨ₂_above : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi),
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        3 * s < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) →
        h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) < ds.L_norm (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - Y y) 2 := by
    intro θ hθ ρ hρ hgt3
    have hθ_cc : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨hθ.1, by nlinarith only [hθ.2, hN22, Real.pi_pos]⟩
    have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans_lt ((base.rStar₂_spec θ hθ_cc).2.1.trans (by linarith only [hs_pos]))),
       by simp; linarith only [hθ_cc.1, Real.pi_pos], by simp; linarith only [hθ_cc.2, Real.pi_pos]⟩
    have hρ_ge_s : s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.2 _ (hreg₂_sub_ext _ hdom)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hu
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log (by linarith only [hρ.1, hs_pos] : 0 < ρ)] at hsq
      have hdn : 0 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := dist_nonneg
      have h3 : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [hdn, hs_pos]) hgt3
      nlinarith only [hsq, hu_sq, h3, hlt, hρ.1, hs_pos]
    have hρ_le : ρ ≤ R_loc / (4 * C₂) := hρ.2.trans ((base.rStar₂_spec θ hθ_cc).1.2.trans (by linarith only [base.R_out_mem.2, hs_pos]))
    have hord := (hprop.2.2 ρ ⟨hρ_ge_s, hρ_le⟩ θ ⟨by linarith only [hθ_cc.1, Real.pi_pos], by linarith only [hθ_cc.2, Real.pi_pos]⟩).2
      (by dsimp [θ₀]; rw [ds.α₂_eq] at hθ; linarith only [hθ.2, Real.pi_pos])
    rw [ds.Ψ₂_graph_ext _ (hreg₂_sub_ext _ hdom)]; simpa [logarithmicGraph] using hord
  have hCtop_above : ∀ z ∈ C_top, h (base.eC z).1 < ds.L_norm (Y (base.eC z).1 - Y y) 2 := by
    let G : sphere (0 : ℂ) 1 → ℝ := fun z => ds.L_norm (Y (base.eC z).1 - Y y) 2 - h (base.eC z).1
    have hG_cont : Continuous G :=
      (((continuous_apply 2).comp (ds.L_norm.continuous.comp (d.closedEmbedding.continuous.sub continuous_const))).sub hh_cont).comp
        (continuous_subtype_val.comp base.eC.continuous)
    have hG_ne0 : ∀ z ∈ C_top, G z ≠ 0 := by
      intro z hz h0
      have hqV : (base.eC z).1 ∈ V := base.D_cl_sub_V (frontier_subset_closure (base.eC z).2)
      have hqd : dist (coordinateToEuclidean (Y (base.eC z).1)) (coordinateToEuclidean (Y y)) = base.R_out :=
        base.D_fr_sphere _ (base.eC z).2
      obtain ⟨ρ, hρ, hq1 | ⟨θ, hθ, hq2⟩⟩ := hprop.1 (base.eC z).1 hqV
        (by rw [hqd]; linarith only [hR_out_gt48, hs_pos])
        (by rw [hqd]; linarith only [base.R_out_mem.2, hs_pos]) (sub_eq_zero.mp h0)
      · have hθm : θ₀ + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
          ⟨by dsimp [θ₀]; linarith only [Real.pi_pos], by dsimp [θ₀]; nlinarith only [hN24, Real.pi_pos]⟩
        have hdom : (Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) (hρ.2.trans hR_cap_lt),
           by simp; linarith only [hθm.1, Real.pi_pos], by simp; linarith only [hθm.2, Real.pi_pos]⟩
        have hsq := thinSlab_dist_sq_g_eq ds hdom
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hs_pos.trans hρ.1)] at hsq
        rw [← hq1, hqd] at hsq
        have hρ_eq := thinSlab_rStar₁_unique_of_sq_eq hp hε_pos hε_milli hC₂ hscale base hθm hρ hsq
        exact disjoint_left.mp hCt_disj hz (Or.inl ⟨θ₀ + 2 * Real.pi, hθm,
          base.eC.injective (Subtype.ext (by rw [base.τ₁_eq _ hθm, ← hρ_eq, hq1]))⟩)
      · have hθm : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
          ⟨by rw [ds.α₂_eq]; dsimp [θ₀] at hθ; linarith only [hθ.1, Real.pi_pos],
           by rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [hθ.2, hN22, Real.pi_pos]⟩
        have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) hρ.2,
           by simp; linarith only [hθm.1, Real.pi_pos], by simp; linarith only [hθm.2, Real.pi_pos]⟩
        have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hs_pos.trans hρ.1)] at hsq
        rw [← hq2, hqd] at hsq
        have hρ_eq := thinSlab_rStar₂_unique_of_sq_eq hp hε_pos hε_milli hN hC₂ hscale base hθm hρ hsq
        exact disjoint_left.mp hCt_disj hz (Or.inr ⟨θ, hθm,
          base.eC.injective (Subtype.ext (by rw [base.τ₂_eq θ hθm, ← hρ_eq, hq2]))⟩)
    have hG_end : 0 < G (base.τ₁ (g.α + Real.pi)) := by
      have hθa_cc : g.α + Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨le_rfl, by nlinarith only [hN24, Real.pi_pos]⟩
      dsimp only [G]; rw [base.τ₁_eq _ hθa_cc]
      have hlt := hg_above (g.α + Real.pi) ⟨le_rfl, by linarith only [Real.pi_pos]⟩ (base.rStar₁ (g.α + Real.pi))
        ⟨(base.rStar₁_spec _ hθa_cc).1.1.le, le_rfl⟩
        (by rw [base.D_fr_sphere _ (base.g_end_fr _ hθa_cc)]; linarith only [hR_out_gt48, hs_pos])
      linarith only [hlt]
    intro z hz
    by_contra hle; push Not at hle
    have hneg : G z < 0 := lt_of_le_of_ne (sub_nonpos.mpr hle) (hG_ne0 z hz)
    obtain ⟨w, hw_pos, hw_Ct⟩ := mem_closure_iff.mp hCt1 (G ⁻¹' Ioi 0) (isOpen_Ioi.preimage hG_cont) hG_end
    have himg : IsPreconnected (G '' C_top) := hCt_conn.image G hG_cont.continuousOn
    obtain ⟨u, hu_Ct, hu0⟩ := himg.Icc_subset ⟨z, hz, rfl⟩ ⟨w, hw_Ct, rfl⟩ ⟨hneg.le, (mem_preimage.mp hw_pos).le⟩
    exact hG_ne0 u hu_Ct hu0
  have hbelow := pstar_c2_below_graph_outside_B4s hYf_cont hYf_reg hYf_min hUh_open hUh_comp hdisj_E
    (0 : 𝔼) (s := 3 * s / 4) (h := fun q => -h q) hh_cont.neg
    (fun q hq_cl hq_gt hq_eq => by
      rw [hdist_eq] at hq_gt
      have hgt3 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by linarith only [hq_gt]
      have hq_clD : q ∈ closure base.D := hUh_cl_sub hq_cl
      have hqV : q ∈ V := base.D_cl_sub_V hq_clD
      have hq_leR : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ base.R_out :=
        closure_minimal (fun p hp => (mem_ball.mp (base.D_maps hp)).le)
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hq_clD
      have hq_eq' : ds.L_norm (Y q - Y y) 2 = h q := by rw [hYf2] at hq_eq; linarith only [hq_eq]
      obtain ⟨ρ, hρ, rfl | ⟨θ, hθ, rfl⟩⟩ := hprop.1 q hqV hgt3 (hq_leR.trans_lt (by linarith only [base.R_out_mem.2, hs_pos])) hq_eq'
      · left; exact ⟨(Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) (hρ.2.trans hR_cap_lt),
           by simp; dsimp [θ₀]; linarith only [Real.pi_pos],
           by simp; dsimp [θ₀]; nlinarith only [hN22, Real.pi_pos]⟩, rfl⟩
      · right; exact ⟨(Real.log ρ : ℂ) + (θ : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) hρ.2,
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ; linarith only [hθ.1, Real.pi_pos],
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ; nlinarith only [hN20, hθ.2, Real.pi_pos]⟩, rfl⟩)
    (fun q hq_fr hq_gt => by
      rw [hdist_eq] at hq_gt
      have hgt3 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by linarith only [hq_gt]
      have hnot_clCore : q ∉ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := fun hcl => by
        have hsub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
            {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
          closure_minimal (fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le)
            (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
        have h1 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s := hsub hcl
        linarith only [h1, hgt3, hs_pos]
      have hq_frW : q ∈ frontier W_high := by
        refine ⟨closure_mono sdiff_subset hq_fr.1, fun hint => hq_fr.2 ?_⟩
        rw [hUh_open.interior_eq]; exact ⟨hWh_open.interior_eq ▸ hint, hnot_clCore⟩
      rw [hYf2]; apply neg_lt_neg
      rcases hfr_Wh hq_frW with ((⟨ρ, hρ, rfl⟩ | hCore) | ⟨ρ, hρ, rfl⟩) | ⟨z, hz, rfl⟩
      · exact hg_above _ ⟨by linarith only [Real.pi_pos], le_rfl⟩ ρ hρ hgt3
      · exact absurd (subset_closure hCore) hnot_clCore
      · exact hΨ₂_above _ ⟨by linarith only [Real.pi_pos], le_rfl⟩ ρ hρ hgt3
      · rcases hz with (⟨θ, hθ, rfl⟩ | hz_Ct) | ⟨θ, hθ, rfl⟩
        · have hθ_cc : θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
            ⟨hθ.1, by nlinarith only [hθ.2, hN24, Real.pi_pos]⟩
          dsimp only at hgt3 ⊢
          rw [base.τ₁_eq θ hθ_cc] at hgt3 ⊢
          exact hg_above θ hθ (base.rStar₁ θ) ⟨(base.rStar₁_spec θ hθ_cc).1.1.le, le_rfl⟩ hgt3
        · exact hCtop_above z hz_Ct
        · have hθ_cc : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
            ⟨hθ.1, by nlinarith only [hθ.2, hN22, Real.pi_pos]⟩
          dsimp only at hgt3 ⊢
          rw [base.τ₂_eq θ hθ_cc] at hgt3 ⊢
          exact hΨ₂_above θ hθ (base.rStar₂ θ) ⟨(base.rStar₂_spec θ hθ_cc).1.1.le, le_rfl⟩ hgt3)
  intro q hq hgt3
  have h1 := hbelow q hq (by rw [hdist_eq]; linarith only [hgt3])
  rw [hYf2] at h1; linarith only [h1]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_U_low_below_sep
#print axioms TwoAxisHelicoid.thinSlab_U_high_above_sep
