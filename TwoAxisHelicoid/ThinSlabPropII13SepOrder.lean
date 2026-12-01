import TwoAxisHelicoid.ThinSlabPropII13Sep

/-!
# Thin-slab CM IV Prop II.1.3 strict ordering against `(g.α + 4π, N - 4)`

Uses `thinSlab_u_norm_iter_decr`, `thinSlab_band_point_eq_Ψ₂`, and `thinSlab_cappedSep_properties`
from `ThinSlabPropII13Sep` to upgrade:
* `Y_norm q 2 ≤ thinSlabCappedSep ... (g.α + 2π(N - 5)) q` + `q ∉ E` → `Y_norm q 2 < u_norm w`
  for all `w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4)`!
* `thinSlabCappedSep ... (g.α + 6π) q ≤ Y_norm q 2` + `q ∉ E` → `u_norm w < Y_norm q 2`
  for all `w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4)`!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Shared radial-cap bound: for `ρ ≤ s`, `|thinSlabCappedSepPlane ... z| ≤ (175 / 100) * s`. -/
private theorem thinSlab_cappedSep_le_at_small_r
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {θ₀ : ℝ} (hθ₀_lo : g.α < θ₀) (hθ₀_hi : θ₀ + 4 * Real.pi < g.α + 2 * Real.pi * (N : ℝ))
    {z : ℂ} (hz_le : ‖z‖ ≤ s) :
    |thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ z| ≤ (175 / 100 : ℝ) * s := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  set τ := Complex.arg (z * Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I)))
  have hτ_mem : τ ∈ Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hrcl : max s (min ‖z‖ (R_loc / (4 * C₂))) = s := by
    rw [min_eq_left (hz_le.trans (by linarith only [hs_out4, hs_pos])), max_eq_left hz_le]
  have hχ_abs : |max 0 (min 1 ((2 * ‖z‖ - s) / s))| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
  have hform_abs : |thinSlabSepFormula ds.u_norm θ₀ s τ| ≤ (175 / 100 : ℝ) * s := by
    dsimp [thinSlabSepFormula]
    set w₁ := (Real.pi - τ) / (2 * Real.pi); set w₂ := (τ + Real.pi) / (2 * Real.pi)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith only [hτ_mem.2]) (by positivity)
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith only [hτ_mem.1]) (by positivity)
    have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [Real.pi_ne_zero]; ring
    have hu1 := ds.height_s (θ₀ + Real.pi + τ + 2 * Real.pi)
      ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by linarith only [hθ₀_hi, hτ_mem.2, Real.pi_pos]⟩
    have hu2 := ds.height_s (θ₀ + Real.pi + τ)
      ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by linarith only [hθ₀_hi, hτ_mem.2, Real.pi_pos]⟩
    have htri := abs_add_le (w₁ * ds.u_norm ((Real.log s : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I))
      (w₂ * ds.u_norm ((Real.log s : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I))
    rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂] at htri
    have h1 := mul_le_mul_of_nonneg_left hu1 hw₁; have h2 := mul_le_mul_of_nonneg_left hu2 hw₂
    have h3 : w₁ * ((175 / 100 : ℝ) * s) + w₂ * ((175 / 100 : ℝ) * s) = (175 / 100 : ℝ) * s := by
      linear_combination ((175 / 100 : ℝ) * s) * hsum
    linarith only [htri, h1, h2, h3]
  dsimp only [thinSlabCappedSepPlane]
  rw [hrcl, abs_mul]
  exact (mul_le_mul hχ_abs hform_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- If `q ∈ V \ (S₁_inner ∪ S₂_inner)` satisfies `4 * s < dist < R_loc / (4 * C₂)` and
`Y_norm q 2 ≤ h_sep_low q` (`θ₀ = g.α + 2π(N - 5)`), then `Y_norm q 2 < u_norm w` for every
`w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4)` with
`spatialGraphProjection 0 1 (Y_norm q) = Complex.exp w`. -/
theorem thinSlab_below_sep_implies_below_g_inner2
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {q : M} (hqV : q ∈ V)
    (hq_not_S1 : q ∉ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2))
    (hq_not_S2 : q ∉ ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))
    (hgt4 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (hltR : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (4 * C₂))
    (hle_sep : ds.L_norm (Y q - Y y) 2 ≤
      thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) (g.α + 2 * Real.pi * ((N - 5 : ℕ) : ℝ)) q)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w) :
    ds.L_norm (Y q - Y y) 2 < ds.u_norm w := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_cap_pos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
  have hN5 : ((N - 5 : ℕ) : ℝ) + 5 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 5 ≤ N)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
  have hY_norm_emb : IsClosedEmbedding (fun m => ds.L_norm (Y m - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  let P := ds.L_norm (Y q - Y y)
  set ρ := Real.exp w.re
  have hρ_pos : 0 < ρ := Real.exp_pos w.re
  have hnorm_z : ‖spatialGraphProjection 0 1 P‖ = ρ := by rw [hproj, Complex.norm_exp]
  have hdist_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 = ρ ^ 2 + P 2 ^ 2 := by
    have hd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = ‖coordinateToEuclidean P‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three]
    have hz2 : ρ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
      rw [← hnorm_z]; dsimp [spatialGraphProjection]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    linarith only [hz2]
  have hρ_lt_R : ρ < R_loc / (4 * C₂) := by
    have hlt_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 < (R_loc / (4 * C₂)) ^ 2 :=
      sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hR_cap_pos]) hltR
    nlinarith only [hdist_sq, hlt_sq, sq_nonneg (P 2), hρ_pos, hR_cap_pos]
  set θ₀ := g.α + 2 * Real.pi * ((N - 5 : ℕ) : ℝ)
  have h19 : (19 : ℝ) ≤ ((N - 5 : ℕ) : ℝ) := by exact_mod_cast (show 19 ≤ N - 5 by omega)
  by_cases hρ_le : ρ ≤ s
  · have hcap := thinSlab_cappedSep_le_at_small_r hp hC₂ hscale ds
      (θ₀ := θ₀) (by dsimp [θ₀]; nlinarith only [h19, Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN5, Real.pi_pos])
      (hnorm_z.symm ▸ hρ_le)
    have hP2_le : P 2 ≤ (175 / 100 : ℝ) * s := hle_sep.trans (abs_le.mp hcap).2
    have h4_sq : (3 * s) ^ 2 < ρ ^ 2 + P 2 ^ 2 := by
      rw [← hdist_sq]
      exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt4
    have hP2_neg : P 2 < -(2 * s) := by
      have hρ_sq : ρ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_le 2
      nlinarith only [h4_sq, hρ_sq, hP2_le, hs_pos]
    have hρ_lo : s / 4 < ρ := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1
    have hρ_hi : ρ < R_loc / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1
    have hu_w := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).1 ρ ⟨hρ_lo, hρ_hi⟩ w.im
      ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    rw [hw_eq] at hu_w
    have habs_ρ : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_lo, hs_pos], by linarith only [hρ_le, hs_pos]⟩
    linarith only [hP2_neg, (abs_le.mp hu_w).1, habs_ρ, hs_pos]
  · push Not at hρ_le
    have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
      linarith only [hR_cap_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hR_cap_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      linarith only [hR_cap_pos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    have hθ_step : ∀ θ : ℝ, θ ∈ Ioo (g.α + 3 * Real.pi) (g.α + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi) →
        Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) = Complex.exp w →
        P 2 < ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) →
        P 2 < ds.u_norm ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) := by
      intro θ hθ hexp_θ hlt_θ
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hdom_g : (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_le, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos (hρ_lt_R.trans hR_cap_lt),
           by simp; linarith only [hθ.1, Real.pi_pos], by simp; linarith only [hθ.2, Real.pi_pos]⟩
        have hdom_g_full : (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨hdom_g.1, hdom_g.2.1, by linarith only [hdom_g.2.2.1, Real.pi_pos],
           by nlinarith only [hdom_g.2.2.2, hN2, Real.pi_pos]⟩
        have hq_eq : q = g.Ψ ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) := by
          apply hY_norm_emb.injective; change P = ds.L_norm (Y (g.Ψ _) - Y y); rw [ds.mg_norm.graph _ hdom_g_full]
          have hexp2 : Complex.exp ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp w := by
            rw [show (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I =
                ((Real.log ρ : ℂ) + (θ : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_θ]
          have hre_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).re = v 0 := fun v => by simp [spatialGraphProjection]
          have him_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).im = v 1 := fun v => by simp [spatialGraphProjection]
          ext j; fin_cases j
          · have hre := congrArg Complex.re (hproj.trans hexp2.symm)
            rw [hre_proj] at hre; exact hre
          · have him := congrArg Complex.im (hproj.trans hexp2.symm)
            rw [him_proj] at him; exact him
          · exact heq.symm
        exact hq_not_S1 ⟨_, hdom_g, hq_eq.symm⟩
      · have hproj_pol : spatialGraphProjection 0 1 P = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          rw [hproj, ← hexp_θ, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        have hN21 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
        have hq_eq := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale ds hqV
          ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_ext⟩
          ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN21, Real.pi_pos]⟩
          hproj_pol hgt hlt_θ
        have hN42 : ((N - 4 : ℕ) : ℝ) + 2 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N - 2)
        exact hq_not_S2 ⟨(Real.log ρ : ℂ) + (θ : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_le, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos hρ_lt_R,
           by simp; rw [ds.α₂_eq]; linarith only [hθ.1],
           by simp; rw [ds.α₂_eq]; nlinarith only [hθ.2, hN42, Real.pi_pos]⟩, hq_eq.symm⟩
    have hθ₀_lo : g.α + Real.pi ≤ θ₀ := by dsimp [θ₀]; nlinarith only [h19, Real.pi_pos]
    have hθ₀_hi : θ₀ + 2 * Real.pi ≤ g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi := by
      have h1 : ((N - 5 : ℕ) : ℝ) + 4 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N - 1)
      dsimp [θ₀]; nlinarith only [h1, Real.pi_pos]
    set rot := Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I))
    set τ := Complex.arg (spatialGraphProjection 0 1 P * rot)
    have hτ_mem : τ ∈ Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hχ1 : max 0 (min 1 ((2 * ρ - s) / s)) = 1 := by
      rw [min_eq_left (by rw [le_div_iff₀ hs_pos]; linarith only [hρ_le]), max_eq_right zero_le_one]
    have hrcl : max s (min ρ (R_loc / (4 * C₂))) = ρ := by rw [min_eq_left hρ_lt_R.le, max_eq_right hρ_le.le]
    have hP2_le_form : P 2 ≤ thinSlabSepFormula ds.u_norm θ₀ ρ τ := by
      change P 2 ≤ thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ (spatialGraphProjection 0 1 P) at hle_sep
      dsimp only [thinSlabCappedSepPlane] at hle_sep; rw [hnorm_z, hχ1, hrcl, one_mul] at hle_sep; exact hle_sep
    have hP2_lt_form : P 2 < thinSlabSepFormula ds.u_norm θ₀ ρ τ := by
      refine lt_of_le_of_ne hP2_le_form (fun heq => ?_)
      obtain ⟨ρ', hρ', hq_or⟩ := (thinSlab_cappedSep_properties hp hN hC₂ hscale ds hθ₀_lo hθ₀_hi).1
        q hqV hgt4 hltR (by
          change P 2 = thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ (spatialGraphProjection 0 1 P)
          dsimp only [thinSlabCappedSepPlane]; rw [hnorm_z, hχ1, hrcl, one_mul]; exact heq)
      rcases hq_or with rfl | ⟨θ', hθ', rfl⟩
      · have h1 : ((N - 5 : ℕ) : ℝ) + 3 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 3 ≤ N - 2)
        exact hq_not_S1 ⟨(Real.log ρ' : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ'.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ'.1) (hρ'.2.trans hR_cap_lt),
           by simp; dsimp [θ₀]; nlinarith only [h19, Real.pi_pos],
           by simp; dsimp [θ₀]; nlinarith only [h1, Real.pi_pos]⟩, rfl⟩
      · have h1 : ((N - 5 : ℕ) : ℝ) + 1 = ((N - 4 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 4)
        exact hq_not_S2 ⟨(Real.log ρ' : ℂ) + (θ' : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ'.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ'.1) hρ'.2,
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ'; nlinarith only [h19, hθ'.1, Real.pi_pos],
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ'; nlinarith only [h1, hθ'.2, Real.pi_pos]⟩, rfl⟩
    set θ₁ : ℝ := θ₀ + Real.pi + τ
    have hexp_θ₁ : Complex.exp ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) = Complex.exp w := by
      have hw_norm : ‖spatialGraphProjection 0 1 P * rot‖ = ρ := by
        rw [norm_mul, hnorm_z]; dsimp [rot]
        rw [show -(((θ₀ + Real.pi : ℝ) : ℂ) * I) = ((-(θ₀ + Real.pi) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpol : spatialGraphProjection 0 1 P * rot = (ρ : ℂ) * Complex.exp ((τ : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 P * rot); rw [hw_norm] at this; exact this.symm
      calc Complex.exp ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I)
          = (ρ : ℂ) * (Complex.exp ((τ : ℂ) * I) * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I)) := by
              rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos, ← Complex.exp_add]; congr 2; dsimp [θ₁]; push_cast; ring
        _ = (spatialGraphProjection 0 1 P * rot) * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I) := by rw [← mul_assoc, ← hpol]
        _ = spatialGraphProjection 0 1 P := by dsimp [rot]; rw [mul_assoc, ← Complex.exp_add]; simp
        _ = Complex.exp w := hproj
    have hlt_θ₁ : P 2 < ds.u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) := by
      rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | hτ_pi
      · have hst := thinSlab_u_norm_iter_decr ds hs_pos (k := 1) (θ := θ₁) le_rfl
          ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_lt⟩
          ⟨by dsimp [θ₁, θ₀]; nlinarith only [h19, hτ_mem.1, Real.pi_pos], by dsimp [θ₁, θ₀]; nlinarith only [hN5, hτ_lt, Real.pi_pos]⟩
          ⟨by simp; dsimp [θ₁, θ₀]; nlinarith only [h19, hτ_mem.1, Real.pi_pos], by simp; dsimp [θ₁, θ₀]; nlinarith only [hN5, hτ_lt, Real.pi_pos]⟩
        simp only [Nat.cast_one, one_mul] at hst
        dsimp [thinSlabSepFormula] at hP2_lt_form
        set w₁ := (Real.pi - τ) / (2 * Real.pi); set w₂ := (τ + Real.pi) / (2 * Real.pi)
        have hw₁ : 0 < w₁ := div_pos (by linarith only [hτ_lt]) (by positivity)
        have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [Real.pi_ne_zero]; ring
        set b := ds.u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I)
        have hb_eq : b = w₁ * b + w₂ * b := by linear_combination -b * hsum
        nlinarith only [hP2_lt_form, hb_eq, hw₁, hst]
      · dsimp [thinSlabSepFormula] at hP2_lt_form; rw [hτ_pi] at hP2_lt_form
        have h1 : (Real.pi - Real.pi) / (2 * Real.pi) = 0 := by ring
        have h2 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
        rw [h1, h2] at hP2_lt_form; simpa [θ₁, hτ_pi] using hP2_lt_form
    have hN52 : ((N - 5 : ℕ) : ℝ) + 3 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 3 ≤ N - 2)
    have hlt_step1 : P 2 < ds.u_norm ((Real.log ρ : ℂ) + ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * I) :=
      hθ_step θ₁ ⟨by dsimp [θ₁, θ₀]; nlinarith only [h19, hτ_mem.1, Real.pi_pos],
        by dsimp [θ₁, θ₀]; nlinarith only [hN52, hτ_mem.2, Real.pi_pos]⟩ hexp_θ₁ hlt_θ₁
    have hlt_step2 : P 2 < ds.u_norm ((Real.log ρ : ℂ) + ((θ₁ + 4 * Real.pi : ℝ) : ℂ) * I) := by
      have hexp2 : Complex.exp ((Real.log ρ : ℂ) + ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp w := by
        rw [show (Real.log ρ : ℂ) + ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * I =
            ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_θ₁]
      simpa [show θ₁ + 2 * Real.pi + 2 * Real.pi = θ₁ + 4 * Real.pi by ring] using
        hθ_step (θ₁ + 2 * Real.pi) ⟨by dsimp [θ₁, θ₀]; nlinarith only [h19, hτ_mem.1, Real.pi_pos],
          by dsimp [θ₁, θ₀]; nlinarith only [hN52, hτ_mem.2, Real.pi_pos]⟩ hexp2 hlt_step1
    have hexp_w : Complex.exp (((θ₁ + 4 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((w.im : ℂ) * I) := by
      have h1 : Complex.exp ((Real.log ρ : ℂ) + ((θ₁ + 4 * Real.pi : ℝ) : ℂ) * I) = Complex.exp w := by
        rw [show (Real.log ρ : ℂ) + ((θ₁ + 4 * Real.pi : ℝ) : ℂ) * I =
            ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) + ((2 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_θ₁]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos] at h1
      have hw_split : Complex.exp w = (ρ : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im w]
        rw [Complex.exp_add, ← Complex.ofReal_exp]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (h1.trans hw_split)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_w
    have hdiff : (θ₁ + 4 * Real.pi) - w.im = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show (((θ₁ + 4 * Real.pi) - w.im : ℝ) : ℂ) * I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast at hk ⊢; linear_combination hk)
      simpa using him
    have hk_nn : 0 ≤ k := by
      by_contra hneg; push Not at hneg
      have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hN42 : ((N - 4 : ℕ) : ℝ) + 2 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N - 2)
      have hw_hi : w.im < g.α + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by nlinarith only [hw.2.2.2, hN42, Real.pi_pos]
      dsimp [θ₁, θ₀] at hdiff; nlinarith only [hdiff, hkr, hw_hi, hN52, hτ_mem.1, Real.pi_pos]
    let m : ℕ := k.toNat
    have hm_eq : (m : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    have hθ4_eq : θ₁ + 4 * Real.pi = w.im + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hdiff]
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0] at hθ4_eq; simp at hθ4_eq; rw [hθ4_eq, hw_eq] at hlt_step2; exact hlt_step2
    · have hdec := thinSlab_u_norm_iter_decr ds hs_pos (θ := w.im) hm_pos
        ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_lt⟩
        ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩
        (by rw [← hθ4_eq]; dsimp [θ₁, θ₀]; exact ⟨by nlinarith only [h19, hτ_mem.1, Real.pi_pos],
              by nlinarith only [hN5, hτ_mem.2, Real.pi_pos]⟩)
      rw [← hθ4_eq, hw_eq] at hdec
      exact hlt_step2.trans hdec

/-- Mirror of `thinSlab_below_sep_implies_below_g_inner2`: if `q ∈ V \ (S₁_inner ∪ S₂_inner)`
satisfies `4 * s < dist < R_loc / (4 * C₂)` and `h_sep_high q ≤ Y_norm q 2` (`θ₀ = g.α + 6π`),
then `u_norm w < Y_norm q 2` for every `w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4)`
with `spatialGraphProjection 0 1 (Y_norm q) = Complex.exp w`. -/
theorem thinSlab_above_sep_implies_above_g_inner2
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {q : M} (hqV : q ∈ V)
    (hq_not_S1 : q ∉ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2))
    (hq_not_S2 : q ∉ ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))
    (hgt4 : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (hltR : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (4 * C₂))
    (hge_sep : thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) (g.α + 6 * Real.pi) q ≤
      ds.L_norm (Y q - Y y) 2)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4))
    (hproj : spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w) :
    ds.u_norm w < ds.L_norm (Y q - Y y) 2 := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_cap_pos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
  have hN4 : ((N - 4 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hY_norm_emb : IsClosedEmbedding (fun m => ds.L_norm (Y m - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  let P := ds.L_norm (Y q - Y y)
  set ρ := Real.exp w.re
  have hρ_pos : 0 < ρ := Real.exp_pos w.re
  have hnorm_z : ‖spatialGraphProjection 0 1 P‖ = ρ := by rw [hproj, Complex.norm_exp]
  have hdist_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 = ρ ^ 2 + P 2 ^ 2 := by
    have hd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = ‖coordinateToEuclidean P‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three]
    have hz2 : ρ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
      rw [← hnorm_z]; dsimp [spatialGraphProjection]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    linarith only [hz2]
  have hρ_lt_R : ρ < R_loc / (4 * C₂) := by
    have hlt_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 < (R_loc / (4 * C₂)) ^ 2 :=
      sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hR_cap_pos]) hltR
    nlinarith only [hdist_sq, hlt_sq, sq_nonneg (P 2), hρ_pos, hR_cap_pos]
  set θ₀ := g.α + 6 * Real.pi
  by_cases hρ_le : ρ ≤ s
  · have hcap := thinSlab_cappedSep_le_at_small_r hp hC₂ hscale ds
      (θ₀ := θ₀) (by dsimp [θ₀]; linarith only [Real.pi_pos]) (by dsimp [θ₀]; nlinarith only [hN24, Real.pi_pos])
      (hnorm_z.symm ▸ hρ_le)
    have hP2_ge : -((175 / 100 : ℝ) * s) ≤ P 2 := (abs_le.mp hcap).1.trans hge_sep
    have h4_sq : (3 * s) ^ 2 < ρ ^ 2 + P 2 ^ 2 := by
      rw [← hdist_sq]
      exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt4
    have hP2_pos : 2 * s < P 2 := by
      have hρ_sq : ρ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_le 2
      nlinarith only [h4_sq, hρ_sq, hP2_ge, hs_pos]
    have hρ_lo : s / 4 < ρ := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1
    have hρ_hi : ρ < R_loc / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1
    have hu_w := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).1 ρ ⟨hρ_lo, hρ_hi⟩ w.im
      ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    rw [hw_eq] at hu_w
    have habs_ρ : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_lo, hs_pos], by linarith only [hρ_le, hs_pos]⟩
    linarith only [hP2_pos, (abs_le.mp hu_w).2, habs_ρ, hs_pos]
  · push Not at hρ_le
    have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
      linarith only [hR_cap_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hR_cap_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      linarith only [hR_cap_pos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    have hθ_step_up : ∀ θ : ℝ, θ ∈ Ioo (g.α + 3 * Real.pi) (g.α + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi) →
        Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) = Complex.exp w →
        ds.u_norm ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) < P 2 →
        ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) < P 2 := by
      intro θ hθ hexp_θ hgt_θ2
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hdom_g : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_le, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos (hρ_lt_R.trans hR_cap_lt),
           by simp; linarith only [hθ.1, Real.pi_pos], by simp; linarith only [hθ.2, Real.pi_pos]⟩
        have hdom_g_full : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨hdom_g.1, hdom_g.2.1, by linarith only [hdom_g.2.2.1, Real.pi_pos],
           by nlinarith only [hdom_g.2.2.2, hN2, Real.pi_pos]⟩
        have hq_eq : q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
          apply hY_norm_emb.injective; change P = ds.L_norm (Y (g.Ψ _) - Y y); rw [ds.mg_norm.graph _ hdom_g_full]
          have hre_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).re = v 0 := fun v => by simp [spatialGraphProjection]
          have him_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).im = v 1 := fun v => by simp [spatialGraphProjection]
          ext j; fin_cases j
          · have hre := congrArg Complex.re (hproj.trans hexp_θ.symm)
            rw [hre_proj] at hre; exact hre
          · have him := congrArg Complex.im (hproj.trans hexp_θ.symm)
            rw [him_proj] at him; exact him
          · exact heq
        exact hq_not_S1 ⟨_, hdom_g, hq_eq.symm⟩
      · have hproj_pol : spatialGraphProjection 0 1 P = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          rw [hproj, ← hexp_θ, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        have hN21 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
        have hq_eq := thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale ds hqV
          ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_ext⟩
          ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN21, Real.pi_pos]⟩
          hproj_pol hgt_θ2 hlt
        have hN42 : ((N - 4 : ℕ) : ℝ) + 2 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N - 2)
        exact hq_not_S2 ⟨(Real.log ρ : ℂ) + (θ : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_le, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos hρ_lt_R,
           by simp; rw [ds.α₂_eq]; linarith only [hθ.1],
           by simp; rw [ds.α₂_eq]; nlinarith only [hθ.2, hN42, Real.pi_pos]⟩, hq_eq.symm⟩
    have hθ₀_lo : g.α + Real.pi ≤ θ₀ := by dsimp [θ₀]; linarith only [Real.pi_pos]
    have hθ₀_hi : θ₀ + 2 * Real.pi ≤ g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi := by
      have : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
      dsimp [θ₀]; nlinarith only [this, Real.pi_pos]
    set rot := Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I))
    set τ := Complex.arg (spatialGraphProjection 0 1 P * rot)
    have hτ_mem : τ ∈ Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hχ1 : max 0 (min 1 ((2 * ρ - s) / s)) = 1 := by
      rw [min_eq_left (by rw [le_div_iff₀ hs_pos]; linarith only [hρ_le]), max_eq_right zero_le_one]
    have hrcl : max s (min ρ (R_loc / (4 * C₂))) = ρ := by rw [min_eq_left hρ_lt_R.le, max_eq_right hρ_le.le]
    have hP2_ge_form : thinSlabSepFormula ds.u_norm θ₀ ρ τ ≤ P 2 := by
      change thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ (spatialGraphProjection 0 1 P) ≤ P 2 at hge_sep
      dsimp only [thinSlabCappedSepPlane] at hge_sep; rw [hnorm_z, hχ1, hrcl, one_mul] at hge_sep; exact hge_sep
    have hP2_gt_form : thinSlabSepFormula ds.u_norm θ₀ ρ τ < P 2 := by
      refine lt_of_le_of_ne hP2_ge_form (fun heq => ?_)
      obtain ⟨ρ', hρ', hq_or⟩ := (thinSlab_cappedSep_properties hp hN hC₂ hscale ds hθ₀_lo hθ₀_hi).1
        q hqV hgt4 hltR (by
          change P 2 = thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ (spatialGraphProjection 0 1 P)
          dsimp only [thinSlabCappedSepPlane]; rw [hnorm_z, hχ1, hrcl, one_mul]; exact heq.symm)
      rcases hq_or with rfl | ⟨θ', hθ', rfl⟩
      · have h22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
        exact hq_not_S1 ⟨(Real.log ρ' : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ'.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ'.1) (hρ'.2.trans hR_cap_lt),
           by simp; dsimp [θ₀]; linarith only [Real.pi_pos],
           by simp; dsimp [θ₀]; nlinarith only [h22, Real.pi_pos]⟩, rfl⟩
      · have h20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
        exact hq_not_S2 ⟨(Real.log ρ' : ℂ) + (θ' : ℂ) * I,
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ'.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ'.1) hρ'.2,
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ'; linarith only [hθ'.1, Real.pi_pos],
           by simp; rw [ds.α₂_eq]; dsimp [θ₀] at hθ'; nlinarith only [h20, hθ'.2, Real.pi_pos]⟩, rfl⟩
    set θ₁ : ℝ := θ₀ + Real.pi + τ
    have hexp_θ₁ : Complex.exp ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) = Complex.exp w := by
      have hw_norm : ‖spatialGraphProjection 0 1 P * rot‖ = ρ := by
        rw [norm_mul, hnorm_z]; dsimp [rot]
        rw [show -(((θ₀ + Real.pi : ℝ) : ℂ) * I) = ((-(θ₀ + Real.pi) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpol : spatialGraphProjection 0 1 P * rot = (ρ : ℂ) * Complex.exp ((τ : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 P * rot); rw [hw_norm] at this; exact this.symm
      calc Complex.exp ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I)
          = (ρ : ℂ) * (Complex.exp ((τ : ℂ) * I) * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I)) := by
              rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos, ← Complex.exp_add]; congr 2; dsimp [θ₁]; push_cast; ring
        _ = (spatialGraphProjection 0 1 P * rot) * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I) := by rw [← mul_assoc, ← hpol]
        _ = spatialGraphProjection 0 1 P := by dsimp [rot]; rw [mul_assoc, ← Complex.exp_add]; simp
        _ = Complex.exp w := hproj
    have h22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
    have hgt_θ₁ : ds.u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) < P 2 := by
      rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | hτ_pi
      · have hst := thinSlab_u_norm_iter_decr ds hs_pos (k := 1) (θ := θ₁) le_rfl
          ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_lt⟩
          ⟨by dsimp [θ₁, θ₀]; linarith only [hτ_mem.1, Real.pi_pos], by dsimp [θ₁, θ₀]; nlinarith only [hN24, hτ_lt, Real.pi_pos]⟩
          ⟨by simp; dsimp [θ₁, θ₀]; linarith only [hτ_mem.1, Real.pi_pos], by simp; dsimp [θ₁, θ₀]; nlinarith only [hN24, hτ_lt, Real.pi_pos]⟩
        simp only [Nat.cast_one, one_mul] at hst
        dsimp [thinSlabSepFormula] at hP2_gt_form
        set w₁ := (Real.pi - τ) / (2 * Real.pi); set w₂ := (τ + Real.pi) / (2 * Real.pi)
        have hw₂ : 0 < w₂ := div_pos (by linarith only [hτ_mem.1]) (by positivity)
        have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [Real.pi_ne_zero]; ring
        set a := ds.u_norm ((Real.log ρ : ℂ) + ((θ₁ + 2 * Real.pi : ℝ) : ℂ) * I)
        have ha_eq : a = w₁ * a + w₂ * a := by linear_combination -a * hsum
        exact hθ_step_up θ₁ ⟨by dsimp [θ₁, θ₀]; linarith only [hτ_mem.1, Real.pi_pos],
          by dsimp [θ₁, θ₀]; nlinarith only [h22, hτ_lt, Real.pi_pos]⟩ hexp_θ₁
          (by nlinarith only [hP2_gt_form, ha_eq, hw₂, hst])
      · dsimp [thinSlabSepFormula] at hP2_gt_form; rw [hτ_pi] at hP2_gt_form
        have h1 : (Real.pi - Real.pi) / (2 * Real.pi) = 0 := by ring
        have h2 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
        rw [h1, h2] at hP2_gt_form; simpa [θ₁, hτ_pi] using hP2_gt_form
    have hexp_m1 : Complex.exp ((Real.log ρ : ℂ) + ((θ₁ - 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp w := by
      rw [show (Real.log ρ : ℂ) + ((θ₁ - 2 * Real.pi : ℝ) : ℂ) * I =
          ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_θ₁]
    have hgt_m1 : ds.u_norm ((Real.log ρ : ℂ) + ((θ₁ - 2 * Real.pi : ℝ) : ℂ) * I) < P 2 :=
      hθ_step_up (θ₁ - 2 * Real.pi) ⟨by dsimp [θ₁, θ₀]; linarith only [hτ_mem.1, Real.pi_pos],
        by dsimp [θ₁, θ₀]; nlinarith only [h22, hτ_mem.2, Real.pi_pos]⟩ hexp_m1
        (by simpa [show θ₁ - 2 * Real.pi + 2 * Real.pi = θ₁ by ring] using hgt_θ₁)
    have hexp_w : Complex.exp ((w.im : ℂ) * I) = Complex.exp (((θ₁ - 2 * Real.pi : ℝ) : ℂ) * I) := by
      have hw_split : Complex.exp w = (ρ : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im w]
        rw [Complex.exp_add, ← Complex.ofReal_exp]
      have h1 : (ρ : ℂ) * Complex.exp (((θ₁ - 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp w := by
        rw [← Real.exp_log hρ_pos, Complex.ofReal_exp, ← Complex.exp_add]; exact hexp_m1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (hw_split.symm.trans h1.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_w
    have hdiff : w.im - (θ₁ - 2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show ((w.im - (θ₁ - 2 * Real.pi) : ℝ) : ℂ) * I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast at hk ⊢; linear_combination hk)
      simpa using him
    have hk_nn : 0 ≤ k := by
      by_contra hneg; push Not at hneg
      have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      dsimp [θ₁, θ₀] at hdiff; nlinarith only [hdiff, hkr, hw.2.2.1, hτ_mem.2, Real.pi_pos]
    let m : ℕ := k.toNat
    have hm_eq : (m : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    have hwim_eq : w.im = (θ₁ - 2 * Real.pi) + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hdiff]
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0] at hwim_eq; simp at hwim_eq; rw [← hwim_eq, hw_eq] at hgt_m1; exact hgt_m1
    · have hdec := thinSlab_u_norm_iter_decr ds hs_pos (θ := θ₁ - 2 * Real.pi) hm_pos
        ⟨by linarith only [hρ_le, hs_pos], hρ_lt_R.trans hR_cap_lt⟩
        ⟨by dsimp [θ₁, θ₀]; linarith only [hτ_mem.1, Real.pi_pos], by dsimp [θ₁, θ₀]; nlinarith only [hN24, hτ_mem.2, Real.pi_pos]⟩
        (by rw [← hwim_eq]
            exact ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩)
      rw [← hwim_eq, hw_eq] at hdec
      exact hdec.trans hgt_m1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_below_sep_implies_below_g_inner2
#print axioms TwoAxisHelicoid.thinSlab_above_sep_implies_above_g_inner2
