import TwoAxisHelicoid.ThinSlabPropII13DiskBase
import TwoAxisHelicoid.ThinSlabPropII13DiskCore

/-!
# Thin-slab CM IV Prop II.1.3 disk split: disjointness from `E` & frontier containment

Proves `thinSlab_disk_split_disj_E`: `U_low` and `U_high` are disjoint from the inner double spiral
`E = S₁_inner ∪ S₂_inner`, and their frontiers inside `B_{R_out}(y)` lie on the cut rays plus
`closure Core`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- `U_low` and `U_high` are disjoint from the inner double spiral `E`, and their frontiers inside
`B_{R_out}(y)` lie on the cut rays plus `closure Core`. -/
theorem thinSlab_disk_split_disj_E
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {W_low W_abv_low W_bel_high W_high : Set M}
    (hWl_open : IsOpen W_low) (hWl_sub : W_low ⊆ base.D)
    (hW_disj_l : Disjoint W_low W_abv_low)
    (hfr_Wl : frontier W_low ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
      range (fun z : Metric.sphere (0 : ℂ) 1 => (base.eC z : M)))
    (hWh_open : IsOpen W_high) (hWh_sub : W_high ⊆ base.D)
    (hW_disj_h : Disjoint W_bel_high W_high)
    (hfr_Wh : frontier W_high ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
      range (fun z : Metric.sphere (0 : ℂ) 1 => (base.eC z : M)))
    (hside_l_g : ∀ θ ∈ Ico (g.α + Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_abv_low)
    (hside_l_2 : ∀ θ ∈ Ico (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_abv_low)
    (hside_h_g : ∀ θ ∈ Ioc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bel_high)
    (hside_h_2 : ∀ θ ∈ Ioc (ds.α₂ + 2 * Real.pi) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bel_high) :
    let Core := thinSlabExtrinsicBallComponent Y V y (2 * s)
    let U_low := W_low \ closure Core
    let U_high := W_high \ closure Core
    Disjoint U_low
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)) ∧
    Disjoint U_high
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)) ∧
    (∀ q ∈ frontier U_low, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
          closure Core) ∧
    (∀ q ∈ frontier U_high, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
          closure Core) := by
  intro Core U_low U_high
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
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  set t₁_low := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)
  set t₂_low := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)
  set t₁_high := g.α + 2 * Real.pi
  set t₂_high := ds.α₂ + 2 * Real.pi
  have ht₁_low : t₁_low ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], by dsimp [t₁_low]; nlinarith only [hN1, Real.pi_pos]⟩
  have ht₂_low : t₂_low ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_low]; nlinarith only [hN21, Real.pi_pos], by dsimp [t₂_low]; nlinarith only [hN3, Real.pi_pos]⟩
  have ht₁_high : t₁_high ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_high]; linarith only [Real.pi_pos], by dsimp [t₁_high]; nlinarith only [hN24, Real.pi_pos]⟩
  have ht₂_high : t₂_high ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_high]; linarith only [Real.pi_pos], by dsimp [t₂_high]; nlinarith only [hN22, Real.pi_pos]⟩
  have hUl_open : IsOpen U_low := hWl_open.sdiff isClosed_closure
  have hUh_open : IsOpen U_high := hWh_open.sdiff isClosed_closure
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
  have hg_rad_bounds : ∀ {w : ℂ}, w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      w.im ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) →
      2 * s ≤ dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) < base.R_out →
      (4 / 5 : ℝ) * s ≤ Real.exp w.re ∧ Real.exp w.re < base.rStar₁ w.im := by
    intro w hw_full hθ_cc hge2s hdist_lt
    set ρ := Real.exp w.re; have hρ_pos : 0 < ρ := Real.exp_pos w.re
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    have hsq := thinSlab_dist_sq_g_eq ds hw_full
    have hρ_gt : (4 / 5 : ℝ) * s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.1 ρ ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw_full.1,
        by rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw_full.2.1⟩
        w.im ⟨hw_full.2.2.1, hw_full.2.2.2⟩
      rw [hw_eq] at hu
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have h2sq : (2 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge2s 2
      nlinarith only [hsq, hu_sq, h2sq, hlt, hρ_pos, hs_pos]
    have hρ_le_R3 : ρ ≤ R_loc / (3 * C₂) := by
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      have h1 : ρ ^ 2 < base.R_out ^ 2 := by
        have := sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ w))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hdist_lt
        nlinarith only [hsq, this, sq_nonneg (ds.u_norm w)]
      have hρ_lt_R : ρ < base.R_out := by nlinarith only [h1, hρ_pos, base.R_out_mem.1, hs_out4, hs_pos]
      linarith only [hρ_lt_R, base.R_out_mem.2, hpos, hs_pos,
        show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
    have hρ_lt_rS : ρ < base.rStar₁ w.im := (base.rStar₁_lt_iff w.im hθ_cc ρ ⟨hρ_gt, hρ_le_R3⟩).mp (by
      rw [hw_eq, ← hsq]
      exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ w))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hdist_lt)
    exact ⟨hρ_gt, hρ_lt_rS⟩
  have hΨ₂_rad_bounds : ∀ {w : ℂ}, w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) →
      w.im ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) →
      2 * s ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) < base.R_out →
      (4 / 5 : ℝ) * s ≤ Real.exp w.re ∧ Real.exp w.re < base.rStar₂ w.im := by
    intro w hw_full hθ_cc hge2s hdist_lt
    set ρ := Real.exp w.re; have hρ_pos : 0 < ρ := Real.exp_pos w.re
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hw_full)
    have hρ_gt : (4 / 5 : ℝ) * s ≤ ρ := by
      by_contra hlt; push Not at hlt
      have hu := htight.2 w (hreg₂_sub_ext _ hw_full)
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : ds.u₂_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have h2sq : (2 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge2s 2
      nlinarith only [hsq, hu_sq, h2sq, hlt, hρ_pos, hs_pos]
    have hρ_le_rhi : ρ ≤ R_loc / (4 * C₂) - s / 4 := by
      have h1 : ρ ^ 2 < base.R_out ^ 2 := by
        have := sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ w))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hdist_lt
        nlinarith only [hsq, this, sq_nonneg (ds.u₂_norm w)]
      have hρ_lt_R : ρ < base.R_out := by nlinarith only [h1, hρ_pos, base.R_out_mem.1, hs_out4, hs_pos]
      linarith only [hρ_lt_R, base.R_out_mem.2, hs_pos]
    have hρ_lt_rS : ρ < base.rStar₂ w.im := (base.rStar₂_lt_iff w.im hθ_cc ρ ⟨hρ_gt, hρ_le_rhi⟩).mp (by
      rw [hw_eq, ← hsq]
      exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ w))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hdist_lt)
    exact ⟨hρ_gt, hρ_lt_rS⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; rintro q ⟨hqW, hqnc⟩ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · have hw_full : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN2, hN1, Real.pi_pos]⟩
      have hge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) := by
        by_contra hlt; push Not at hlt
        exact hqnc (subset_closure (thinSlab_g_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds hw_full hlt))
      have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      have hθ_ico : w.im ∈ Ico (g.α + Real.pi) t₁_low :=
        ⟨by linarith only [hw.2.2.1, Real.pi_pos], by dsimp [t₁_low]; nlinarith only [hw.2.2.2, hN2, Real.pi_pos]⟩
      have hrad := hg_rad_bounds hw_full ⟨hθ_ico.1, hθ_ico.2.le.trans ht₁_low.2.le⟩ hge2s (mem_ball.mp (base.D_maps (hWl_sub hqW)))
      have hmem := hside_l_g w.im hθ_ico (Real.exp w.re) hrad (by rw [hw_eq]; exact fun h => hqnc (subset_closure h))
      rw [hw_eq] at hmem; exact disjoint_left.mp hW_disj_l hqW hmem
    · have hw_full : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
        ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, hN3, Real.pi_pos]⟩
      have hge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) := by
        by_contra hlt; push Not at hlt
        exact hqnc (subset_closure (thinSlab_Ψ₂_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds hw_full hlt))
      have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      have hθ_ico : w.im ∈ Ico (ds.α₂ + Real.pi / 2) t₂_low :=
        ⟨by linarith only [hw.2.2.1, Real.pi_pos], by dsimp [t₂_low]; nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩
      have hrad := hΨ₂_rad_bounds hw_full ⟨hθ_ico.1, hθ_ico.2.le.trans ht₂_low.2.le⟩ hge2s (mem_ball.mp (base.D_maps (hWl_sub hqW)))
      have hmem := hside_l_2 w.im hθ_ico (Real.exp w.re) hrad (by rw [hw_eq]; exact fun h => hqnc (subset_closure h))
      rw [hw_eq] at hmem; exact disjoint_left.mp hW_disj_l hqW hmem
  · rw [disjoint_left]; rintro q ⟨hqW, hqnc⟩ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · have hw_full : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN2, hN1, Real.pi_pos]⟩
      have hge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) := by
        by_contra hlt; push Not at hlt
        exact hqnc (subset_closure (thinSlab_g_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds hw_full hlt))
      have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      have hθ_ioc : w.im ∈ Ioc t₁_high (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨hw.2.2.1, by nlinarith only [hw.2.2.2, hN2, hN1, Real.pi_pos]⟩
      have hrad := hg_rad_bounds hw_full ⟨ht₁_high.1.le.trans hθ_ioc.1.le, hθ_ioc.2⟩ hge2s (mem_ball.mp (base.D_maps (hWh_sub hqW)))
      have hmem := hside_h_g w.im hθ_ioc (Real.exp w.re) hrad (by rw [hw_eq]; exact fun h => hqnc (subset_closure h))
      rw [hw_eq] at hmem; exact disjoint_left.mp hW_disj_h hmem hqW
    · have hw_full : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
        ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN4, hN3, Real.pi_pos]⟩
      have hge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) := by
        by_contra hlt; push Not at hlt
        exact hqnc (subset_closure (thinSlab_Ψ₂_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds hw_full hlt))
      have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      have hθ_ioc : w.im ∈ Ioc t₂_high (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
        ⟨hw.2.2.1, by nlinarith only [hw.2.2.2, hN4, hN3, Real.pi_pos]⟩
      have hrad := hΨ₂_rad_bounds hw_full ⟨ht₂_high.1.le.trans hθ_ioc.1.le, hθ_ioc.2⟩ hge2s (mem_ball.mp (base.D_maps (hWh_sub hqW)))
      have hmem := hside_h_2 w.im hθ_ioc (Real.exp w.re) hrad (by rw [hw_eq]; exact fun h => hqnc (subset_closure h))
      rw [hw_eq] at hmem; exact disjoint_left.mp hW_disj_h hmem hqW
  · intro q hq hlt
    by_cases hc : q ∈ closure Core
    · exact Or.inr hc
    · have hfrW : q ∈ frontier W_low := ⟨closure_mono sdiff_subset hq.1, fun hint => hq.2 (by rw [hUl_open.interior_eq]; exact ⟨hWl_open.interior_eq ▸ hint, hc⟩)⟩
      rcases hfr_Wl hfrW with ((h1 | h2) | h3) | ⟨z, _, rfl⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (subset_closure h2)
      · exact Or.inl (Or.inr h3)
      · exact absurd (base.D_fr_sphere _ (base.eC z).2) hlt.ne
  · intro q hq hlt
    by_cases hc : q ∈ closure Core
    · exact Or.inr hc
    · have hfrW : q ∈ frontier W_high := ⟨closure_mono sdiff_subset hq.1, fun hint => hq.2 (by rw [hUh_open.interior_eq]; exact ⟨hWh_open.interior_eq ▸ hint, hc⟩)⟩
      rcases hfr_Wh hfrW with ((h1 | h2) | h3) | ⟨z, _, rfl⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (subset_closure h2)
      · exact Or.inl (Or.inr h3)
      · exact absurd (base.D_fr_sphere _ (base.eC z).2) hlt.ne

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_disk_split_disj_E
