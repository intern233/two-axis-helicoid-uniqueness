import TwoAxisHelicoid.ThinSlabPropII13DiskDisj
import TwoAxisHelicoid.ThinSlabPropII13DiskBuf
import TwoAxisHelicoid.ThinSlabPropII13DiskRays
import TwoAxisHelicoid.ThinSlabPropII13DiskCut
import TwoAxisHelicoid.ThinSlabPropII13SepOrder
import TwoAxisHelicoid.ThinSlabPropII13DiskAnnulus
import TwoAxisHelicoid.ThinSlabPropII13DiskOrder

/-!
# Thin-slab CM IV Prop II.1.3 disk split: `U_low`, `U_high`, ordering & annulus decomposition

Applies `thinSlab_disk_cut_at_angles` at the exact lower and upper boundaries of the inner
double spiral `E = S₁_inner ∪ S₂_inner`:
* Low crosscut `(g.α + 2π(N - 1), ds.α₂ + 2π(N - 3))` → `W_low`, `U_low := W_low \ closure Core`.
* High crosscut `(g.α + 2π, ds.α₂ + 2π)` → `W_high`, `U_high := W_high \ closure Core`.

Exports `ThinSlabDiskSplitData` and `thinSlab_propII13_disk_split`, bundling:
1. Disjointness of `U_low` and `U_high` from `E`.
2. Full buffer-turn containment of `g.Ψ` and `ds.Ψ₂` in `U_low` and `U_high`.
3. Strict ordering outside `B̄_{3 * s}(y)` against `almostFlatLogRegion (s / 4) (R_loc / (2 C₂)) (g.α + 4π) (N - 4)`.
4. Exact 3-way annulus decomposition of `base.D \ B̄_{2 * s}(y)` into `U_low ∪ U_high ∪ g.Ψ(K₁) ∪ ds.Ψ₂(K₂)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Disk-split data bundle -/

/-- The open regions `U_low, U_high ⊆ base.D \ closure Σ_{y, 2 * s}` cut off by the exact lower
and upper edges of `E = S₁_inner ∪ S₂_inner`, with disjointness from `E`, full buffer-turn
containment, strict ordering outside `B̄_{3 * s}(y)`, and exact annulus decomposition. -/
structure ThinSlabDiskSplitData
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (ds : ThinSlabDoubleSpiralData d g)
    (base : ThinSlabDiskBaseData d g ds) where
  W_low : Set M
  W_high : Set M
  U_low : Set M
  U_high : Set M
  U_low_eq : U_low = W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  U_high_eq : U_high = W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  W_low_open : IsOpen W_low
  W_high_open : IsOpen W_high
  W_low_conn : IsConnected W_low
  W_high_conn : IsConnected W_high
  U_low_open : IsOpen U_low
  U_high_open : IsOpen U_high
  W_low_sub_D : W_low ⊆ base.D
  W_high_sub_D : W_high ⊆ base.D
  disj_U_low_E : Disjoint U_low
    (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
     ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))
  disj_U_high_E : Disjoint U_high
    (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
     ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4))
  frontier_U_low_in_D : ∀ q ∈ frontier U_low,
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
    q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
          Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
        (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
          Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
        closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  frontier_U_high_in_D : ∀ q ∈ frontier U_high,
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
    q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
          Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
        (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
          Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
        closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  g_bot_in_U_low : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
    ∀ θ ∈ Ioo (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_low
  Ψ₂_bot_in_U_low : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
    ∀ θ ∈ Ioo (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_low
  g_top_in_U_high : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
    ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_high
  Ψ₂_top_in_U_high : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
    ∀ θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_high
  U_low_below_g_inner2 : ∀ q ∈ U_low,
    3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4),
      spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w →
      ds.L_norm (Y q - Y y) 2 < ds.u_norm w
  U_high_above_g_inner2 : ∀ q ∈ U_high,
    3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4),
      spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w →
      ds.u_norm w < ds.L_norm (Y q - Y y) 2
  U_low_height_le : ∀ q ∈ U_low,
    3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    ds.L_norm (Y q - Y y) 2 ≤
      (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))‖
  U_high_height_ge : ∀ q ∈ U_high,
    3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    -((175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))‖) ≤
      ds.L_norm (Y q - Y y) 2
  annulus_decomp : ∀ q ∈ base.D,
    2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    q ∈ U_low ∨ q ∈ U_high ∨
    (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ∃ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
        q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∨
    (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ∃ θ ∈ Icc (ds.α₂ + 2 * Real.pi) (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
        q = ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I))

/-! ## 2. Main disk-split assembly theorem -/

theorem thinSlab_propII13_disk_split
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (ds : ThinSlabDoubleSpiralData d g)
    (base : ThinSlabDiskBaseData d g ds) :
    Nonempty (ThinSlabDiskSplitData d g ds base) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  set Core := thinSlabExtrinsicBallComponent Y V y (2 * s)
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
  obtain ⟨W_low, W_abv_low, C_bot_l, C_top_l, hWl_open, hWl_conn, hWl_sub, hWal_open, -, -,
    hW_disj_l, hCbl_conn, -, hCbl_disj, -, hcov_sph_l, -, hCtl_pos, hCbl1, -, -, -,
    hcov_l, hfr_Wl, -, hnot_Wl, hnot_Wal⟩ :=
    thinSlab_disk_cut_at_angles hp hN hε_pos hε_milli hC₂ hscale base ht₁_low ht₂_low
  obtain ⟨W_bel_high, W_high, C_bot_h, C_top_h, hWbh_open, -, -, hWh_open, hWh_conn, hWh_sub,
    hW_disj_h, -, hCth_conn, hCbh_disj, hCth_disj, hcov_sph_h, hCbh_neg, -, -, -, hCth1, -,
    hcov_h, -, hfr_Wh, hnot_Wbh, hnot_Wh⟩ :=
    thinSlab_disk_cut_at_angles hp hN hε_pos hε_milli hC₂ hscale base ht₁_high ht₂_high
  set U_low := W_low \ closure Core
  set U_high := W_high \ closure Core
  have hUl_open : IsOpen U_low := hWl_open.sdiff isClosed_closure
  have hUh_open : IsOpen U_high := hWh_open.sdiff isClosed_closure
  have hside_l := thinSlab_cut_radial_side hp hε_pos hε_milli hN hC₂ hscale base ht₁_low ht₂_low
    hWl_open hWal_open hW_disj_l hcov_l hnot_Wl hnot_Wal
  have hside_h := thinSlab_cut_radial_side hp hε_pos hε_milli hN hC₂ hscale base ht₁_high ht₂_high
    hWbh_open hWh_open hW_disj_h hcov_h hnot_Wbh hnot_Wh
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  obtain ⟨hdisj_Ul_E, hdisj_Uh_E, hfr_Ul_D, hfr_Uh_D⟩ :=
    thinSlab_disk_split_disj_E hp hN hε_pos hε_milli hC₂ hscale base
      hWl_open hWl_sub hW_disj_l (hfr_Wl.trans (union_subset_union_right _ (image_subset_range _ _)))
      hWh_open hWh_sub hW_disj_h (hfr_Wh.trans (union_subset_union_right _ (image_subset_range _ _)))
      hside_l.2.1 hside_l.2.2.2 hside_h.1 hside_h.2.2.1
  obtain ⟨hg_bot_Ul, hΨ₂_bot_Ul, hg_top_Uh, hΨ₂_top_Uh⟩ :=
    thinSlab_disk_split_buf_in hp hN hε_pos hε_milli hC₂ hscale base
      hWl_open hWh_open hside_l.1 hside_l.2.2.1 hside_h.2.1 hside_h.2.2.2 hfr_Ul_D hfr_Uh_D
  have hUl_below_sep := thinSlab_U_low_below_sep hp hε_pos hε_milli hN hC₂ hscale base
    hWl_open hWl_sub hCbl_conn hCbl_disj hCbl1 hfr_Wl hdisj_Ul_E
  have hUh_above_sep := thinSlab_U_high_above_sep hp hε_pos hε_milli hN hC₂ hscale base
    hWh_open hWh_sub hCth_conn hCth_disj hCth1 hfr_Wh hdisj_Uh_E
  have hUl_ord : ∀ q ∈ U_low, 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4),
        spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w →
        ds.L_norm (Y q - Y y) 2 < ds.u_norm w := fun q hq hgt3 w hw hproj => by
    have hqD : q ∈ base.D := hWl_sub hq.1
    exact thinSlab_below_sep_implies_below_g_inner2 hp hε_pos hε_milli hN hC₂ hscale ds
      (base.D_cl_sub_V (subset_closure hqD))
      (fun h => disjoint_left.mp hdisj_Ul_E hq (Or.inl h)) (fun h => disjoint_left.mp hdisj_Ul_E hq (Or.inr h))
      hgt3 ((mem_ball.mp (base.D_maps hqD)).trans (by linarith only [base.R_out_mem.2, hs_pos]))
      (hUl_below_sep q hq hgt3) hw hproj
  have hUh_ord : ∀ q ∈ U_high, 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4),
        spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = Complex.exp w →
        ds.u_norm w < ds.L_norm (Y q - Y y) 2 := fun q hq hgt3 w hw hproj => by
    have hqD : q ∈ base.D := hWh_sub hq.1
    exact thinSlab_above_sep_implies_above_g_inner2 hp hε_pos hε_milli hN hC₂ hscale ds
      (base.D_cl_sub_V (subset_closure hqD))
      (fun h => disjoint_left.mp hdisj_Uh_E hq (Or.inl h)) (fun h => disjoint_left.mp hdisj_Uh_E hq (Or.inr h))
      hgt3 ((mem_ball.mp (base.D_maps hqD)).trans (by linarith only [base.R_out_mem.2, hs_pos]))
      (hUh_above_sep q hq hgt3) hw hproj
  have hsep_abs_le : ∀ (θ₀ : ℝ), g.α < θ₀ → θ₀ + 4 * Real.pi < g.α + 2 * Real.pi * (N : ℝ) →
      ∀ q : M, |thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ₀ q| ≤
        (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))‖ := by
    intro θ₀ hθ₀_lo hθ₀_hi q
    set z := spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))
    set χ : ℝ := max 0 (min 1 ((2 * ‖z‖ - s) / s))
    set r_cl : ℝ := max s (min ‖z‖ (R_loc / (4 * C₂)))
    set τ : ℝ := Complex.arg (z * Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I)))
    have hχ_nn : 0 ≤ χ := le_max_left _ _
    have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hr_lo : s / 4 < r_cl := (by linarith only [hs_pos] : s / 4 < s).trans_le (le_max_left _ _)
    have hr_hi : r_cl < R_loc / (2 * C₂) :=
      (max_le (by linarith only [hs_out4, hs_pos]) (min_le_right _ _)).trans_lt
        (by linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])
    have hr_sub : |r_cl - s| ≤ ‖z‖ := by
      have hge : s ≤ r_cl := le_max_left _ _
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      rcases max_choice s (min ‖z‖ (R_loc / (4 * C₂))) with hEq | hEq
      · dsimp only [r_cl]; rw [hEq, sub_self]; exact norm_nonneg z
      · dsimp only [r_cl]; rw [hEq]; linarith only [min_le_left ‖z‖ (R_loc / (4 * C₂)), hs_pos]
    have hτ_lo : -Real.pi ≤ τ := (Complex.neg_pi_lt_arg _).le
    have hτ_hi : τ ≤ Real.pi := Complex.arg_le_pi _
    have hu1 := htight.1 r_cl ⟨hr_lo, hr_hi⟩ (θ₀ + Real.pi + τ + 2 * Real.pi)
      ⟨by linarith only [hθ₀_lo, hτ_lo, Real.pi_pos], by linarith only [hθ₀_hi, hτ_hi, Real.pi_pos]⟩
    have hu2 := htight.1 r_cl ⟨hr_lo, hr_hi⟩ (θ₀ + Real.pi + τ)
      ⟨by linarith only [hθ₀_lo, hτ_lo, Real.pi_pos], by linarith only [hθ₀_hi, hτ_hi, Real.pi_pos]⟩
    have hw1_nn : 0 ≤ (Real.pi - τ) / (2 * Real.pi) := div_nonneg (by linarith only [hτ_hi]) (by positivity)
    have hw2_nn : 0 ≤ (τ + Real.pi) / (2 * Real.pi) := div_nonneg (by linarith only [hτ_lo]) (by positivity)
    have hw_sum : (Real.pi - τ) / (2 * Real.pi) + (τ + Real.pi) / (2 * Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    set B : ℝ := (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖z‖
    have hform : |thinSlabSepFormula ds.u_norm θ₀ r_cl τ| ≤ B := by
      calc |thinSlabSepFormula ds.u_norm θ₀ r_cl τ|
          ≤ |(Real.pi - τ) / (2 * Real.pi) * ds.u_norm ((Real.log r_cl : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I)| +
            |(τ + Real.pi) / (2 * Real.pi) * ds.u_norm ((Real.log r_cl : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I)| := abs_add_le _ _
        _ = (Real.pi - τ) / (2 * Real.pi) * |ds.u_norm ((Real.log r_cl : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I)| +
            (τ + Real.pi) / (2 * Real.pi) * |ds.u_norm ((Real.log r_cl : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw1_nn, abs_of_nonneg hw2_nn]
        _ ≤ (Real.pi - τ) / (2 * Real.pi) * B + (τ + Real.pi) / (2 * Real.pi) * B :=
              add_le_add (mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith only [hu1, hr_sub]) hw1_nn)
                (mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith only [hu2, hr_sub]) hw2_nn)
        _ = B := by rw [← add_mul, hw_sum, one_mul]
    change |χ * thinSlabSepFormula ds.u_norm θ₀ r_cl τ| ≤ B
    rw [abs_mul, abs_of_nonneg hχ_nn]
    exact (mul_le_mul hχ_le1 hform (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hUl_ht : ∀ q ∈ U_low, 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ds.L_norm (Y q - Y y) 2 ≤
        (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))‖ := fun q hq hgt3 => by
    have hN5 : ((N - 5 : ℕ) : ℝ) + 5 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 5 ≤ N)
    have h1 := hUl_below_sep q hq hgt3
    have h2 := hsep_abs_le (g.α + 2 * Real.pi * ((N - 5 : ℕ) : ℝ))
      (by nlinarith only [hN24, hN5, Real.pi_pos]) (by nlinarith only [hN5, Real.pi_pos]) q
    exact h1.trans ((le_abs_self _).trans h2)
  have hUh_ht : ∀ q ∈ U_high, 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      -((175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))‖) ≤
        ds.L_norm (Y q - Y y) 2 := fun q hq hgt3 => by
    have h1 := hUh_above_sep q hq hgt3
    have h2 := hsep_abs_le (g.α + 6 * Real.pi)
      (by linarith only [Real.pi_pos]) (by nlinarith only [hN24, Real.pi_pos]) q
    linarith only [h1, (abs_le.mp h2).1]
  have hann := thinSlab_annulus_decomp_aux hp hN hε_pos hε_milli hC₂ hscale base
    hWl_open hWh_open hcov_sph_l hCtl_pos hCbh_disj hcov_sph_h hCbh_neg
    hcov_l hfr_Wl hnot_Wal hcov_h hfr_Wh hnot_Wbh hside_l.1 hside_l.2.2.1 hside_h.2.1 hside_h.2.2.2
  exact ⟨{
    W_low := W_low, W_high := W_high, U_low := U_low, U_high := U_high,
    U_low_eq := rfl, U_high_eq := rfl, W_low_open := hWl_open, W_high_open := hWh_open,
    W_low_conn := hWl_conn, W_high_conn := hWh_conn,
    U_low_open := hUl_open, U_high_open := hUh_open, W_low_sub_D := hWl_sub, W_high_sub_D := hWh_sub,
    disj_U_low_E := hdisj_Ul_E, disj_U_high_E := hdisj_Uh_E,
    frontier_U_low_in_D := hfr_Ul_D, frontier_U_high_in_D := hfr_Uh_D,
    g_bot_in_U_low := hg_bot_Ul, Ψ₂_bot_in_U_low := hΨ₂_bot_Ul,
    g_top_in_U_high := hg_top_Uh, Ψ₂_top_in_U_high := hΨ₂_top_Uh,
    U_low_below_g_inner2 := hUl_ord, U_high_above_g_inner2 := hUh_ord,
    U_low_height_le := hUl_ht, U_high_height_ge := hUh_ht,
    annulus_decomp := hann
  }⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_propII13_disk_split
