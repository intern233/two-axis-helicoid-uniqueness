import TwoAxisHelicoid.ThinSlabPropII13DiskCore
import TwoAxisHelicoid.PStarDirectT5Assembly

/-!
# Thin-slab CM IV Prop II.1.3 exact 3-way annulus decomposition

Proves `thinSlab_annulus_decomp_aux`: every point `q ∈ base.D` with `2 * s < dist (X q) (X y)`
lies in `U_low ∪ U_high ∪ g.Ψ(K₁) ∪ ds.Ψ₂(K₂)` via `pstar_c2_no_hovering_cap_outside_ball`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 2. Exact 3-way annulus decomposition helper -/

theorem thinSlab_annulus_decomp_aux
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
    {C_bot_l C_top_l C_bot_h C_top_h : Set (sphere (0 : ℂ) 1)}
    (hWl_open : IsOpen W_low) (hWh_open : IsOpen W_high)
    (hcov_sph_l : base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∪
      C_bot_l ∪ C_top_l = univ)
    (hCtl_pos : ∀ z ∈ C_top_l, 0 < base.F_mid z)
    (hCbh_disj : Disjoint C_bot_h (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)))
    (hcov_sph_h : base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∪
      C_bot_h ∪ C_top_h = univ)
    (hCbh_neg : ∀ z ∈ C_bot_h, base.F_mid z < 0)
    (hcov_l : base.D \ ((fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)))) ⊆ W_low ∪ W_abv_low)
    (hfr_Wl : frontier W_low ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
        C_bot_l ∪ base.τ₂ '' Icc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)))
    (hnot_Wal : ∀ z ∈ base.τ₁ '' Ioc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
      C_bot_l ∪ base.τ₂ '' Ioc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      (base.eC z).1 ∉ closure W_abv_low)
    (hcov_h : base.D \ ((fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi))) ⊆ W_bel_high ∪ W_high)
    (hfr_Wh : frontier W_high ⊆
      (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
        Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi) ∪
        C_top_h ∪ base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi)))
    (hnot_Wbh : ∀ z ∈ base.τ₁ '' Ico (g.α + Real.pi) (g.α + 2 * Real.pi) ∪
      C_top_h ∪ base.τ₂ '' Ico (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi),
      (base.eC z).1 ∉ closure W_bel_high)
    (hg_bot : ∀ θ ∈ Ioc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_low)
    (hΨ₂_bot : ∀ θ ∈ Ioc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_low)
    (hg_top : ∀ θ ∈ Ico (g.α + Real.pi) (g.α + 2 * Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_high)
    (hΨ₂_top : ∀ θ ∈ Ico (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_high) :
    ∀ q ∈ base.D, 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      q ∈ W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ∨
      q ∈ W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
        ∃ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
          q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∨
      (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
        ∃ θ ∈ Icc (ds.α₂ + 2 * Real.pi) (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
          q = ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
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
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  set Core := thinSlabExtrinsicBallComponent Y V y (2 * s)
  set t₁_low := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)
  set t₂_low := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)
  set t₁_high := g.α + 2 * Real.pi
  set t₂_high := ds.α₂ + 2 * Real.pi
  have ht₁_low : t₁_low ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], by dsimp [t₁_low]; nlinarith only [hN1, Real.pi_pos]⟩
  have ht₂_low : t₂_low ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_low]; nlinarith only [hN21, Real.pi_pos], by dsimp [t₂_low]; nlinarith only [hN3, Real.pi_pos]⟩
  have ht₁_high : t₁_high ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_high]; linarith only [Real.pi_pos], by dsimp [t₁_high]; nlinarith only [hN24, Real.pi_pos]⟩
  have ht₂_high : t₂_high ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_high]; linarith only [Real.pi_pos], by dsimp [t₂_high]; nlinarith only [hN22, Real.pi_pos]⟩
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
  have hmg₂_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  have hnot_clCore : ∀ {q : M}, 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      q ∉ closure Core := by
    intro q hgt hcl
    have hsub : closure Core ⊆ {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
      closure_minimal (fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
    have h1 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s := hsub hcl
    linarith only [h1, hgt]
  let K₁ : Set ℂ := {w : ℂ | Real.log ((4 / 5 : ℝ) * s) ≤ w.re ∧ w.re ≤ Real.log (R_loc / (3 * C₂)) ∧
    t₁_high ≤ w.im ∧ w.im ≤ t₁_low}
  let K₂ : Set ℂ := {w : ℂ | Real.log ((4 / 5 : ℝ) * s) ≤ w.re ∧ w.re ≤ Real.log (R_loc / (4 * C₂) - s / 4) ∧
    t₂_high ≤ w.im ∧ w.im ≤ t₂_low}
  have hK₁_sub : K₁ ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans_le hw.1,
     hw.2.1.trans_lt (Real.log_lt_log (div_pos hR_pos (by positivity)) hR3_lt2),
     by have h1 := hw.2.2.1; dsimp only [t₁_high] at h1; linarith only [h1, Real.pi_pos],
     by have h2 := hw.2.2.2; dsimp only [t₁_low] at h2; nlinarith only [h2, hN1, Real.pi_pos]⟩
  have hK₂_sub : K₂ ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans_le hw.1,
     hw.2.1.trans_lt (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) (by linarith only [hs_pos])),
     by have h1 := hw.2.2.1; dsimp only [t₂_high] at h1; linarith only [h1, Real.pi_pos],
     by have h2 := hw.2.2.2; dsimp only [t₂_low] at h2; nlinarith only [h2, hN3, Real.pi_pos]⟩
  have hK₁_comp : IsCompact K₁ := by
    have hEq : K₁ = Complex.equivRealProdCLM.symm '' (Icc (Real.log ((4 / 5 : ℝ) * s)) (Real.log (R_loc / (3 * C₂))) ×ˢ Icc t₁_high t₁_low) := by
      ext w; constructor
      · intro hw; exact ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha.1, by simpa using ha.2, by simpa using hb.1, by simpa using hb.2⟩
    rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK₂_comp : IsCompact K₂ := by
    have hEq : K₂ = Complex.equivRealProdCLM.symm '' (Icc (Real.log ((4 / 5 : ℝ) * s)) (Real.log (R_loc / (4 * C₂) - s / 4)) ×ˢ Icc t₂_high t₂_low) := by
      ext w; constructor
      · intro hw; exact ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha.1, by simpa using ha.2, by simpa using hb.1, by simpa using hb.2⟩
    rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hgK₁_cl : IsClosed (g.Ψ '' K₁) := (hK₁_comp.image_of_continuousOn (ds.mg_norm.continuous.mono hK₁_sub)).isClosed
  have hΨ₂K₂_cl : IsClosed (ds.Ψ₂ '' K₂) := (hK₂_comp.image_of_continuousOn (hmg₂_norm.continuous.mono hK₂_sub)).isClosed
  let O : Set M := {q ∈ base.D | 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))} \
    (closure W_low ∪ closure W_high ∪ g.Ψ '' K₁ ∪ ds.Ψ₂ '' K₂)
  have hO_open : IsOpen O :=
    (base.D_open.inter (isOpen_lt continuous_const ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const))).sdiff
      (((isClosed_closure.union isClosed_closure).union hgK₁_cl).union hΨ₂K₂_cl)
  have hO_sub_D : O ⊆ base.D := fun _ h => h.1.1
  have hO_comp : IsCompact (closure O) := base.D_compact.of_isClosed_subset isClosed_closure (closure_mono hO_sub_D)
  have hO_sub_Wal : O ⊆ W_abv_low := fun q hq => by
    have h1 : q ∈ base.D \ ((fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁_low : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁_low) ∪
        Core ∪ (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂_low : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂_low)) := by
      refine ⟨hq.1.1, ?_⟩
      rintro ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩)
      · exact hq.2 (Or.inl (Or.inr ⟨(Real.log ρ : ℂ) + (t₁_low : ℂ) * I,
          ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
           by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₁_spec t₁_low ht₁_low).2.1.le),
           by simp; dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], by simp⟩, rfl⟩))
      · exact hnot_clCore hq.1.2 (subset_closure hc)
      · exact hq.2 (Or.inr ⟨(Real.log ρ : ℂ) + (t₂_low : ℂ) * I,
          ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
           by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₂_spec t₂_low ht₂_low).2.1.le),
           by simp; dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos], by simp⟩, rfl⟩)
    rcases hcov_l h1 with hL | hR
    · exact absurd (subset_closure hL) (fun h => hq.2 (Or.inl (Or.inl (Or.inl h))))
    · exact hR
  have hO_sub_Wbh : O ⊆ W_bel_high := fun q hq => by
    have h1 : q ∈ base.D \ ((fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁_high : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁_high) ∪
        Core ∪ (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂_high : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂_high)) := by
      refine ⟨hq.1.1, ?_⟩
      rintro ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩)
      · exact hq.2 (Or.inl (Or.inr ⟨(Real.log ρ : ℂ) + (t₁_high : ℂ) * I,
          ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
           by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₁_spec t₁_high ht₁_high).2.1.le),
           by simp, by simp; dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos]⟩, rfl⟩))
      · exact hnot_clCore hq.1.2 (subset_closure hc)
      · exact hq.2 (Or.inr ⟨(Real.log ρ : ℂ) + (t₂_high : ℂ) * I,
          ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
           by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₂_spec t₂_high ht₂_high).2.1.le),
           by simp, by simp; dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos]⟩, rfl⟩)
    rcases hcov_h h1 with hL | hR
    · exact hL
    · exact absurd (subset_closure hR) (fun h => hq.2 (Or.inl (Or.inl (Or.inr h))))
  have hY_norm_emb : IsClosedEmbedding (fun q => ds.L_norm (Y q - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart (fun p => ds.L_norm (Y p - Y y)) (chartAt ℂ q) := fun q z hz => by
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ ((fun p => ds.L_norm (Y p - Y y)) ∘ (chartAt ℂ q).symm) z =
        ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (ds.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact ds.L_norm.injective.comp hinj
  have hgK₁_not_clO : ∀ q ∈ g.Ψ '' K₁,
      2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) → q ∉ closure O := by
    rintro _ ⟨w, hwK, rfl⟩ hgt2 hclO
    have hw_full := hK₁_sub hwK
    set ρ := Real.exp w.re
    have hρ_pos : 0 < ρ := Real.exp_pos w.re
    have hρ_gt : (4 / 5 : ℝ) * s < ρ := by
      by_contra hle; push Not at hle
      have hu := htight.1 ρ ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw_full.1,
        by rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw_full.2.1⟩
        w.im ⟨hw_full.2.2.1, hw_full.2.2.2⟩
      have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      rw [hw_eq] at hu
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hle, hs_pos]⟩
      have hu_sq : ds.u_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_g_eq ds hw_full
      have h2sq : (2 * s) ^ 2 < dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ w))) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt2
      nlinarith only [hsq, hu_sq, h2sq, hle, hρ_pos, hs_pos]
    have hρ_lt : ρ < R_loc / (3 * C₂) := by
      have hclD : g.Ψ w ∈ closure base.D := closure_mono hO_sub_D hclO
      have hleR : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ≤ base.R_out :=
        closure_minimal (fun p hp => (mem_ball.mp (base.D_maps hp)).le)
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hclD
      have hsq := thinSlab_dist_sq_g_eq ds hw_full
      have hleR_sq : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 ≤ base.R_out ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hleR 2
      have hρ_leR : ρ ≤ base.R_out := by
        nlinarith only [hsq, sq_nonneg (ds.u_norm w), hleR_sq, hρ_pos, base.R_out_mem.1, hs_out4, hs_pos]
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      linarith only [hρ_leR, base.R_out_mem.2, hpos, hs_pos,
        show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
    let U_w : Set ℂ := {z : ℂ | Real.log ((4 / 5 : ℝ) * s) < z.re ∧ z.re < Real.log (R_loc / (3 * C₂)) ∧
      g.α + Real.pi < z.im ∧ z.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi}
    have hUw_open : IsOpen U_w := by
      have hEq : U_w = ({z : ℂ | Real.log ((4 / 5 : ℝ) * s) < z.re} ∩ {z : ℂ | z.re < Real.log (R_loc / (3 * C₂))}) ∩
          ({z : ℂ | g.α + Real.pi < z.im} ∩ {z : ℂ | z.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi}) := by
        ext z; simp [U_w, and_assoc]
      rw [hEq]
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
    have hUw_sub : U_w ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (div_pos hR_pos (by positivity)) hR3_lt2),
       by linarith only [hz.2.2.1, Real.pi_pos], by linarith only [hz.2.2.2, Real.pi_pos]⟩
    have hw_Uw : w ∈ U_w :=
      ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) hρ_gt,
       by rw [← Real.log_exp w.re]; exact Real.log_lt_log hρ_pos hρ_lt,
       by have h1 := hwK.2.2.1; dsimp only [t₁_high] at h1; linarith only [h1, Real.pi_pos],
       by have h2 := hwK.2.2.2; dsimp only [t₁_low] at h2; nlinarith only [h2, hN1, Real.pi_pos]⟩
    have him_open : IsOpen (g.Ψ '' U_w) :=
      thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hUw_open (ds.mg_norm.continuous.mono hUw_sub)
        (fun z hz => ⟨ds.mg_norm.graph z (hUw_sub hz), ds.mg_norm.smooth z (hUw_sub hz)⟩)
    obtain ⟨p, ⟨z, hz, rfl⟩, hpO⟩ := mem_closure_iff.mp hclO (g.Ψ '' U_w) him_open ⟨w, hw_Uw, rfl⟩
    by_cases h1 : z.im < t₁_high
    · set rz := Real.exp z.re
      have hz_eq : (Real.log rz : ℂ) + (z.im : ℂ) * I = z := by rw [Real.log_exp]; exact Complex.re_add_im z
      have hrz_ge : (4 / 5 : ℝ) * s ≤ rz := (Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_lt_exp.mpr hz.1).le
      have hrz_le : rz ≤ R_loc / (3 * C₂) :=
        (Real.exp_log (div_pos hR_pos (by positivity) : (0 : ℝ) < R_loc / (3 * C₂)) ▸ Real.exp_lt_exp.mpr hz.2.1).le
      have hθ_cc : z.im ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) := ⟨hz.2.2.1.le, hz.2.2.2.le⟩
      have hrz_lt : rz < base.rStar₁ z.im := (base.rStar₁_lt_iff z.im hθ_cc rz ⟨hrz_ge, hrz_le⟩).mp (by
        have hsq := thinSlab_dist_sq_g_eq ds (hUw_sub hz); rw [hz_eq, ← hsq]
        exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ z))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4])
          (mem_ball.mp (base.D_maps hpO.1.1)))
      have hmem := hg_top z.im ⟨hz.2.2.1.le, h1⟩ rz ⟨hrz_ge, hrz_lt⟩ (fun hc => hnot_clCore hpO.1.2 (subset_closure (hz_eq ▸ hc)))
      rw [hz_eq] at hmem; exact hpO.2 (Or.inl (Or.inl (Or.inr (subset_closure hmem))))
    · by_cases h2 : t₁_low < z.im
      · set rz := Real.exp z.re
        have hz_eq : (Real.log rz : ℂ) + (z.im : ℂ) * I = z := by rw [Real.log_exp]; exact Complex.re_add_im z
        have hrz_ge : (4 / 5 : ℝ) * s ≤ rz := (Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_lt_exp.mpr hz.1).le
        have hrz_le : rz ≤ R_loc / (3 * C₂) :=
          (Real.exp_log (div_pos hR_pos (by positivity) : (0 : ℝ) < R_loc / (3 * C₂)) ▸ Real.exp_lt_exp.mpr hz.2.1).le
        have hθ_cc : z.im ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) := ⟨hz.2.2.1.le, hz.2.2.2.le⟩
        have hrz_lt : rz < base.rStar₁ z.im := (base.rStar₁_lt_iff z.im hθ_cc rz ⟨hrz_ge, hrz_le⟩).mp (by
          have hsq := thinSlab_dist_sq_g_eq ds (hUw_sub hz); rw [hz_eq, ← hsq]
          exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ z))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4])
            (mem_ball.mp (base.D_maps hpO.1.1)))
        have hmem := hg_bot z.im ⟨h2, hz.2.2.2.le⟩ rz ⟨hrz_ge, hrz_lt⟩ (fun hc => hnot_clCore hpO.1.2 (subset_closure (hz_eq ▸ hc)))
        rw [hz_eq] at hmem; exact hpO.2 (Or.inl (Or.inl (Or.inl (subset_closure hmem))))
      · push Not at h1 h2
        exact hpO.2 (Or.inl (Or.inr ⟨z, ⟨hz.1.le, hz.2.1.le, h1, h2⟩, rfl⟩))
  have hΨ₂K₂_not_clO : ∀ q ∈ ds.Ψ₂ '' K₂,
      2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) → q ∉ closure O := by
    rintro _ ⟨w, hwK, rfl⟩ hgt2 hclO
    have hw_full := hK₂_sub hwK
    set ρ := Real.exp w.re
    have hρ_pos : 0 < ρ := Real.exp_pos w.re
    have hρ_gt : (4 / 5 : ℝ) * s < ρ := by
      by_contra hle; push Not at hle
      have hu := htight.2 w (hreg₂_sub_ext _ hw_full)
      have habs : |ρ - s| ≤ s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hle, hs_pos]⟩
      have hu_sq : ds.u₂_norm w ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hw_full)
      have h2sq : (2 * s) ^ 2 < dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ w))) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt2
      nlinarith only [hsq, hu_sq, h2sq, hle, hρ_pos, hs_pos]
    have hρ_lt : ρ < R_loc / (4 * C₂) - s / 4 := by
      have hclD : ds.Ψ₂ w ∈ closure base.D := closure_mono hO_sub_D hclO
      have hleR : dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ≤ base.R_out :=
        closure_minimal (fun p hp => (mem_ball.mp (base.D_maps hp)).le)
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hclD
      have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hw_full)
      have hleR_sq : dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 ≤ base.R_out ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hleR 2
      have hρ_leR : ρ ≤ base.R_out := by
        nlinarith only [hsq, sq_nonneg (ds.u₂_norm w), hleR_sq, hρ_pos, base.R_out_mem.1, hs_out4, hs_pos]
      linarith only [hρ_leR, base.R_out_mem.2, hs_pos]
    let U_w : Set ℂ := {z : ℂ | Real.log ((4 / 5 : ℝ) * s) < z.re ∧ z.re < Real.log (R_loc / (4 * C₂) - s / 4) ∧
      ds.α₂ + Real.pi / 2 < z.im ∧ z.im < ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2}
    have hUw_open : IsOpen U_w := by
      have hEq : U_w = ({z : ℂ | Real.log ((4 / 5 : ℝ) * s) < z.re} ∩ {z : ℂ | z.re < Real.log (R_loc / (4 * C₂) - s / 4)}) ∩
          ({z : ℂ | ds.α₂ + Real.pi / 2 < z.im} ∩ {z : ℂ | z.im < ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2}) := by
        ext z; simp [U_w, and_assoc]
      rw [hEq]
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
    have hUw_sub : U_w ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) (by linarith only [hs_pos])),
       by linarith only [hz.2.2.1, Real.pi_pos], by linarith only [hz.2.2.2, Real.pi_pos]⟩
    have hw_Uw : w ∈ U_w :=
      ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) hρ_gt,
       by rw [← Real.log_exp w.re]; exact Real.log_lt_log hρ_pos hρ_lt,
       by have h1 := hwK.2.2.1; dsimp only [t₂_high] at h1; linarith only [h1, Real.pi_pos],
       by have h2 := hwK.2.2.2; dsimp only [t₂_low] at h2; nlinarith only [h2, hN3, Real.pi_pos]⟩
    have him_open : IsOpen (ds.Ψ₂ '' U_w) :=
      thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hUw_open (hmg₂_norm.continuous.mono hUw_sub)
        (fun z hz => ⟨hmg₂_norm.graph z (hUw_sub hz), hmg₂_norm.smooth z (hUw_sub hz)⟩)
    obtain ⟨p, ⟨z, hz, rfl⟩, hpO⟩ := mem_closure_iff.mp hclO (ds.Ψ₂ '' U_w) him_open ⟨w, hw_Uw, rfl⟩
    by_cases h1 : z.im < t₂_high
    · set rz := Real.exp z.re
      have hz_eq : (Real.log rz : ℂ) + (z.im : ℂ) * I = z := by rw [Real.log_exp]; exact Complex.re_add_im z
      have hrz_ge : (4 / 5 : ℝ) * s ≤ rz := (Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_lt_exp.mpr hz.1).le
      have hrz_le : rz ≤ R_loc / (4 * C₂) - s / 4 :=
        (Real.exp_log (by linarith only [hs_out4, hs_pos] : (0 : ℝ) < R_loc / (4 * C₂) - s / 4) ▸ Real.exp_lt_exp.mpr hz.2.1).le
      have hθ_cc : z.im ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) := ⟨hz.2.2.1.le, hz.2.2.2.le⟩
      have hrz_lt : rz < base.rStar₂ z.im := (base.rStar₂_lt_iff z.im hθ_cc rz ⟨hrz_ge, hrz_le⟩).mp (by
        have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ (hUw_sub hz)); rw [hz_eq, ← hsq]
        exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ z))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4])
          (mem_ball.mp (base.D_maps hpO.1.1)))
      have hmem := hΨ₂_top z.im ⟨hz.2.2.1.le, h1⟩ rz ⟨hrz_ge, hrz_lt⟩ (fun hc => hnot_clCore hpO.1.2 (subset_closure (hz_eq ▸ hc)))
      rw [hz_eq] at hmem; exact hpO.2 (Or.inl (Or.inl (Or.inr (subset_closure hmem))))
    · by_cases h2 : t₂_low < z.im
      · set rz := Real.exp z.re
        have hz_eq : (Real.log rz : ℂ) + (z.im : ℂ) * I = z := by rw [Real.log_exp]; exact Complex.re_add_im z
        have hrz_ge : (4 / 5 : ℝ) * s ≤ rz := (Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_lt_exp.mpr hz.1).le
        have hrz_le : rz ≤ R_loc / (4 * C₂) - s / 4 :=
          (Real.exp_log (by linarith only [hs_out4, hs_pos] : (0 : ℝ) < R_loc / (4 * C₂) - s / 4) ▸ Real.exp_lt_exp.mpr hz.2.1).le
        have hθ_cc : z.im ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) := ⟨hz.2.2.1.le, hz.2.2.2.le⟩
        have hrz_lt : rz < base.rStar₂ z.im := (base.rStar₂_lt_iff z.im hθ_cc rz ⟨hrz_ge, hrz_le⟩).mp (by
          have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ (hUw_sub hz)); rw [hz_eq, ← hsq]
          exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ z))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4])
            (mem_ball.mp (base.D_maps hpO.1.1)))
        have hmem := hΨ₂_bot z.im ⟨h2, hz.2.2.2.le⟩ rz ⟨hrz_ge, hrz_lt⟩ (fun hc => hnot_clCore hpO.1.2 (subset_closure (hz_eq ▸ hc)))
        rw [hz_eq] at hmem; exact hpO.2 (Or.inl (Or.inl (Or.inl (subset_closure hmem))))
      · push Not at h1 h2
        exact hpO.2 (Or.inr ⟨z, ⟨hz.1.le, hz.2.1.le, h1, h2⟩, rfl⟩)
  have hO_empty : O = ∅ := by
    refine pstar_c2_no_hovering_cap_outside_ball d.closedEmbedding.continuous d.regular d.minimal
      hO_open hO_comp (coordinateToEuclidean (Y y)) (r_in := 2 * s) (fun _ h => h.1.2) ?_
    intro q hqfr
    by_contra hgt2; push Not at hgt2
    have hq_clO : q ∈ closure O := hqfr.1
    have hq_notO : q ∉ O := fun h => hqfr.2 (hO_open.interior_eq.symm ▸ h)
    have hq_clD : q ∈ closure base.D := closure_mono hO_sub_D hq_clO
    by_cases hqD : q ∈ base.D
    · have hmem_excl : q ∈ closure W_low ∪ closure W_high ∪ g.Ψ '' K₁ ∪ ds.Ψ₂ '' K₂ := by
        by_contra hnot; exact hq_notO ⟨⟨hqD, hgt2⟩, hnot⟩
      rcases hmem_excl with ((hcl_l | hcl_h) | hK1) | hK2
      · by_cases hW : q ∈ W_low
        · exact absurd (mem_closure_iff.mp hq_clO W_low hWl_open hW) (by rintro ⟨p, hpW, hpO⟩; exact hpO.2 (Or.inl (Or.inl (Or.inl (subset_closure hpW)))))
        · have hfrW : q ∈ frontier W_low := ⟨hcl_l, by rwa [hWl_open.interior_eq]⟩
          rcases hfr_Wl hfrW with ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩) | ⟨z, _, rfl⟩
          · exact hgK₁_not_clO _ ⟨(Real.log ρ : ℂ) + (t₁_low : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
               by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₁_spec t₁_low ht₁_low).2.1.le),
               by simp; dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], by simp⟩, rfl⟩ hgt2 hq_clO
          · exact hnot_clCore hgt2 (subset_closure hc)
          · exact hΨ₂K₂_not_clO _ ⟨(Real.log ρ : ℂ) + (t₂_low : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
               by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₂_spec t₂_low ht₂_low).2.1.le),
               by simp; dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos], by simp⟩, rfl⟩ hgt2 hq_clO
          · exact (mem_ball.mp (base.D_maps hqD)).ne (base.D_fr_sphere _ (base.eC z).2)
      · by_cases hW : q ∈ W_high
        · exact absurd (mem_closure_iff.mp hq_clO W_high hWh_open hW) (by rintro ⟨p, hpW, hpO⟩; exact hpO.2 (Or.inl (Or.inl (Or.inr (subset_closure hpW)))))
        · have hfrW : q ∈ frontier W_high := ⟨hcl_h, by rwa [hWh_open.interior_eq]⟩
          rcases hfr_Wh hfrW with ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩) | ⟨z, _, rfl⟩
          · exact hgK₁_not_clO _ ⟨(Real.log ρ : ℂ) + (t₁_high : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
               by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₁_spec t₁_high ht₁_high).2.1.le),
               by simp, by simp; dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos]⟩, rfl⟩ hgt2 hq_clO
          · exact hnot_clCore hgt2 (subset_closure hc)
          · exact hΨ₂K₂_not_clO _ ⟨(Real.log ρ : ℂ) + (t₂_high : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) hρ.1,
               by simp; exact Real.log_le_log (by linarith only [hρ.1, hs_pos]) (hρ.2.trans (base.rStar₂_spec t₂_high ht₂_high).2.1.le),
               by simp, by simp; dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos]⟩, rfl⟩ hgt2 hq_clO
          · exact (mem_ball.mp (base.D_maps hqD)).ne (base.D_fr_sphere _ (base.eC z).2)
      · exact hgK₁_not_clO q hK1 hgt2 hq_clO
      · exact hΨ₂K₂_not_clO q hK2 hgt2 hq_clO
    · have hq_frD : q ∈ frontier base.D := ⟨hq_clD, by rwa [base.D_open.interior_eq]⟩
      let z := base.eC.symm ⟨q, hq_frD⟩
      have hqz : (base.eC z).1 = q := congrArg Subtype.val (base.eC.apply_symm_apply ⟨q, hq_frD⟩)
      have hz_cov : z ∈ base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
          base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∪
          C_bot_h ∪ C_top_h := by rw [hcov_sph_h]; trivial
      rcases hz_cov with ((⟨θ, hθ, hEq⟩ | ⟨θ, hθ, hEq⟩) | hz_Cb) | hz_Ct
      · by_cases h1 : θ < t₁_high
        · exact hnot_Wbh z (Or.inl (Or.inl ⟨θ, ⟨hθ.1, h1⟩, hEq⟩)) (hqz.symm ▸ closure_mono hO_sub_Wbh hq_clO)
        · by_cases h2 : t₁_low < θ
          · exact hnot_Wal z (Or.inl (Or.inl ⟨θ, ⟨h2, hθ.2⟩, hEq⟩)) (hqz.symm ▸ closure_mono hO_sub_Wal hq_clO)
          · push Not at h1 h2
            have hq_eq : q = g.Ψ ((Real.log (base.rStar₁ θ) : ℂ) + (θ : ℂ) * I) := by
              rw [← hqz, ← hEq, base.τ₁_eq θ hθ]
            exact hgK₁_not_clO q ⟨(Real.log (base.rStar₁ θ) : ℂ) + (θ : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) (base.rStar₁_spec θ hθ).1.1.le,
               by simp; exact Real.log_le_log (by linarith only [(base.rStar₁_spec θ hθ).1.1, hs_pos]) (base.rStar₁_spec θ hθ).2.1.le,
               by simp; exact h1, by simp; exact h2⟩, hq_eq.symm⟩ hgt2 hq_clO
      · by_cases h1 : θ < t₂_high
        · exact hnot_Wbh z (Or.inr ⟨θ, ⟨hθ.1, h1⟩, hEq⟩) (hqz.symm ▸ closure_mono hO_sub_Wbh hq_clO)
        · by_cases h2 : t₂_low < θ
          · exact hnot_Wal z (Or.inr ⟨θ, ⟨h2, hθ.2⟩, hEq⟩) (hqz.symm ▸ closure_mono hO_sub_Wal hq_clO)
          · push Not at h1 h2
            have hq_eq : q = ds.Ψ₂ ((Real.log (base.rStar₂ θ) : ℂ) + (θ : ℂ) * I) := by
              rw [← hqz, ← hEq, base.τ₂_eq θ hθ]
            exact hΨ₂K₂_not_clO q ⟨(Real.log (base.rStar₂ θ) : ℂ) + (θ : ℂ) * I,
              ⟨by simp; exact Real.log_le_log (by positivity) (base.rStar₂_spec θ hθ).1.1.le,
               by simp; exact Real.log_le_log (by linarith only [(base.rStar₂_spec θ hθ).1.1, hs_pos]) (base.rStar₂_spec θ hθ).2.1.le,
               by simp; exact h1, by simp; exact h2⟩, hq_eq.symm⟩ hgt2 hq_clO
      · have hz_Cbl : z ∈ C_bot_l := by
          have hz_l : z ∈ base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
              base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∪
              C_bot_l ∪ C_top_l := by rw [hcov_sph_l]; trivial
          rcases hz_l with ((h1 | h2) | h3) | h4
          · exact absurd (Or.inl h1) (disjoint_left.mp hCbh_disj hz_Cb)
          · exact absurd (Or.inr h2) (disjoint_left.mp hCbh_disj hz_Cb)
          · exact h3
          · exfalso; linarith only [hCbh_neg z hz_Cb, hCtl_pos z h4]
        exact hnot_Wal z (Or.inl (Or.inr hz_Cbl)) (hqz.symm ▸ closure_mono hO_sub_Wal hq_clO)
      · exact hnot_Wbh z (Or.inl (Or.inr hz_Ct)) (hqz.symm ▸ closure_mono hO_sub_Wbh hq_clO)
  intro q hqD hgt2
  have hq_notO : q ∉ O := by rw [hO_empty]; exact notMem_empty q
  have hmem : q ∈ closure W_low ∪ closure W_high ∪ g.Ψ '' K₁ ∪ ds.Ψ₂ '' K₂ := by
    by_contra hnot; exact hq_notO ⟨⟨hqD, hgt2⟩, hnot⟩
  have hK1_to : ∀ w ∈ K₁, ∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)), ∃ θ ∈ Icc t₁_high t₁_low,
      g.Ψ w = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) := fun w hw =>
    ⟨Real.exp w.re,
      ⟨Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_le_exp.mpr hw.1,
       Real.exp_log (div_pos hR_pos (by positivity) : (0 : ℝ) < R_loc / (3 * C₂)) ▸ Real.exp_le_exp.mpr hw.2.1⟩,
      w.im, ⟨hw.2.2.1, hw.2.2.2⟩, by rw [Real.log_exp, Complex.re_add_im]⟩
  have hK2_to : ∀ w ∈ K₂, ∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4), ∃ θ ∈ Icc t₂_high t₂_low,
      ds.Ψ₂ w = ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) := fun w hw =>
    ⟨Real.exp w.re,
      ⟨Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s) ▸ Real.exp_le_exp.mpr hw.1,
       Real.exp_log (by linarith only [hs_out4, hs_pos] : (0 : ℝ) < R_loc / (4 * C₂) - s / 4) ▸ Real.exp_le_exp.mpr hw.2.1⟩,
      w.im, ⟨hw.2.2.1, hw.2.2.2⟩, by rw [Real.log_exp, Complex.re_add_im]⟩
  rcases hmem with ((hcl_l | hcl_h) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · by_cases hW : q ∈ W_low
    · exact Or.inl ⟨hW, hnot_clCore hgt2⟩
    · have hfrW : q ∈ frontier W_low := ⟨hcl_l, by rwa [hWl_open.interior_eq]⟩
      rcases hfr_Wl hfrW with ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩) | ⟨z, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ρ, ⟨hρ.1, hρ.2.trans (base.rStar₁_spec t₁_low ht₁_low).2.1.le⟩,
          t₁_low, ⟨by dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], le_rfl⟩, rfl⟩))
      · exact absurd (subset_closure hc) (hnot_clCore hgt2)
      · exact Or.inr (Or.inr (Or.inr ⟨ρ, ⟨hρ.1, hρ.2.trans (base.rStar₂_spec t₂_low ht₂_low).2.1.le⟩,
          t₂_low, ⟨by dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos], le_rfl⟩, rfl⟩))
      · exact absurd (base.D_fr_sphere _ (base.eC z).2) (mem_ball.mp (base.D_maps hqD)).ne
  · by_cases hW : q ∈ W_high
    · exact Or.inr (Or.inl ⟨hW, hnot_clCore hgt2⟩)
    · have hfrW : q ∈ frontier W_high := ⟨hcl_h, by rwa [hWh_open.interior_eq]⟩
      rcases hfr_Wh hfrW with ((⟨ρ, hρ, rfl⟩ | hc) | ⟨ρ, hρ, rfl⟩) | ⟨z, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ρ, ⟨hρ.1, hρ.2.trans (base.rStar₁_spec t₁_high ht₁_high).2.1.le⟩,
          t₁_high, ⟨le_rfl, by dsimp [t₁_high, t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos]⟩, rfl⟩))
      · exact absurd (subset_closure hc) (hnot_clCore hgt2)
      · exact Or.inr (Or.inr (Or.inr ⟨ρ, ⟨hρ.1, hρ.2.trans (base.rStar₂_spec t₂_high ht₂_high).2.1.le⟩,
          t₂_high, ⟨le_rfl, by dsimp [t₂_high, t₂_low]; nlinarith only [hN21, Real.pi_pos]⟩, rfl⟩))
      · exact absurd (base.D_fr_sphere _ (base.eC z).2) (mem_ball.mp (base.D_maps hqD)).ne
  · exact Or.inr (Or.inr (Or.inl (hK1_to w hw)))
  · exact Or.inr (Or.inr (Or.inr (hK2_to w hw)))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_annulus_decomp_aux
