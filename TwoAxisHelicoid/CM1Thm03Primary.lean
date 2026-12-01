import TwoAxisHelicoid.CM1PropI016NBA
import TwoAxisHelicoid.CM1PropI016
import TwoAxisHelicoid.CM1SpacerCorII31
import TwoAxisHelicoid.CM1SpacerThmII021

/-!
# CM I Theorem 0.3 Spacer-Disk Builder (`CM1Thm03Primary`)

Wires the four strictly built CM I spacer-disk pillars:
1. `CM1PropI016NBA.cm1_prop_I016_nba_of_cm1_thmIII24` (Prop I.0.16 between-sheets nodal avoidance),
2. `CM1PropI016.cm1_prop_I016_spacer_disk_package` (F6 Morrey spacer disk + initial `N₁`-sheet
   multigraph + E-trap + escape path),
3. `CM1SpacerCorII31.cm1_spacer_corII31_step` (Node H5 unconditional Horn/Cor II.3.1 step),
4. `CM1SpacerThmII021.cm1_spacer_thmII021_decreasing` (Node H4 `(3/2)^k` multi-scale extension),

into a single reusable theorem `cm1_thm03_spacer_disk_of_multigraph` that upgrades ANY injective
strictly decreasing initial `AlmostFlatMultigraph` `(Ψ_g, u_g)` inside a transverse sphere-truncated
minimal disk `U ⊆ B_{R_S}(0)` into a smooth, strictly decreasing, `U`-avoiding minimal spacer
multigraph `u_out` extending all the way out to `R_S / Ω_out` with prescribed sheet count `N_out`
and arbitrarily small slope `≤ min τ (1 / 10⁶)`, strictly sandwiched between consecutive sheets of
`u_g` on the inner overlap `(c_r1 * r₀, (ω_in / 5) * r₀)`.

This single theorem supplies BOTH the primary `(N + 4)`-sheet spacer disk `G` (for CM I Thm 0.3)
and the secondary `2`-sheet spacer disk `S` centered at `z'` (for the P7 rerouting-loop
contradiction `CM1Thm03P7Loop`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma almostFlatLogRegion_subset_out_N
    {r_in r_out₁ r_out₂ α : ℝ} {N₁ N₂ : ℕ}
    (hr_out₁ : 0 < r_out₁) (hrout : r_out₁ ≤ r_out₂) (hN : N₁ ≤ N₂) :
    almostFlatLogRegion r_in r_out₁ α N₁ ⊆ almostFlatLogRegion r_in r_out₂ α N₂ := by
  intro w hw
  exact ⟨hw.1, lt_of_lt_of_le hw.2.1 (Real.log_le_log hr_out₁ hrout), hw.2.2.1,
    lt_of_lt_of_le hw.2.2.2 (by
      have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
      nlinarith only [hN', Real.pi_pos])⟩

private lemma almostFlatMultigraph_restrict_out_N
    {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ} {κ : P → ℝ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P} {u : ℂ → ℝ}
    {r_in r_out₁ r_out₂ α ε : ℝ} {N₁ N₂ : ℕ}
    (hr_out₁ : 0 < r_out₁) (hrout : r_out₁ ≤ r_out₂) (hN : N₁ ≤ N₂)
    (hmg : AlmostFlatMultigraph X κ T Ψ u r_in r_out₂ α N₂ ε) :
    AlmostFlatMultigraph X κ T Ψ u r_in r_out₁ α N₁ ε := by
  have hsub := almostFlatLogRegion_subset_out_N (r_in := r_in) (α := α) hr_out₁ hrout hN
  exact
    { orthogonal := hmg.orthogonal
      continuous := hmg.continuous.mono hsub
      graph := fun w hw => hmg.graph w (hsub hw)
      smooth := fun w hw => hmg.smooth w (hsub hw)
      minimal := fun w hw => hmg.minimal w (hsub hw)
      gradient := fun w hw => hmg.gradient w (hsub hw)
      curvature := fun w hw => hmg.curvature w (hsub hw) }

/-- **Unified Spacer-Disk Builder (`CM1Thm03Primary`).**
Given `CM1TheoremIII24Statement`, target sheet count `N_out ≥ 1`, and target slope `τ > 0`, returns
universal constants `(N_in, c_r1, ω_in, Ω_out, Ω_req, ε_in)` such that ANY injective strictly
decreasing `N_in`-valued `AlmostFlatMultigraph` `(Ψ_g, u_g)` inside a transverse sphere-truncated
minimal disk `U ⊆ B_{R_S}(0)` over `(r_g_in, r_g_out) × (-π, -π + 2π N_in)` with `r_g_in < (2/5) r₀`,
`ω_in * r₀ < r_g_out`, `Ω_req * r₀ ≤ R_S`, `|u_g| ≤ r₀`, and slope/curvature `≤ ε_g ≤ ε_in` yields
a smooth, minimal, strictly decreasing, `U`-avoiding spacer multigraph `u_out` over
`(c_r1 * r₀, R_S / Ω_out) × (α_out, α_out + 2π N_out)` (`5π ≤ α_out`,
`α_out + 2π N_out ≤ 5π + 2π (N_in - 8)`) with slope `≤ min τ (1 / 10⁶)`, height bound
`|u_out w| ≤ (c_r1 * r₀) / 2 + (min τ (1 / 10⁶)) * exp w.re`, and strict sheet sandwiching
`u_g (w + 2πi) < u_out w < u_g w` on the inner overlap `(c_r1 * r₀, (ω_in / 5) * r₀)`. -/
theorem cm1_thm03_spacer_disk_of_multigraph
    (hIII24 : CM1TheoremIII24Statement)
    {N_out : ℕ} (hN_out : 1 ≤ N_out) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (N_in : ℕ) (c_r1 ω_in Ω_out Ω_req ε_in : ℝ),
      N_out + 8 ≤ N_in ∧ 16 < c_r1 ∧ 40 * c_r1 < ω_in ∧ 12 < Ω_out ∧
      2 * Ω_out * (ω_in / 5) ≤ Ω_req ∧ 0 < ε_in ∧ ε_in ≤ min τ (1 / 10 ^ 6) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
        IsClosedEmbedding Y →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        ∀ (R_S : ℝ), 0 < R_S →
        (∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_S → ∃ a : M,
          q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
              (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0) →
        ∀ (U : Set M), IsOpen U →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S) →
        (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S) →
        ∀ (Ψ_g : ℂ → M) (u_g : ℂ → ℝ) (r₀ r_g_in r_g_out ε_g : ℝ),
          0 < r₀ → 0 < r_g_in → r_g_in < (2 / 5 : ℝ) * r₀ →
          ω_in * r₀ < r_g_out → Ω_req * r₀ ≤ R_S →
          0 < ε_g → ε_g ≤ ε_in →
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) N_in ε_g →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) N_in, Ψ_g w ∈ U) →
          InjOn Ψ_g (almostFlatLogRegion r_g_in r_g_out (-Real.pi) N_in) →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) N_in,
            w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) N_in →
            u_g (w + logarithmicGraphStep) < u_g w) →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) N_in, |u_g w| ≤ r₀) →
          ∃ (α_out : ℝ) (u_out : ℂ → ℝ),
            5 * Real.pi ≤ α_out ∧
            α_out + 2 * Real.pi * (N_out : ℝ) ≤ 5 * Real.pi + 2 * Real.pi * ((N_in - 8 : ℕ) : ℝ) ∧
            (∀ w ∈ almostFlatLogRegion (c_r1 * r₀) (R_S / Ω_out) α_out N_out,
              ContDiffAt ℝ ∞ u_out w ∧
              coordinateMeanCurvature (logarithmicGraph u_out) w = 0 ∧
              fderiv ℝ u_out w 1 ^ 2 + fderiv ℝ u_out w I ^ 2 ≤
                (min τ (1 / 10 ^ 6)) ^ 2 * Real.exp (2 * w.re) ∧
              (∀ m ∈ U, Y m ≠ logarithmicGraph u_out w) ∧
              |u_out w| ≤ (c_r1 * r₀) / 2 + (min τ (1 / 10 ^ 6)) * Real.exp w.re) ∧
            (∀ w ∈ almostFlatLogRegion (c_r1 * r₀) (R_S / Ω_out) α_out N_out,
              w + logarithmicGraphStep ∈ almostFlatLogRegion (c_r1 * r₀) (R_S / Ω_out) α_out N_out →
              u_out (w + logarithmicGraphStep) < u_out w) ∧
            (∀ w ∈ almostFlatLogRegion (c_r1 * r₀) ((ω_in / 5) * r₀) α_out N_out,
              u_g (w + logarithmicGraphStep) < u_out w ∧ u_out w < u_g w) := by
  obtain ⟨d₁, d₂, hd₁, hd₂_pos, _, hNBA_all⟩ := cm1_prop_I016_nba_of_cm1_thmIII24 hIII24
  obtain ⟨N₁, Ω₁_out, Ω₀_init, ε_init, hN₁_ge, hΩ₁, hΩ₀, hε_init_pos, hε_init_le, hII021⟩ :=
    cm1_spacer_thmII021_decreasing cm1_spacer_corII31_step hτ hN_out
  have hN₁ : 1 ≤ N₁ := le_trans hN_out hN₁_ge
  have hCs_gt2 : 2 < otherHalfCs := otherHalfCs_gt_two
  let c_r1 : ℝ := 4 * (otherHalfCs + 2)
  have hc_r1_gt : 16 < c_r1 := by dsimp [c_r1]; linarith only [hCs_gt2]
  let ω_in : ℝ := 5 * (2 * Ω₀_init + 1) * c_r1
  have hω_in_gt : 40 * c_r1 < ω_in := by dsimp [ω_in]; nlinarith only [hΩ₀, hc_r1_gt]
  let Ω_out : ℝ := (10 / 9 : ℝ) * Ω₁_out
  have hΩ_out_gt : 12 < Ω_out := by dsimp [Ω_out]; linarith only [hΩ₁]
  let Ω_req : ℝ := max (3 * Ω_out) d₁ * (ω_in / 5)
  have hΩ_req_ge : 2 * Ω_out * (ω_in / 5) ≤ Ω_req := by
    dsimp [Ω_req]
    have hω5_pos : 0 < ω_in / 5 := by linarith only [hω_in_gt, hc_r1_gt]
    have hmax : 2 * Ω_out ≤ max (3 * Ω_out) d₁ :=
      le_trans (by linarith only [hΩ_out_gt]) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hmax hω5_pos.le
  let ε_in : ℝ := min (min (d₂ / 100) otherHalfEpsS) (min (cm1PropI016WallGradMax ε_init) ε_init)
  have hε_in_pos : 0 < ε_in := by
    dsimp [ε_in]
    exact lt_min (lt_min (by positivity) otherHalfEpsS_pos)
      (lt_min (cm1PropI016WallGradMax_pos hε_init_pos) hε_init_pos)
  have hε_in_le : ε_in ≤ min τ (1 / 10 ^ 6) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans hε_init_le)
  refine ⟨N₁ + 8, c_r1, ω_in, Ω_out, Ω_req, ε_in, by omega, hc_r1_gt, hω_in_gt, hΩ_out_gt,
    hΩ_req_ge, hε_in_pos, hε_in_le, ?_⟩
  intro M _ _ _ _ Y hclosed hreg hmin R_S hR_S htrans U hUopen hUdisk hUmaps hUfr
    Ψ_g u_g r₀ r_g_in r_g_out ε_g hr₀ hr_g_in hrg_r0 hrout_big hRS_big hε_g_pos hε_g_le
    hmg hΨ_U hΨ_inj hdec hu_bdd
  -- Concrete radial parameters for Prop I.0.16 and Thm II.0.21-R1.
  let r_box : ℝ := (otherHalfCs + 1) * r₀
  let x_P : ℝ := (otherHalfCs + 2) * r₀
  let r₁ : ℝ := c_r1 * r₀
  let r₂ : ℝ := (ω_in / 5) * r₀
  let r_out_pkg : ℝ := 3 * r₂
  let R_F : ℝ := (9 / 10 : ℝ) * R_S
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; nlinarith only [hc_r1_gt, hr₀]
  have hr₂_eq : r₂ = (2 * Ω₀_init + 1) * r₁ := by dsimp [r₂, r₁, ω_in]; ring
  have hr₁₂ : 2 * r₁ < r₂ := by rw [hr₂_eq]; nlinarith only [hΩ₀, hr₁_pos]
  have hr₂_pos : 0 < r₂ := by linarith only [hr₁_pos, hr₁₂]
  have hrout_pkg_pos : 0 < r_out_pkg := by dsimp [r_out_pkg]; linarith only [hr₂_pos]
  have hrout_pkg_lt : (8 / 5 : ℝ) * r_out_pkg < r_g_out := by
    have h1 : (8 / 5 : ℝ) * r_out_pkg = (24 / 5 : ℝ) * r₂ := by dsimp [r_out_pkg]; ring
    have h2 : 5 * r₂ = ω_in * r₀ := by dsimp [r₂]; ring
    linarith only [h1, h2, hr₂_pos, hrout_big]
  have hrout_pkg_le : r_out_pkg ≤ r_g_out := by linarith only [hrout_pkg_lt, hrout_pkg_pos]
  have hR_F_pos : 0 < R_F := by dsimp [R_F]; linarith only [hR_S]
  have hR_F_lt : R_F < R_S := by dsimp [R_F]; linarith only [hR_S]
  have hR_F_div : R_F / Ω₁_out = R_S / Ω_out := by
    dsimp [R_F, Ω_out]
    have h1 : Ω₁_out ≠ 0 := by linarith only [hΩ₁]
    field_simp [h1]
  have hr₂_le_RF : r₂ ≤ R_F / Ω₁_out := by
    rw [hR_F_div, le_div_iff₀ (by linarith only [hΩ_out_gt] : 0 < Ω_out)]
    have h1 : 3 * Ω_out * r₂ ≤ Ω_req * r₀ := by
      have hm : 3 * Ω_out ≤ max (3 * Ω_out) d₁ := le_max_left _ _
      calc 3 * Ω_out * r₂ = (3 * Ω_out * (ω_in / 5)) * r₀ := by dsimp [r₂]; ring
        _ ≤ (max (3 * Ω_out) d₁ * (ω_in / 5)) * r₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by linarith only [hω_in_gt, hc_r1_gt])) hr₀.le
        _ = Ω_req * r₀ := rfl
    nlinarith only [h1, hRS_big, hΩ_out_gt, hr₂_pos]
  have hfr_away : ∀ m ∈ frontier U, (d₁ / 5) * r_out_pkg + r₀ ≤ dist (coordinateToEuclidean (Y m)) 0 := by
    intro m hm
    have hdist : dist (coordinateToEuclidean (Y m)) (0 : 𝔼) = R_S := hUfr m hm
    rw [hdist]
    have h1 : d₁ * r₂ ≤ Ω_req * r₀ := by
      have hm' : d₁ ≤ max (3 * Ω_out) d₁ := le_max_right _ _
      calc d₁ * r₂ = (d₁ * (ω_in / 5)) * r₀ := by dsimp [r₂]; ring
        _ ≤ (max (3 * Ω_out) d₁ * (ω_in / 5)) * r₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' (by linarith only [hω_in_gt, hc_r1_gt])) hr₀.le
        _ = Ω_req * r₀ := rfl
    have hr0_lt_r2 : r₀ < r₂ := by
      have : r₀ < r₁ := by dsimp [r₁]; nlinarith only [hc_r1_gt, hr₀]
      linarith only [this, hr₁₂, hr₁_pos]
    have hd1_r2 : (d₁ / 5) * r_out_pkg + r₀ ≤ d₁ * r₂ := by
      dsimp [r_out_pkg]; nlinarith only [hd₁, hr0_lt_r2, hr₂_pos]
    linarith only [hd1_r2, h1, hRS_big]
  -- Step 1: Discharge `hNBA_between` from `CM1PropI016NBA.cm1_prop_I016_nba_of_cm1_thmIII24`.
  have hNBA_between :=
    hNBA_all M Y hclosed hreg hmin U hUopen hUdisk Ψ_g u_g r_g_in r_g_out N₁ ε_g
      hN₁ hr_g_in hε_g_pos
      (hε_g_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hε_g_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hmg hΨ_U hΨ_inj hdec r₀ r_box x_P r_out_pkg hrg_r0
      (by dsimp [r_box]; linarith only [hr₀])
      (by dsimp [r_box, x_P]; linarith only [hr₀])
      hrout_pkg_lt hu_bdd hfr_away
  -- Step 2: Assemble the F6 Morrey spacer disk + initial `N₁`-sheet multigraph via `CM1PropI016`.
  have hsub_pkg : almostFlatLogRegion r_g_in r_out_pkg (-Real.pi) (N₁ + 6) ⊆
      almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) :=
    almostFlatLogRegion_subset_out_N hrout_pkg_pos hrout_pkg_le (by omega)
  have hmg_pkg := almostFlatMultigraph_restrict_out_N (N₁ := N₁ + 6) hrout_pkg_pos hrout_pkg_le (by omega) hmg
  have hRF_box : (8 * r₂ / 3) ^ 2 + (3 * r₀) ^ 2 < R_F ^ 2 := by
    have h4r2_lt_RF : 4 * r₂ < R_F := by
      have h1 : r₂ * Ω₁_out ≤ R_F := (le_div_iff₀ (by linarith only [hΩ₁] : 0 < Ω₁_out)).mp hr₂_le_RF
      nlinarith only [h1, hΩ₁, hr₂_pos]
    have h3r0_lt_r2 : 3 * r₀ < r₂ := by
      have : 3 * r₀ < r₁ := by dsimp [r₁]; nlinarith only [hc_r1_gt, hr₀]
      linarith only [this, hr₁₂, hr₁_pos]
    nlinarith only [h4r2_lt_RF, h3r0_lt_r2, hr₀, hr₂_pos, hR_F_pos]
  obtain ⟨ctx, Ψ_Γ, u_Γ, hctx_Y, hctx_Rf, hctx_aslab, hmg_Γ, _, _, hsand_Γ, hdec_Γ, hpres_Γ, hη_Γ⟩ :=
    cm1_prop_I016_spacer_disk_package hclosed hreg hmin hR_S htrans hUopen hUdisk hUmaps hUfr
      hN₁ hr_g_in hr₀ hε_init_pos hε_g_pos
      (hε_g_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hmg_pkg (fun w hw => hΨ_U w (hsub_pkg hw))
      (fun w hw hw' => hdec w (hsub_pkg hw) (hsub_pkg hw'))
      (fun w hw => hu_bdd w (hsub_pkg hw))
      (r_box := r_box) (x_P := x_P) (r₁ := r₁) (r₂ := r₂) (R_F := R_F)
      (by dsimp [r_box]; nlinarith only [hrg_r0, hCs_gt2, hr₀])
      (by dsimp [r_box, x_P]; linarith only [hr₀])
      (by dsimp [x_P, r₁, c_r1]; nlinarith only [hCs_gt2, hr₀])
      hr₁₂ (by dsimp [r_out_pkg]; linarith only [hr₂_pos])
      hR_F_pos hR_F_lt hRF_box hNBA_between
  -- Step 3: Extend `(Ψ_Γ, u_Γ)` from `r₂` to `R_F / Ω₁_out = R_S / Ω_out` via Node H4 (`CM1SpacerThmII021`).
  have hht_Γ : ∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁,
      |u_Γ w| ≤ r₁ / 2 + ε_init * Real.exp w.re := by
    intro w hw
    have hw_in : w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
      have hr_in_lt : r_g_in < r₁ := by dsimp [r₁]; nlinarith only [hrg_r0, hc_r1_gt, hr₀]
      have hr2_lt : r₂ < r_g_out := lt_of_lt_of_le (by dsimp [r_out_pkg]; linarith only [hr₂_pos]) hrout_pkg_le
      refine ⟨lt_trans (Real.log_lt_log hr_g_in hr_in_lt) hw.1,
        lt_trans hw.2.1 (Real.log_lt_log hr₂_pos hr2_lt),
        by linarith only [hw.2.2.1, Real.pi_pos],
        by have hNcast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
           rw [hNcast]; linarith only [hw.2.2.2, Real.pi_pos]⟩
    have hw_step_in : w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
      refine ⟨by simpa [logarithmicGraphStep] using hw_in.1,
        by simpa [logarithmicGraphStep] using hw_in.2.1,
        by simp [logarithmicGraphStep]; linarith only [hw.2.2.1, Real.pi_pos],
        by simp [logarithmicGraphStep]; linarith only [hw.2.2.2, Real.pi_pos]⟩
    have hlo_b := (abs_le.mp (hu_bdd _ hw_step_in)).1
    have hhi_b := (abs_le.mp (hu_bdd _ hw_in)).2
    have hsand := hsand_Γ w hw
    have habs : |u_Γ w| ≤ r₀ := abs_le.mpr ⟨by linarith only [hlo_b, hsand.1], by linarith only [hhi_b, hsand.2]⟩
    have hr0_le : r₀ ≤ r₁ / 2 := by dsimp [r₁]; nlinarith only [hc_r1_gt, hr₀]
    have hexp_nn : 0 ≤ ε_init * Real.exp w.re := mul_nonneg hε_init_pos.le (Real.exp_pos _).le
    linarith only [habs, hr0_le, hexp_nn]
  obtain ⟨α_out, Ψ_out, u_out, hα_lo, hα_hi, hmg_out, hagree_out, hdec_out, _, hht_out⟩ :=
    hII021 ctx hr₁_pos le_rfl (by rw [hr₂_eq]; nlinarith only [hΩ₀, hr₁_pos])
      (by rw [hctx_Rf]; exact hr₂_le_RF)
      (by linarith only [hctx_aslab])
      hmg_Γ hdec_Γ hht_Γ hpres_Γ hη_Γ
  -- Step 4: Package the final `U`-avoiding spacer multigraph `u_out`.
  rw [hctx_Rf, hR_F_div] at hmg_out hdec_out hht_out
  refine ⟨α_out, u_out, hα_lo, by simpa only [Nat.add_sub_cancel] using hα_hi, ?_, hdec_out, ?_⟩
  · intro w hw
    refine ⟨hmg_out.smooth w hw, hmg_out.minimal w hw, hmg_out.gradient w hw, ?_, hht_out w hw⟩
    intro m hm hEq
    have hgr : regularLocusCartesian ctx.Q (Ψ_out w) = logarithmicGraph u_out w := by
      simpa using hmg_out.graph w hw
    have ha_ball : (Ψ_out w : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [← ctx.hReg]; exact (Ψ_out w).2
    have havoid := ctx.avoid ⟨m, hm⟩ (Ψ_out w : ℂ) ha_ball
    have hY_eq : ctx.Y ⟨m, hm⟩ = Y m := congrFun hctx_Y ⟨m, hm⟩
    rw [hY_eq] at havoid
    exact havoid (by change regularLocusCartesian ctx.Q (Ψ_out w) = Y m; rw [hgr, hEq])
  · intro w hw
    have hsub : almostFlatLogRegion r₁ r₂ α_out N_out ⊆ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N₁ :=
      fun z hz => ⟨hz.1, hz.2.1, lt_of_le_of_lt hα_lo hz.2.2.1, lt_of_lt_of_le hz.2.2.2 hα_hi⟩
    rw [(hagree_out w hw).2]
    exact hsand_Γ w (hsub hw)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thm03_spacer_disk_of_multigraph
