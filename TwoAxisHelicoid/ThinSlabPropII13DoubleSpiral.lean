import TwoAxisHelicoid.ThinSlabPropII13OtherHalfSheet

/-!
# Thin-slab CM IV Prop II.1.3 double-spiral package (`ThinSlabDoubleSpiralData`)

Upgrades `ThinSlabOtherHalfSheetData` (`Ψ₂` on `U_ext`) via `thinSlab_interleaved_graph_almost_flat`
and `thinSlab_radial_dist_sq_monotone` into the full `ThinSlabDoubleSpiralData d g`, supplying:
* `mg₂` (`AlmostFlatMultigraph` in `g.T` on `(3 * s / 4, R_loc / (4 * C₂))` with `1 / 1000`),
* `Ψ₂_in_B2s` (`Ψ₂ (log ((4/5) * s) + θ i) ∈ Σ_{y, 2 * s}` for all `θ`),
* `near_center₂`, `mapsTo_comp₂`, `height₂`, `disjoint_graphs`, `interleaved`, `interleaved_inner`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Complete double-spiral bundle -/

/-- Complete double-spiral package produced by CM IV Prop II.1.3(a)+(b) for a `ThinSlabPairGraph`. -/
structure ThinSlabDoubleSpiralData
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) where
  L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  u_norm : ℂ → ℝ
  flipped : Bool
  L_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b
  choice : (flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
           (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w)
  mg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
    g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε
  sep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
    u_norm (w + logarithmicGraphStep) < u_norm w
  N_V : M → 𝔼
  NV_cont : ContinuousOn N_V V
  NV_unit : ∀ q ∈ V, TubeUnitNormalAt (fun m => L_norm (Y m - Y y)) q (N_V q)
  NV_up_g : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, 0 < N_V (g.Ψ w) 2
  height_s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s
  height_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s
  height_3ρ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    (21 / 32 : ℝ) * s ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re
  height_cone : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re
  g_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (2 * s)
  Ψ₂ : ℂ → M
  u₂ : ℂ → ℝ
  u₂_norm : ℂ → ℝ
  α₂ : ℝ
  α₂_eq : α₂ = g.α + Real.pi
  u₂_norm_eq : (flipped = false → u₂_norm = u₂) ∧ (flipped = true → u₂_norm = fun w => -u₂ w)
  Ψ₂_in_V_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N, Ψ₂ w ∈ V
  Ψ₂_cont_ext : ContinuousOn Ψ₂ (thinSlabOtherHalfUExt s R_loc C₂ g.α N)
  Ψ₂_graph_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
    L_norm (Y (Ψ₂ w) - Y y) = logarithmicGraph u₂_norm w
  Ψ₂_down_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N, N_V (Ψ₂ w) 2 < 0
  Ψ₂_between_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
    u_norm (w + logarithmicGraphStep) < u₂_norm w ∧ u₂_norm w < u_norm w
  injOn₂_ext : InjOn Ψ₂ (thinSlabOtherHalfUExt s R_loc C₂ g.α N)
  band_eq_ext :
    otherHalfBandSpace ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂)
      (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)
      (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∩
      (fun q => L_norm (Y q - Y y)) '' V =
    otherHalfStripGraph ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂)
      (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)
      (fun x => u₂_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I))
  mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T Ψ₂ u₂
    (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2) (1 / 1000)
  mapsTo_comp₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    Ψ₂ w ∈ thinSlabExtrinsicBallComponent Y V y R_loc
  injOn₂ : InjOn Ψ₂ (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2))
  height₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    |u₂ w| ≤ 4 * Real.exp w.re
  disjoint_graphs : Disjoint
    (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2))
  Ψ₂_in_B2s : ∀ θ ∈ Ioo α₂ (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
    Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (2 * s)
  near_center₂ : ∃ θ₂ : ℝ, α₂ < θ₂ ∧ θ₂ < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) ∧
    Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s)
  interleaved : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
      g.u w_lo < u₂ w₂ ∧ u₂ w₂ < g.u w_hi
  interleaved_inner : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (α₂ + 4 * Real.pi) (N - 6),
    ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
    ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
      Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
      g.u w_lo < u₂ w₂ ∧ u₂ w₂ < g.u w_hi

/-! ## 2. Upgrading `ThinSlabOtherHalfSheetData` to `ThinSlabDoubleSpiralData` -/

private theorem exp_one_eighth_lt_eight_sevenths : Real.exp (1 / 8 : ℝ) < 8 / 7 := by
  have h8 : Real.exp (1 / 8 : ℝ) ^ 8 < (8 / 7 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have hmul : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
    rw [hmul]
    have he := Real.exp_one_lt_d9
    linarith only [he, show (2.7182818286 : ℝ) < (8 / 7 : ℝ) ^ 8 by norm_num]
  by_contra hge; push Not at hge
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) hge 8
  linarith only [h8, hpow]

private theorem thinSlab_ds_mg2_and_sub
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_loc : ε ≤ thinSlabLocalGraphEpsMax)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (sh : ThinSlabOtherHalfSheetData d g) :
    AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) sh.L_norm
      sh.Ψ₂ sh.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) (1 / 1000) ∧
    AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T
      sh.Ψ₂ sh.u₂ (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) (1 / 1000) ∧
    (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) ⊆
      thinSlabOtherHalfUExt s R_loc C₂ g.α N) ∧
    (∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  let Y_norm : M → Fin 3 → ℝ := fun q => sh.L_norm (Y q - Y y)
  let U_ext : Set ℂ := thinSlabOtherHalfUExt s R_loc C₂ g.α N
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
  have hr_ext_lt : r_in_ext < r_out_ext := by
    dsimp [r_in_ext, r_out_ext]
    have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [h1, hs_out, hs_pos]
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    sh.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨sh.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_norm ∘ (chartAt ℂ q).symm) z =
        sh.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (sh.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact sh.L_norm.injective.comp hinj
  have hY_norm_min : ∀ q : M, coordinateMeanCurvature (Y_norm ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have heq : Y_norm ∘ (chartAt ℂ q).symm = fun w => (-sh.L_norm (Y y)) + sh.L_norm ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; change sh.L_norm (Y ((chartAt ℂ q).symm w) - Y y) = _; simp only [Function.comp_apply, map_sub]; abel
    rw [heq]; exact coordinate_minimal_orthogonal_affine sh.L_norm sh.L_orth (-sh.L_norm (Y y)) (d.minimal q)
  have hU_ext_open : IsOpen U_ext := by
    have h1 : U_ext = {w : ℂ | Real.log r_in_ext < w.re} ∩ {w : ℂ | w.re < Real.log r_out_ext} ∩
        {w : ℂ | φ_a < w.im} ∩ {w : ℂ | w.im < φ_b} := by
      ext w; simp [U_ext, thinSlabOtherHalfUExt, r_in_ext, r_out_ext, φ_a, φ_b, and_assoc]
    rw [h1]
    exact (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU_ext_sub_g : ∀ w ∈ U_ext,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    have hr_out_lt : r_out_ext < R_loc / (2 * C₂) := by
      dsimp [r_out_ext]
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      have e1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 24 : ℝ) * (R_loc / C₂) := by ring
      have e2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hpos, e1, e2]
    have hre1 : Real.log (s / 4) < w.re :=
      (Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1
    have hre2 : w.re < Real.log (R_loc / (2 * C₂)) :=
      hw.2.1.trans (Real.log_lt_log (hr_in_ext_pos.trans hr_ext_lt) hr_out_lt)
    refine ⟨⟨hre1, hre2, by linarith only [hw.2.2.1, Real.pi_pos],
             by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩,
            ⟨by simpa [logarithmicGraphStep] using hre1, by simpa [logarithmicGraphStep] using hre2,
             by simp [logarithmicGraphStep]; linarith only [hw.2.2.1, Real.pi_pos],
             by simp [logarithmicGraphStep]; nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩⟩
  -- Step 1: `thinSlab_interleaved_graph_almost_flat` gives `mg₂` (`1 / 1000`).
  have hmargin_ball : ∀ a ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2),
      ball a (1 / 8) ⊆ U_ext := by
    intro a ha w hw
    have hdist : ‖w - a‖ < 1 / 8 := by simpa [mem_ball, dist_eq_norm] using hw
    have hre_abs : |w.re - a.re| < 1 / 8 := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - a)) hdist
    have him_abs : |w.im - a.im| < 1 / 8 := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - a)) hdist
    have hexp8 := exp_one_eighth_lt_eight_sevenths
    have hlog_in : Real.log r_in_ext + 1 / 8 < Real.log (3 * s / 4) := by
      have h1 : r_in_ext * Real.exp (1 / 8 : ℝ) < 3 * s / 4 := by
        dsimp [r_in_ext]
        have hmul := mul_lt_mul_of_pos_left hexp8 (by positivity : (0 : ℝ) < (21 / 32 : ℝ) * s)
        linarith only [hmul]
      rw [← Real.log_exp (1 / 8 : ℝ), ← Real.log_mul hr_in_ext_pos.ne' (Real.exp_pos _).ne']
      exact Real.log_lt_log (by positivity) h1
    have hlog_out : Real.log (R_loc / (4 * C₂)) + 1 / 8 < Real.log r_out_ext := by
      have h1 : (R_loc / (4 * C₂)) * Real.exp (1 / 8 : ℝ) < r_out_ext := by
        dsimp [r_out_ext]
        have hpos : 0 < R_loc / (4 * C₂) := by positivity
        have hmul := mul_lt_mul_of_pos_left hexp8 hpos
        have hrew : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) := by ring
        linarith only [hmul, hrew, hpos]
      rw [← Real.log_exp (1 / 8 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_lt_log (by positivity) h1
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    have hα₂ : sh.α₂ = g.α + Real.pi := sh.α₂_eq
    refine ⟨by linarith only [ha.1, (abs_lt.mp hre_abs).1, hlog_in],
            by linarith only [ha.2.1, (abs_lt.mp hre_abs).2, hlog_out],
            by rw [hα₂] at ha; linarith only [ha.2.2.1, (abs_lt.mp him_abs).1, Real.pi_gt_three],
            by rw [hα₂] at ha; nlinarith only [ha.2.2.2, (abs_lt.mp him_abs).2, hN2, Real.pi_gt_three]⟩
  have hmg₁_norm_self : AlmostFlatMultigraph Y_norm (surfaceCurvatureScale Y_norm)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) g.Ψ sh.u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := fun _ _ => rfl
      continuous := sh.mg_norm.continuous
      graph := fun w hw => by simpa [Y_norm] using sh.mg_norm.graph w hw
      smooth := sh.mg_norm.smooth
      minimal := sh.mg_norm.minimal
      gradient := sh.mg_norm.gradient
      curvature := fun w hw => by
        have hfun : Y_norm = fun m => (-sh.L_norm (Y y)) + sh.L_norm (Y m) := by
          funext m; change sh.L_norm (Y m - Y y) = _; rw [map_sub]; abel
        rw [hfun, thinSlab_surfaceCurvatureScale_orthogonal_affine sh.L_norm sh.L_orth (-sh.L_norm (Y y))]
        exact sh.mg_norm.curvature w hw }
  have hmg₂_norm := thinSlab_interleaved_graph_almost_flat hY_norm_reg hY_norm_min
    hε_pos hε_loc hmg₁_norm_self hU_ext_open
    (fun w hw v => by
      have hsign := tubeUnitNormalAt_eq (hY_norm_reg (sh.Ψ₂ w)) (mem_chart_source ℂ (sh.Ψ₂ w))
        (sh.NV_unit (sh.Ψ₂ w) (sh.Ψ₂_in_V_ext w hw))
      have hperp := tube_chart_normal_tangent (hY_norm_reg (sh.Ψ₂ w))
        ((chartAt ℂ (sh.Ψ₂ w)).map_source (mem_chart_source ℂ (sh.Ψ₂ w))) v
      rw [real_inner_comm]
      rcases hsign with hpos | hneg
      · rw [hpos]; exact hperp
      · rw [hneg, inner_neg_left]; exact neg_eq_zero.mpr hperp)
    sh.Ψ₂_cont_ext sh.Ψ₂_graph_ext (fun w hw => (sh.Ψ₂_down_ext w hw).ne) hU_ext_sub_g sh.Ψ₂_between_ext hmargin_ball
  have hmg₂_norm_Y : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) sh.L_norm
      sh.Ψ₂ sh.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) (1 / 1000) :=
    { orthogonal := sh.L_orth
      continuous := hmg₂_norm.continuous
      graph := fun w hw => by simpa [Y_norm] using hmg₂_norm.graph w hw
      smooth := hmg₂_norm.smooth
      minimal := hmg₂_norm.minimal
      gradient := hmg₂_norm.gradient
      curvature := fun w hw => by
        have hfun : Y_norm = fun m => (-sh.L_norm (Y y)) + sh.L_norm (Y m) := by
          funext m; change sh.L_norm (Y m - Y y) = _; rw [map_sub]; abel
        have hcurv := hmg₂_norm.curvature w hw
        rwa [hfun, thinSlab_surfaceCurvatureScale_orthogonal_affine sh.L_norm sh.L_orth (-sh.L_norm (Y y))] at hcurv }
  have hmg₂ : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T
      sh.Ψ₂ sh.u₂ (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) (1 / 1000) := by
    rcases sh.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · have hu2 : sh.u₂_norm = sh.u₂ := sh.u₂_norm_eq.1 hff
      rw [← hu2, ← hL]; exact hmg₂_norm_Y
    · have hu2 : sh.u₂_norm = fun w => -sh.u₂ w := sh.u₂_norm_eq.2 hft
      have hflip := almostFlatMultigraph_flip_sign hmg₂_norm_Y
      have hT_eq : sh.L_norm.trans utsMgHeightFlip = g.T := by
        rw [hL]; ext x j; fin_cases j <;> simp [uts_mg_height_flip_apply]
      have hneg_u : (fun w => -sh.u₂_norm w) = sh.u₂ := by ext w; rw [hu2]; ring
      rw [hT_eq, hneg_u] at hflip; exact hflip
  have hreg₂_sub : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) ⊆ U_ext :=
    fun a ha => hmargin_ball a ha (mem_ball_self (by norm_num))
  exact ⟨hmg₂_norm_Y, hmg₂, hreg₂_sub, hU_ext_sub_g⟩

private theorem thinSlab_ds_hit_B2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (sh : ThinSlabOtherHalfSheetData d g)
    (hU_ext_sub_g : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    ∃ ρ_h φ_h : ℝ, ρ_h ∈ Ioo ((4 / 5 : ℝ) * s) (2 * s) ∧
      φ_h ∈ Ioo sh.α₂ (sh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) ∧
      sh.Ψ₂ ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  let Y_norm : M → Fin 3 → ℝ := fun q => sh.L_norm (Y q - Y y)
  let U_ext : Set ℂ := thinSlabOtherHalfUExt s R_loc C₂ g.α N
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  have hr_in_ext_pos : 0 < r_in_ext := by positivity
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    sh.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  · obtain ⟨q_hit, hq_hit_V, hq_hit_B2, hq_hit_band⟩ := sh.q_hit_ex
    obtain ⟨⟨ρ_h, φ_h, z_h⟩, ⟨hρ_h, hφ_h, hlo_h, hhi_h⟩, hEq_h⟩ := hq_hit_band
    have hρ_h_pos : 0 < ρ_h := by linarith only [hρ_h.1, hs_pos]
    have hdist_h : dist (coordinateToEuclidean (Y q_hit)) (coordinateToEuclidean (Y y)) < 2 * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hq_hit_B2).2
    have hρ_lt_2s : ρ_h < 2 * s := by
      have hd_eq : dist (coordinateToEuclidean (Y q_hit)) (coordinateToEuclidean (Y y)) ^ 2 = ρ_h ^ 2 + z_h ^ 2 := by
        have h1 : dist (coordinateToEuclidean (Y q_hit)) (coordinateToEuclidean (Y y)) =
            ‖coordinateToEuclidean (Y_norm q_hit)‖ := by
          rw [orthogonal_coord_norm_eq sh.L_orth, map_sub, dist_eq_norm]
        rw [h1, ← real_inner_self_eq_norm_sq]; dsimp only [Y_norm]
        rw [← hEq_h, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial]
        simp only [dotProduct, Fin.sum_univ_three, otherHalfBandMap, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        nlinarith only [Real.cos_sq_add_sin_sq φ_h]
      have hsq : dist (coordinateToEuclidean (Y q_hit)) (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q_hit)) (y := coordinateToEuclidean (Y y)), hs_pos]) hdist_h
      nlinarith only [hd_eq, hsq, sq_nonneg z_h, hρ_h_pos, hs_pos]
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    have hα₂ : sh.α₂ = g.α + Real.pi := sh.α₂_eq
    have hw_U : (Real.log ρ_h : ℂ) + (φ_h : ℂ) * I ∈ U_ext :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_h.1, hs_pos]),
       by simp; exact Real.log_lt_log hρ_h_pos (by
            have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
            linarith only [hρ_h.2, hs_out, hs_pos, h1]),
       by simp; rw [hα₂] at hφ_h; linarith only [hφ_h.1, Real.pi_pos],
       by simp; rw [hα₂] at hφ_h; nlinarith only [hφ_h.2, hN2, Real.pi_pos]⟩
    have hmem_band : Y_norm q_hit ∈
        otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b (fun x => sh.u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∩
        Y_norm '' V :=
      ⟨⟨(ρ_h, φ_h, z_h), ⟨⟨by dsimp [r_in_ext]; linarith only [hρ_h.1, hs_pos],
          by dsimp [r_out_ext]
             have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
             linarith only [hρ_h.2, hs_out, hs_pos, h1]⟩,
        ⟨by dsimp [φ_a]; rw [hα₂] at hφ_h; linarith only [hφ_h.1, Real.pi_pos],
         by dsimp [φ_b]; rw [hα₂] at hφ_h; nlinarith only [hφ_h.2, hN2, Real.pi_pos]⟩,
        hlo_h, hhi_h⟩, hEq_h⟩, ⟨q_hit, hq_hit_V, rfl⟩⟩
    rw [sh.band_eq_ext] at hmem_band
    obtain ⟨⟨ρ', φ'⟩, hst', hEq'⟩ := hmem_band
    have hρ'_pos : 0 < ρ' := hr_in_ext_pos.trans hst'.1.1
    have hw'_U : (Real.log ρ' : ℂ) + (φ' : ℂ) * I ∈ U_ext :=
      ⟨by simp; exact Real.log_lt_log hr_in_ext_pos hst'.1.1,
       by simp; exact Real.log_lt_log hρ'_pos hst'.1.2,
       by simp; exact hst'.2.1, by simp; exact hst'.2.2⟩
    dsimp only [Y_norm] at hEq'
    have hq_eq_w' : q_hit = sh.Ψ₂ ((Real.log ρ' : ℂ) + (φ' : ℂ) * I) := by
      apply hY_norm_emb.injective
      change sh.L_norm (Y q_hit - Y y) = sh.L_norm (Y (sh.Ψ₂ ((Real.log ρ' : ℂ) + (φ' : ℂ) * I)) - Y y)
      rw [sh.Ψ₂_graph_ext _ hw'_U, ← hEq']
      have hexp' : Complex.exp ((Real.log ρ' : ℂ) + (φ' : ℂ) * I) = (ρ' : ℂ) * Complex.exp ((φ' : ℂ) * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ'_pos]
      ext j; fin_cases j
      · simp [otherHalfBandMap, logarithmicGraph, hexp', Complex.exp_ofReal_mul_I_re]
      · simp [otherHalfBandMap, logarithmicGraph, hexp', Complex.exp_ofReal_mul_I_im]
      · simp [otherHalfBandMap, logarithmicGraph]
    have hproj_eq : spatialGraphProjection 0 1 (otherHalfBandMap (ρ', φ', sh.u₂_norm ((Real.log ρ' : ℂ) + (φ' : ℂ) * I))) =
        spatialGraphProjection 0 1 (otherHalfBandMap (ρ_h, φ_h, z_h)) := by
      rw [hEq', hEq_h]
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj_eq
    have hρ_eq : ρ' = ρ_h := by
      have hnorm := congrArg norm hproj_eq
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'_pos.le,
        Real.norm_of_nonneg hρ_h_pos.le, Complex.norm_exp_ofReal_mul_I] using hnorm
    have hexp_φ : Complex.exp ((φ' : ℂ) * I) = Complex.exp ((φ_h : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_h_pos.ne') (by simpa [hρ_eq] using hproj_eq)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_φ
    have hφ_diff : φ' - φ_h = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show ((φ' - φ_h : ℝ) : ℂ) * I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
      simpa using him
    have hz_eq : sh.u₂_norm ((Real.log ρ' : ℂ) + (φ' : ℂ) * I) = z_h := by
      simpa [otherHalfBandMap] using congrArg (fun P : Fin 3 → ℝ => P 2) (hEq'.trans hEq_h.symm)
    have hφ_eq : φ' = φ_h := by
      have hstep_decr : ∀ (n : ℕ) (θ : ℝ),
          (Real.log ρ_h : ℂ) + (θ : ℂ) * I ∈ U_ext →
          (Real.log ρ_h : ℂ) + ((θ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈ U_ext →
          (n = 0 ∨ sh.u_norm ((Real.log ρ_h : ℂ) + ((θ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) ≤
            sh.u_norm ((Real.log ρ_h : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I)) := by
        intro n
        induction n with
        | zero => intro _ _ _; exact Or.inl rfl
        | succ m ih =>
          intro θ h1 h2; right
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · have hprev : (Real.log ρ_h : ℂ) + ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈ U_ext := by
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
              have h1im : g.α + Real.pi / 2 < θ := by simpa using h1.2.2.1
              have h2im : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2 := by
                simpa using h2.2.2.2
              have hre1 : Real.log r_in_ext < Real.log ρ_h := by simpa [r_in_ext] using h1.1
              have hre2 : Real.log ρ_h < Real.log r_out_ext := by simpa [r_out_ext] using h1.2.1
              refine ⟨by simpa [r_in_ext] using hre1, by simpa [r_out_ext] using hre2,
                by simp; nlinarith only [h1im, hm_pos, Real.pi_pos],
                by simp; push_cast at h2im; linarith only [h2im, Real.pi_pos]⟩
            have hst := sh.sep_norm _ (hU_ext_sub_g _ hprev).1 (hU_ext_sub_g _ hprev).2
            have heq : (Real.log ρ_h : ℂ) + ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep =
                (Real.log ρ_h : ℂ) + ((θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
              push_cast; simp [logarithmicGraphStep]; ring
            rw [heq] at hst
            rcases ih θ h1 hprev with h0 | hle
            · omega
            · exact hst.le.trans hle
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let n : ℕ := (-k).toNat
          have hn_pos : 0 < n := by omega
          have hn_eq : (n : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
          have hφ_h_eq : φ_h = φ' + (n : ℝ) * (2 * Real.pi) := by rw [hn_eq]; linarith only [hφ_diff]
          rcases hstep_decr n φ' (hρ_eq ▸ hw'_U) (hφ_h_eq ▸ hw_U) with h0 | hle
          · omega
          · rw [← hφ_h_eq] at hle
            have h1 := (sh.Ψ₂_between_ext _ (hρ_eq ▸ hw'_U)).1
            have heq : (Real.log ρ_h : ℂ) + (φ' : ℂ) * I + logarithmicGraphStep =
                (Real.log ρ_h : ℂ) + ((φ' + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
            rw [heq] at h1
            have hhi' : z_h < sh.u_norm ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I) := hhi_h
            rw [hρ_eq] at hz_eq
            linarith only [h1, hle, hhi', hz_eq]
        · let n : ℕ := k.toNat
          have hn_pos : 0 < n := by omega
          have hn_eq : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
          have hφ'_eq : φ' = φ_h + (n : ℝ) * (2 * Real.pi) := by rw [hn_eq]; linarith only [hφ_diff]
          rcases hstep_decr n φ_h hw_U (hφ'_eq ▸ hρ_eq ▸ hw'_U) with h0 | hle
          · omega
          · rw [← hφ'_eq] at hle
            have h2 := (sh.Ψ₂_between_ext _ (hρ_eq ▸ hw'_U)).2
            have hlo' : sh.u_norm ((Real.log ρ_h : ℂ) + ((φ_h + 2 * Real.pi : ℝ) : ℂ) * I) < z_h := hlo_h
            rw [hρ_eq] at hz_eq
            linarith only [h2, hle, hlo', hz_eq]
      subst hk0; simp at hφ_diff; linarith only [hφ_diff]
    rw [hρ_eq, hφ_eq] at hq_eq_w'
    exact ⟨ρ_h, φ_h, ⟨hρ_h.1, hρ_lt_2s⟩, hφ_h, hq_eq_w' ▸ hq_hit_B2⟩

theorem thinSlab_propII13_double_spiral_of_sheet
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_loc : ε ≤ thinSlabLocalGraphEpsMax)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (sh : ThinSlabOtherHalfSheetData d g) :
    Nonempty (ThinSlabDoubleSpiralData d g) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have h4s_lt : 4 * s < R_loc := by
    have h1 : 8 * C₂ * 100 * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le).trans_lt hscale
    nlinarith only [h1, hC₂, hs_pos]
  let Y_norm : M → Fin 3 → ℝ := fun q => sh.L_norm (Y q - Y y)
  let U_ext : Set ℂ := thinSlabOtherHalfUExt s R_loc C₂ g.α N
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  obtain ⟨hmg₂_norm_Y, hmg₂, hreg₂_sub, hU_ext_sub_g⟩ :=
    thinSlab_ds_mg2_and_sub d hp hR_pos hN hε_pos hε_loc hC₂ hscale g sh
  have hheight₂_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo sh.α₂ (sh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
      |sh.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s := by
    intro ρ hρ θ hθ
    have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    have hα₂ : sh.α₂ = g.α + Real.pi := sh.α₂_eq
    have hw_U : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ U_ext :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log hρ_pos (by
            have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
            linarith only [hρ.2, hs_out, hs_pos, h1]),
       by simp; rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp; rw [hα₂] at hθ; nlinarith only [hθ.2, hN2, Real.pi_pos]⟩
    have hbt := sh.Ψ₂_between_ext _ hw_U
    have hN_eq : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
    have hθ1 : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos], by rw [hα₂] at hθ; nlinarith only [hθ.2, hN_eq, Real.pi_pos]⟩
    have hθ2 : θ + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos], by rw [hα₂] at hθ; nlinarith only [hθ.2, hN_eq, Real.pi_pos]⟩
    have hu1 := sh.height_3s ρ hρ θ hθ1
    have hu2 := sh.height_3s ρ hρ (θ + 2 * Real.pi) hθ2
    have heq : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
    rw [heq] at hbt
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hu2).1, hbt.1], by linarith only [(abs_le.mp hu1).2, hbt.2]⟩
  have hdist_sq₂ : ∀ w ∈ U_ext,
      dist (coordinateToEuclidean (Y (sh.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + sh.u₂_norm w ^ 2 := by
    intro w hw
    have hd : dist (coordinateToEuclidean (Y (sh.Ψ₂ w))) (coordinateToEuclidean (Y y)) =
        ‖coordinateToEuclidean (Y_norm (sh.Ψ₂ w))‖ := by
      rw [orthogonal_coord_norm_eq sh.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq]; dsimp only [Y_norm]
    rw [sh.Ψ₂_graph_ext w hw, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h2, Complex.norm_exp]
    nlinarith only [h1]
  obtain ⟨ρ_h, φ_h, hρ_h, hφ_h, hq_h_B2⟩ := thinSlab_ds_hit_B2s d hp hN hC₂ hscale g sh hU_ext_sub_g
  have hΨ₂_in_B2s : ∀ θ ∈ Ioo sh.α₂ (sh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
      sh.Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s) := by
    let B2 := thinSlabExtrinsicBallComponent Y V y (2 * s)
    let X : M → 𝔼 := coordinateToEuclidean ∘ Y
    have hdist_h : dist (X (sh.Ψ₂ ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I))) (X y) < 2 * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hq_h_B2).2
    have hbase_B2 : sh.Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (φ_h : ℂ) * I) ∈ B2 := by
      let seg : ℝ → M := fun ρ => sh.Ψ₂ ((Real.log ρ : ℂ) + (φ_h : ℂ) * I)
      have hseg_dom : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) ρ_h,
          (Real.log ρ : ℂ) + (φ_h : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) := by
        intro ρ hρ
        have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
        refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
                by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hρ_h.2, hs_out4, hs_pos]),
                by simp; exact hφ_h.1, by simp; exact hφ_h.2⟩
      have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) ρ_h) := by
        refine hmg₂_norm_Y.continuous.comp ?_ hseg_dom
        intro ρ hρ
        have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
        exact (ContinuousAt.comp Complex.continuous_ofReal.continuousAt (Real.continuousAt_log hρ_pos.ne')).add
          continuousAt_const |>.continuousWithinAt
      have hmono := thinSlab_radial_dist_sq_monotone hs_pos (by positivity) (by norm_num : (0 : ℝ) < 1 / 1000) le_rfl
        (a := (4 / 5 : ℝ) * s) (b := ρ_h)
        (by linarith only [hs_pos]) le_rfl (by linarith only [hρ_h.2, hs_out4, hs_pos]) hφ_h hmg₂_norm_Y
        (fun ρ hρ => hheight₂_3s ρ ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2, hρ_h.2, hs_pos]⟩ φ_h hφ_h)
      have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) ρ_h ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
        rintro _ ⟨ρ, hρ, rfl⟩
        have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
        refine ⟨sh.Ψ₂_in_V_ext _ (hreg₂_sub (hseg_dom ρ hρ)), mem_ball.mpr ?_⟩
        have hle_sq := hmono hρ (right_mem_Icc.mpr hρ_h.1.le) hρ.2
        dsimp only at hle_sq
        have hsq_ρ := hdist_sq₂ _ (hreg₂_sub (hseg_dom ρ hρ))
        have hsq_h := hdist_sq₂ _ (hreg₂_sub (hseg_dom ρ_h (right_mem_Icc.mpr hρ_h.1.le)))
        have hρ_h_pos : 0 < ρ_h := by linarith only [hρ_h.1, hs_pos]
        have hre_ρ : ((Real.log ρ : ℂ) + (φ_h : ℂ) * I).re = Real.log ρ := by simp
        have hre_h : ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I).re = Real.log ρ_h := by simp
        rw [hre_ρ, Real.exp_log hρ_pos] at hsq_ρ
        rw [hre_h, Real.exp_log hρ_h_pos] at hsq_h
        have hlt_sq : dist (X (seg ρ)) (X y) ^ 2 < (2 * s) ^ 2 := by
          have hh_sq : dist (X (sh.Ψ₂ ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I))) (X y) ^ 2 < (2 * s) ^ 2 :=
            sq_lt_sq' (by linarith only [dist_nonneg (x := X (sh.Ψ₂ ((Real.log ρ_h : ℂ) + (φ_h : ℂ) * I))) (y := X y), hs_pos]) hdist_h
          dsimp only [seg, X, Function.comp_apply] at hh_sq ⊢
          rw [hsq_ρ]; linarith only [hle_sq, hsq_h, hh_sq]
        nlinarith only [hlt_sq, dist_nonneg (x := X (seg ρ)) (y := X y), hs_pos]
      have hcomp_eq : connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) (seg ρ_h) = B2 :=
        (connectedComponentIn_eq (show seg ρ_h ∈ connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) y from hq_h_B2)).symm
      change seg ((4 / 5 : ℝ) * s) ∈ B2
      rw [← hcomp_eq]
      exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
        ⟨ρ_h, right_mem_Icc.mpr hρ_h.1.le, rfl⟩ hseg_sub ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr hρ_h.1.le, rfl⟩
    intro θ hθ
    let a_lo : ℝ := min φ_h θ
    let a_hi : ℝ := max φ_h θ
    let arc : ℝ → M := fun τ => sh.Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I)
    have harc_dom : ∀ τ ∈ Icc a_lo a_hi,
        (Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) := by
      intro τ hτ
      refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
              by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_out4, hs_pos]),
              by simp; exact lt_of_lt_of_le (lt_min hφ_h.1 hθ.1) hτ.1,
              by simp; exact lt_of_le_of_lt hτ.2 (max_lt hφ_h.2 hθ.2)⟩
    have harc_cont : ContinuousOn arc (Icc a_lo a_hi) :=
      hmg₂_norm_Y.continuous.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn) harc_dom
    have harc_sub : arc '' Icc a_lo a_hi ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
      rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨sh.Ψ₂_in_V_ext _ (hreg₂_sub (harc_dom τ hτ)), mem_ball.mpr ?_⟩
      have hsq := hdist_sq₂ _ (hreg₂_sub (harc_dom τ hτ))
      have hre_τ : ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I).re = Real.log ((4 / 5 : ℝ) * s) := by simp
      rw [hre_τ, Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s)] at hsq
      have hu := hheight₂_3s ((4 / 5 : ℝ) * s) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩ τ
        ⟨lt_of_lt_of_le (lt_min hφ_h.1 hθ.1) hτ.1, lt_of_le_of_lt hτ.2 (max_lt hφ_h.2 hθ.2)⟩
      have hu_sq : sh.u₂_norm ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hlt_sq : dist (X (arc τ)) (X y) ^ 2 < (2 * s) ^ 2 := by
        dsimp only [arc, X, Function.comp_apply]; rw [hsq]; nlinarith only [hu_sq, sq_pos_of_pos hs_pos]
      nlinarith only [hlt_sq, dist_nonneg (x := X (arc τ)) (y := X y), hs_pos]
    have hcomp_eq : connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) (arc φ_h) = B2 :=
      (connectedComponentIn_eq (show arc φ_h ∈ connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) y from hbase_B2)).symm
    change arc θ ∈ B2
    rw [← hcomp_eq]
    exact (isPreconnected_Icc.image arc harc_cont).subset_connectedComponentIn
      ⟨φ_h, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ harc_sub
      ⟨θ, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
  have hnear_center₂ : ∃ θ₂ : ℝ, sh.α₂ < θ₂ ∧ θ₂ < sh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) ∧
      sh.Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    refine ⟨φ_h, hφ_h.1, hφ_h.2, ?_⟩
    let seg : ℝ → M := fun ρ => sh.Ψ₂ ((Real.log ρ : ℂ) + (φ_h : ℂ) * I)
    have hseg_dom : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) s,
        (Real.log ρ : ℂ) + (φ_h : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
              by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hs_out4, hs_pos]),
              by simp; exact hφ_h.1, by simp; exact hφ_h.2⟩
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) s) := by
      refine hmg₂_norm_Y.continuous.comp ?_ hseg_dom
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      exact (ContinuousAt.comp Complex.continuous_ofReal.continuousAt (Real.continuousAt_log hρ_pos.ne')).add
        continuousAt_const |>.continuousWithinAt
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) s ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s) := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      refine ⟨sh.Ψ₂_in_V_ext _ (hreg₂_sub (hseg_dom ρ hρ)), mem_ball.mpr ?_⟩
      have hsq := hdist_sq₂ _ (hreg₂_sub (hseg_dom ρ hρ))
      have hre_ρ : ((Real.log ρ : ℂ) + (φ_h : ℂ) * I).re = Real.log ρ := by simp
      rw [hre_ρ, Real.exp_log hρ_pos] at hsq
      have hu := hheight₂_3s ρ ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2, hs_pos]⟩ φ_h hφ_h
      have hu_sq : sh.u₂_norm ((Real.log ρ : ℂ) + (φ_h : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hlt_sq : dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 < (4 * s) ^ 2 := by
        dsimp only [seg]; rw [hsq]; nlinarith only [hu_sq, hρ.1, hρ.2, hs_pos]
      change dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) < 4 * s
      nlinarith only [hlt_sq, dist_nonneg (x := coordinateToEuclidean (Y (seg ρ))) (y := coordinateToEuclidean (Y y)), hs_pos]
    have hbase_B4 : seg ((4 / 5 : ℝ) * s) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) :=
      connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hs_pos])))) (hΨ₂_in_B2s φ_h hφ_h)
    have hcomp_eq := (connectedComponentIn_eq hbase_B4).symm
    change seg s ∈ thinSlabExtrinsicBallComponent Y V y (4 * s)
    unfold thinSlabExtrinsicBallComponent
    rw [← hcomp_eq]
    exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr (by linarith only [hs_pos]), rfl⟩ hseg_sub
      ⟨s, right_mem_Icc.mpr (by linarith only [hs_pos]), rfl⟩
  have hheight₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2),
      |sh.u₂ w| ≤ 4 * Real.exp w.re := by
    intro w hw
    have hw_U := hreg₂_sub hw
    have hbt := sh.Ψ₂_between_ext w hw_U
    have hm := hU_ext_sub_g w hw_U
    have hρ_ge : r_in_ext ≤ Real.exp w.re := by
      have h1 : 3 * s / 4 < Real.exp w.re := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * s / 4)]; exact Real.exp_lt_exp.mpr hw.1
      dsimp [r_in_ext]; linarith only [h1, hs_pos]
    have hu1 := sh.height_3ρ w hm.1 hρ_ge
    have hu2 := sh.height_3ρ (w + logarithmicGraphStep) hm.2 (by simpa [logarithmicGraphStep] using hρ_ge)
    have hre2 : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rw [hre2] at hu2
    have habs_norm : |sh.u₂_norm w| ≤ 3 * Real.exp w.re :=
      abs_le.mpr ⟨by linarith only [(abs_le.mp hu2).1, hbt.1], by linarith only [(abs_le.mp hu1).2, hbt.2]⟩
    have habs_eq : |sh.u₂ w| = |sh.u₂_norm w| := by
      rcases sh.choice with ⟨hff, _, _⟩ | ⟨hft, _, _⟩
      · rw [sh.u₂_norm_eq.1 hff]
      · rw [sh.u₂_norm_eq.2 hft]; simp
    rw [habs_eq]; linarith only [habs_norm, Real.exp_pos w.re]
  have hmapsTo_comp₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2),
      sh.Ψ₂ w ∈ thinSlabExtrinsicBallComponent Y V y R_loc := by
    let R₂ := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2)
    have hR₂_conv : Convex ℝ R₂ := by
      have hgt : ∀ {a b x y L : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → L < x → L < y → L < a * x + b * y := by
        intro a b x y L ha hb hab hx hy
        by_cases ha0 : a = 0
        · subst ha0; simp at hab; subst hab; simpa using hy
        · have h1 := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha0))
          have h2 := mul_le_mul_of_nonneg_left hy.le hb
          have h3 : L = a * L + b * L := by linear_combination -L * hab
          linarith only [h1, h2, h3]
      have hlt : ∀ {a b x y U : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < U → y < U → a * x + b * y < U := by
        intro a b x y U ha hb hab hx hy
        have h := hgt ha hb hab (show -U < -x by linarith only [hx]) (show -U < -y by linarith only [hy])
        linarith only [h]
      intro x hx z hz a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; exact hgt ha hb hab hx.1 hz.1
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; exact hlt ha hb hab hx.2.1 hz.2.1
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]; exact hgt ha hb hab hx.2.2.1 hz.2.2.1
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]; exact hlt ha hb hab hx.2.2.2 hz.2.2.2
    have hsub_R : sh.Ψ₂ '' R₂ ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) R_loc := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨sh.Ψ₂_in_V_ext w (hreg₂_sub hw), mem_ball.mpr ?_⟩
      have hsq := hdist_sq₂ w (hreg₂_sub hw)
      have habs : |sh.u₂_norm w| ≤ 4 * Real.exp w.re := by
        have h := hheight₂ w hw
        rcases sh.choice with ⟨hff, _, _⟩ | ⟨hft, _, _⟩
        · rwa [sh.u₂_norm_eq.1 hff]
        · rw [sh.u₂_norm_eq.2 hft]; simpa using h
      have hu_sq : sh.u₂_norm w ^ 2 ≤ (4 * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hρ_lt : Real.exp w.re < R_loc / (4 * C₂) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (4 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1
      have h5_lt : 5 * Real.exp w.re < R_loc := by
        have h1 : 5 * (R_loc / (4 * C₂)) ≤ 5 * (R_loc / 32) := by
          have := div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 32) (by linarith only [hC₂] : (32 : ℝ) ≤ 4 * C₂)
          linarith only [this]
        linarith only [hρ_lt, h1, hR_pos]
      have hlt_sq : dist (coordinateToEuclidean (Y (sh.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 < R_loc ^ 2 := by
        rw [hsq]; nlinarith only [hu_sq, h5_lt, Real.exp_pos w.re, hR_pos]
      change dist (coordinateToEuclidean (Y (sh.Ψ₂ w))) (coordinateToEuclidean (Y y)) < R_loc
      nlinarith only [hlt_sq, dist_nonneg (x := coordinateToEuclidean (Y (sh.Ψ₂ w))) (y := coordinateToEuclidean (Y y)), hR_pos]
    let w_b : ℂ := (Real.log ((4 / 5 : ℝ) * s) : ℂ) + (φ_h : ℂ) * I
    have hw_b : w_b ∈ R₂ :=
      ⟨by simp [w_b]; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
       by simp [w_b]; exact Real.log_lt_log (by positivity) (by linarith only [hs_out4, hs_pos]),
       by simp [w_b]; exact hφ_h.1, by simp [w_b]; exact hφ_h.2⟩
    have hwb_in : sh.Ψ₂ w_b ∈ thinSlabExtrinsicBallComponent Y V y R_loc :=
      connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [h4s_lt, hs_pos])))) (hΨ₂_in_B2s φ_h hφ_h)
    have hcomp_eq := (connectedComponentIn_eq hwb_in).symm
    intro w hw
    unfold thinSlabExtrinsicBallComponent
    rw [← hcomp_eq]
    exact (hR₂_conv.isPreconnected.image sh.Ψ₂ hmg₂_norm_Y.continuous).subset_connectedComponentIn
      ⟨w_b, hw_b, rfl⟩ hsub_R ⟨w, hw, rfl⟩
  have hdisj : Disjoint (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
      (sh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2)) := by
    rw [disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hpos := sh.NV_up_g w₁ hw₁
    have hneg := sh.Ψ₂_down_ext w₂ (hreg₂_sub hw₂)
    rw [hEq] at hneg
    linarith only [hpos, hneg]
  have hinter : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2),
      ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
        g.u w_lo < sh.u₂ w₂ ∧ sh.u₂ w₂ < g.u w_hi := by
    intro w₂ hw₂
    have hm := hU_ext_sub_g w₂ (hreg₂_sub hw₂)
    have hbt := sh.Ψ₂_between_ext w₂ (hreg₂_sub hw₂)
    have hexp_step : Complex.exp (w₂ + logarithmicGraphStep) = Complex.exp w₂ := by
      simp [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rcases sh.choice with ⟨hff, _, hu⟩ | ⟨hft, _, hu⟩
    · refine ⟨w₂ + logarithmicGraphStep, hm.2, w₂, hm.1, hexp_step, rfl, ?_, ?_⟩
      · have hu2 : sh.u₂_norm w₂ = sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.1 hff) w₂
        rw [← hu2, ← hu]; exact hbt.1
      · have hu2 : sh.u₂_norm w₂ = sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.1 hff) w₂
        rw [← hu2, ← hu]; exact hbt.2
    · refine ⟨w₂, hm.1, w₂ + logarithmicGraphStep, hm.2, rfl, hexp_step, ?_, ?_⟩
      · have hu2 : sh.u₂_norm w₂ = -sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.2 hft) w₂
        have hg2 : sh.u_norm w₂ = -g.u w₂ := congrFun hu w₂
        linarith only [hu2, hg2, hbt.2]
      · have hu2 : sh.u₂_norm w₂ = -sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.2 hft) w₂
        have hg2 : sh.u_norm (w₂ + logarithmicGraphStep) = -g.u (w₂ + logarithmicGraphStep) :=
          congrFun hu (w₂ + logarithmicGraphStep)
        linarith only [hu2, hg2, hbt.1]
  have hinter_inner : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (sh.α₂ + 4 * Real.pi) (N - 6),
      ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
      ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
        Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
        g.u w_lo < sh.u₂ w₂ ∧ sh.u₂ w₂ < g.u w_hi := by
    intro w₂ hw₂
    have hN6 : ((N - 6 : ℕ) : ℝ) + 4 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N - 2)
    have hα₂ : sh.α₂ = g.α + Real.pi := sh.α₂_eq
    have hw₂_full : w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) sh.α₂ (N - 2) :=
      ⟨hw₂.1, hw₂.2.1, by linarith only [hw₂.2.2.1, Real.pi_pos], by nlinarith only [hw₂.2.2.2, hN6, Real.pi_pos]⟩
    have hbt := sh.Ψ₂_between_ext w₂ (hreg₂_sub hw₂_full)
    have hm1 : w₂ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
      ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hs_pos])) hw₂.1,
       lt_trans hw₂.2.1 (Real.log_lt_log (by positivity) (by
         have hpos : 0 < R_loc / (4 * C₂) := by positivity
         linarith only [hpos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])),
       by rw [hα₂] at hw₂; linarith only [hw₂.2.2.1, Real.pi_pos],
       by rw [hα₂] at hw₂; nlinarith only [hw₂.2.2.2, hN6, Real.pi_pos]⟩
    have hm2 : w₂ + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
      ⟨by simpa [logarithmicGraphStep] using hm1.1,
       by simpa [logarithmicGraphStep] using hm1.2.1,
       by have him : (w₂ + logarithmicGraphStep).im = w₂.im + 2 * Real.pi := by simp [logarithmicGraphStep]
          rw [him]; linarith only [hm1.2.2.1, Real.pi_pos],
       by have him : (w₂ + logarithmicGraphStep).im = w₂.im + 2 * Real.pi := by simp [logarithmicGraphStep]
          rw [him]; rw [hα₂] at hw₂; nlinarith only [hw₂.2.2.2, hN6, Real.pi_pos]⟩
    have hexp_step : Complex.exp (w₂ + logarithmicGraphStep) = Complex.exp w₂ := by
      simp [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rcases sh.choice with ⟨hff, _, hu⟩ | ⟨hft, _, hu⟩
    · refine ⟨w₂ + logarithmicGraphStep, hm2, w₂, hm1, hexp_step, rfl, ?_, ?_⟩
      · have hu2 : sh.u₂_norm w₂ = sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.1 hff) w₂
        rw [← hu2, ← hu]; exact hbt.1
      · have hu2 : sh.u₂_norm w₂ = sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.1 hff) w₂
        rw [← hu2, ← hu]; exact hbt.2
    · refine ⟨w₂, hm1, w₂ + logarithmicGraphStep, hm2, rfl, hexp_step, ?_, ?_⟩
      · have hu2 : sh.u₂_norm w₂ = -sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.2 hft) w₂
        have hg2 : sh.u_norm w₂ = -g.u w₂ := congrFun hu w₂
        linarith only [hu2, hg2, hbt.2]
      · have hu2 : sh.u₂_norm w₂ = -sh.u₂ w₂ := congrFun (sh.u₂_norm_eq.2 hft) w₂
        have hg2 : sh.u_norm (w₂ + logarithmicGraphStep) = -g.u (w₂ + logarithmicGraphStep) :=
          congrFun hu (w₂ + logarithmicGraphStep)
        linarith only [hu2, hg2, hbt.1]
  exact ⟨{
    L_norm := sh.L_norm
    u_norm := sh.u_norm
    flipped := sh.flipped
    L_orth := sh.L_orth
    choice := sh.choice
    mg_norm := sh.mg_norm
    sep_norm := sh.sep_norm
    N_V := sh.N_V
    NV_cont := sh.NV_cont
    NV_unit := sh.NV_unit
    NV_up_g := sh.NV_up_g
    height_s := sh.height_s
    height_3s := sh.height_3s
    height_3ρ := sh.height_3ρ
    height_cone := sh.height_cone
    g_in_B2s := sh.g_in_B2s
    Ψ₂ := sh.Ψ₂
    u₂ := sh.u₂
    u₂_norm := sh.u₂_norm
    α₂ := sh.α₂
    α₂_eq := sh.α₂_eq
    u₂_norm_eq := sh.u₂_norm_eq
    Ψ₂_in_V_ext := sh.Ψ₂_in_V_ext
    Ψ₂_cont_ext := sh.Ψ₂_cont_ext
    Ψ₂_graph_ext := sh.Ψ₂_graph_ext
    Ψ₂_down_ext := sh.Ψ₂_down_ext
    Ψ₂_between_ext := sh.Ψ₂_between_ext
    injOn₂_ext := sh.injOn₂_ext
    band_eq_ext := sh.band_eq_ext
    mg₂ := hmg₂
    mapsTo_comp₂ := hmapsTo_comp₂
    injOn₂ := sh.injOn₂_ext.mono hreg₂_sub
    height₂ := hheight₂
    disjoint_graphs := hdisj
    Ψ₂_in_B2s := hΨ₂_in_B2s
    near_center₂ := hnear_center₂
    interleaved := hinter
    interleaved_inner := hinter_inner
  }⟩

/-- **Double-spiral construction (CM IV Prop II.1.3(a)+(b) in the thin-slab setting).** -/
theorem thinSlab_propII13_double_spiral
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂)
    (hIII24 : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧ ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_le : ε ≤ thinSlabPropII13Eps0 d₂)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂_min : thinSlabPropII13C2Min d₁ ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ thinSlabPropII13Beta C₂ * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Nonempty (ThinSlabDoubleSpiralData d g) := by
  obtain ⟨sh⟩ := thinSlab_propII13_other_half_sheet hd₁ hd₂_pos hIII24 d hp hR_pos hB hN hε_pos
    hε_milli hε_le hNε hC₂_min hscale hβ g
  exact thinSlab_propII13_double_spiral_of_sheet d hp hR_pos hN hε_pos
    (le_trans hε_le (min_le_left _ _)) (le_trans (le_max_left _ _) hC₂_min) hscale g sh

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_propII13_double_spiral_of_sheet
#print axioms TwoAxisHelicoid.thinSlab_propII13_double_spiral
