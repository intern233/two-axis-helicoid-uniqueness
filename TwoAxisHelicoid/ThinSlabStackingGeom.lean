import TwoAxisHelicoid.ThinSlabStackingStep

/-!
# Geometric helpers for unconditional CM IV single-step ordering

Provides the geometric estimates consumed by `ThinSlabStackingStepOrder` and `ThinSlabStackingOrder`:

* `ThinSlabPairGraph.vertical_coord_dev_le`: `|Y (g.Ψ w) 2 - Y y 2| ≤ |g.u w| + (1 / 1000) * exp w.re`;
* `thin_slab_horizontal_re_bound`: `Real.exp (hg.w_map ξ).re ≤ (11 / 10) * Real.exp ξ.re`;
* `ThinSlabOtherHalfData.second_graph_vertical_dev_le`: vertical height bound for `oh.Ψ₂` via `oh.interleaved`;
* `ThinSlabPairGraph.contMDiffAt_Ψ`, `intrinsicEDist_angular_le`, `intrinsicEDist_radial_le`:
  intrinsic length bounds for angular arcs and radial rays on `g.Ψ`;
* `thin_slab_extrinsicBallComponent_isOpen_compl_in_ball`: relative closedness of `Σ_{y, R}` inside
  `V ∩ X⁻¹(ball (X y) R)`;
* `thin_slab_propagate_sheet_lt_wide`: wide-band `[α_h + 3π/2, α_h + 2π(part3N - 2) - 3π/2]`
  version of `thin_slab_propagate_sheet_lt`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter MeasureTheory Manifold Bundle
open DifferentialGeometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Orthogonality-based vertical deviation and horizontal radius comparison -/

/-- Orthogonal frame tilt `≤ 1 / 1000` implies `|Y (g.Ψ w) 2 - Y y 2| ≤ |g.u w| + (1 / 1000) * exp w.re`. -/
theorem ThinSlabPairGraph.vertical_coord_dev_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    |Y (g.Ψ w) 2 - Y y 2| ≤ |g.u w| + (1 / 1000) * Real.exp w.re := by
  set a := g.T ![0, 0, 1]
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 * 0 + 0 * 0 + 1 * 1 at h1
    nlinarith only [h1]
  have ha2_le : |a 2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [ha_unit, sq_nonneg (a 0), sq_nonneg (a 1)]) zero_le_one
  have hsin_sq : a 0 ^ 2 + a 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hv2 : Y (g.Ψ w) 2 - Y y 2 =
      (exp w).re * a 0 + (exp w).im * a 1 + g.u w * a 2 := by
    have hdot : (Y (g.Ψ w) - Y y) ⬝ᵥ ![0, 0, 1] = g.T (Y (g.Ψ w) - Y y) ⬝ᵥ g.T ![0, 0, 1] :=
      (g.mg.orthogonal _ _).symm
    rw [g.mg.graph w hw] at hdot
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add] at hdot
    exact hdot
  have hexp_sq : (exp w).re ^ 2 + (exp w).im ^ 2 = Real.exp w.re ^ 2 := by
    have h1 : ‖exp w‖ ^ 2 = (exp w).re ^ 2 + (exp w).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h1, Complex.norm_exp]
  have hcs : ((exp w).re * a 0 + (exp w).im * a 1) ^ 2 ≤ ((1 / 1000) * Real.exp w.re) ^ 2 := by
    have h1 : ((exp w).re * a 0 + (exp w).im * a 1) ^ 2 ≤
        ((exp w).re ^ 2 + (exp w).im ^ 2) * (a 0 ^ 2 + a 1 ^ 2) := by
      nlinarith only [sq_nonneg ((exp w).re * a 1 - (exp w).im * a 0)]
    have h2 : Real.exp w.re ^ 2 * (a 0 ^ 2 + a 1 ^ 2) ≤ Real.exp w.re ^ 2 * (1 / 1000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)
    rw [hexp_sq] at h1
    linarith only [h1, h2, show Real.exp w.re ^ 2 * (1 / 1000 : ℝ) ^ 2 = ((1 / 1000) * Real.exp w.re) ^ 2 by ring]
  have hδ : |(exp w).re * a 0 + (exp w).im * a 1| ≤ (1 / 1000) * Real.exp w.re :=
    abs_le_of_sq_le_sq hcs (by positivity)
  have hu_mul : |g.u w * a 2| ≤ |g.u w| := by
    rw [abs_mul]; nlinarith only [ha2_le, abs_nonneg (g.u w)]
  rw [hv2]
  exact (abs_add_le _ _).trans (by linarith only [hδ, hu_mul])

/-- Horizontal re-graphing `hg.w_map` preserves radial scale up to factor `11 / 10`:
`Real.exp (hg.w_map ξ).re ≤ (11 / 10) * Real.exp ξ.re`. -/
theorem thin_slab_horizontal_re_bound {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y : M} {s R_loc : ℝ} {g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃}
    (hg : ThinSlabHorizontalPairGraph c d g)
    (hs : 0 < s)
    {ξ : ℂ} (hξ : ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5)) :
    Real.exp (hg.w_map ξ).re ≤ (11 / 10) * Real.exp ξ.re := by
  set w := hg.w_map ξ
  have hw_res := hg.mapsTo_w hξ
  have hN30 := part3N_ge_30
  have hpi3 := Real.pi_gt_three
  have hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N := by
    have hcast : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
      simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
    have him2 : w.im < g.α + 4 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
      simpa [hcast] using hw_res.2.2.2
    exact ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hs])) hw_res.1, hw_res.2.1,
      by linarith only [hw_res.2.2.1, hpi3], by linarith only [him2, hpi3]⟩
  set a := g.T ![0, 0, 1]
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 * 0 + 0 * 0 + 1 * 1 at h1
    nlinarith only [h1]
  have ha2_le : |a 2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [ha_unit, sq_nonneg (a 0), sq_nonneg (a 1)]) zero_le_one
  have hsin_sq : a 0 ^ 2 + a 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg.htilt_g 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hnorm_eq : (Y (g.Ψ w) - Y y) ⬝ᵥ (Y (g.Ψ w) - Y y) =
      g.T (Y (g.Ψ w) - Y y) ⬝ᵥ g.T (Y (g.Ψ w) - Y y) := (g.mg.orthogonal _ _).symm
  have hlhs : (Y (g.Ψ w) - Y y) ⬝ᵥ (Y (g.Ψ w) - Y y) =
      Real.exp ξ.re ^ 2 + (Y (g.Ψ w) 2 - Y y 2) ^ 2 := by
    have hgh := hg.mg_h.graph ξ hξ
    change Y (g.Ψ w) - Y y = logarithmicGraph hg.u_h ξ at hgh
    have h2 : Y (g.Ψ w) 2 - Y y 2 = hg.u_h ξ := by
      have := congrFun hgh 2; simpa [logarithmicGraph] using this
    rw [hgh, h2]
    have hexp : (exp ξ).re ^ 2 + (exp ξ).im ^ 2 = Real.exp ξ.re ^ 2 := by
      have h1 : ‖exp ξ‖ ^ 2 = (exp ξ).re ^ 2 + (exp ξ).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← h1, Complex.norm_exp]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith only [hexp, show (exp ξ).re * (exp ξ).re + (exp ξ).im * (exp ξ).im + hg.u_h ξ * hg.u_h ξ =
      ((exp ξ).re ^ 2 + (exp ξ).im ^ 2) + hg.u_h ξ ^ 2 by ring]
  have hrhs : g.T (Y (g.Ψ w) - Y y) ⬝ᵥ g.T (Y (g.Ψ w) - Y y) =
      Real.exp w.re ^ 2 + g.u w ^ 2 := by
    rw [g.mg.graph w hw]
    have hexp : (exp w).re ^ 2 + (exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h1 : ‖exp w‖ ^ 2 = (exp w).re ^ 2 + (exp w).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← h1, Complex.norm_exp]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith only [hexp, show (exp w).re * (exp w).re + (exp w).im * (exp w).im + g.u w * g.u w =
      ((exp w).re ^ 2 + (exp w).im ^ 2) + g.u w ^ 2 by ring]
  have hv2 : |Y (g.Ψ w) 2 - Y y 2| ≤ |g.u w| + (1 / 1000) * Real.exp w.re :=
    g.vertical_coord_dev_le hg.htilt_g hw
  have hscale : 4 * c.C₂ * s < R_loc := by
    have hC₂ : 8 ≤ c.C₂ := c.hC₂
    have hC₄ : 32 ≤ c.C₄ := c.hC₄
    have hCbar_pos : 0 < c.Cbar := by
      have h1 : 0 < 64 * c.C₂ * c.C₄ := by positivity
      linarith only [h1, c.hCbar_ge_C₄]
    have hmul : s * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hg.hs_Cbar
    have h1 : 8 * c.C₂ < c.Cbar := by
      have h2 : 8 * c.C₂ < 64 * c.C₂ * c.C₄ := by nlinarith only [hC₂, hC₄]
      linarith only [h2, c.hCbar_ge_C₄]
    nlinarith only [h1, hmul, hs, hC₂]
  have hu_bd : |g.u w| ≤ 4 * Real.exp w.re :=
    g.height_linear_bound (le_trans (by norm_num) part3N_ge_30) hs (by linarith only [c.hC₂])
      hscale c.hε_pos.le (c.hε_height_budget.trans (by norm_num)) w hw hw_res.1.le
  have hv2_sq : (Y (g.Ψ w) 2 - Y y 2) ^ 2 ≤ g.u w ^ 2 + (1 / 40) * Real.exp w.re ^ 2 := by
    have h1 : (Y (g.Ψ w) 2 - Y y 2) ^ 2 ≤ (|g.u w| + (1 / 1000) * Real.exp w.re) ^ 2 := by
      rw [← sq_abs (Y (g.Ψ w) 2 - Y y 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hv2 2
    have h2 : |g.u w| ^ 2 = g.u w ^ 2 := sq_abs _
    have h3 : (|g.u w| + (1 / 1000) * Real.exp w.re) ^ 2 ≤ g.u w ^ 2 + (1 / 40) * Real.exp w.re ^ 2 := by
      nlinarith only [h2, hu_bd, Real.exp_pos w.re]
    exact h1.trans h3
  have hsq : Real.exp w.re ^ 2 ≤ ((11 / 10) * Real.exp ξ.re) ^ 2 := by
    rw [hlhs, hrhs] at hnorm_eq
    nlinarith only [hnorm_eq, hv2_sq, Real.exp_pos w.re, Real.exp_pos ξ.re]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Vertical deviation bound for the second multivalued graph `oh.Ψ₂` via `oh.interleaved`. -/
theorem ThinSlabOtherHalfData.second_graph_vertical_dev_le {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M}
    {r β : ℝ} {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃}
    (oh : ThinSlabOtherHalfData d g)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc)
    (hε0 : 0 < ε) (hε_le : ε ≤ part3Eps)
    (htilt : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000)
    {w₂ : ℂ} (hw₂ : w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (part3N - 2))
    {R_in : ℝ} (hRin_ge : s ≤ R_in) (hw₂_re : Real.exp w₂.re ≤ R_in) :
    |Y (oh.Ψ₂ w₂) 2 - Y y 2| ≤ (7 / 4) * s + (1 / 40) * R_in := by
  obtain ⟨w_lo, hw_lo, w_hi, hw_hi, hexp_lo, hexp_hi, hlo_lt, hlt_hi⟩ := oh.interleaved w₂ hw₂
  have hre_lo : Real.exp w_lo.re = Real.exp w₂.re := by
    simpa only [Complex.norm_exp] using congrArg norm hexp_lo
  have hre_hi : Real.exp w_hi.re = Real.exp w₂.re := by
    simpa only [Complex.norm_exp] using congrArg norm hexp_hi
  have hu_lo := g.height_near_center_bound hs hC₂ hscale hε0 hε_le hw_lo hRin_ge (by rwa [hre_lo])
  have hu_hi := g.height_near_center_bound hs hC₂ hscale hε0 hε_le hw_hi hRin_ge (by rwa [hre_hi])
  have hu₂ : |oh.u₂ w₂| ≤ (7 / 4) * s + (1 / 50) * R_in := by
    rw [abs_le] at hu_lo hu_hi ⊢
    constructor <;> linarith only [hu_lo.1, hu_hi.2, hlo_lt, hlt_hi]
  -- Repeat orthogonality vertical bound on `oh.mg₂` (same frame `g.T`).
  set a := g.T ![0, 0, 1]
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 * 0 + 0 * 0 + 1 * 1 at h1
    nlinarith only [h1]
  have ha2_le : |a 2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [ha_unit, sq_nonneg (a 0), sq_nonneg (a 1)]) zero_le_one
  have hsin_sq : a 0 ^ 2 + a 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hv2 : Y (oh.Ψ₂ w₂) 2 - Y y 2 =
      (exp w₂).re * a 0 + (exp w₂).im * a 1 + oh.u₂ w₂ * a 2 := by
    have hdot : (Y (oh.Ψ₂ w₂) - Y y) ⬝ᵥ ![0, 0, 1] = g.T (Y (oh.Ψ₂ w₂) - Y y) ⬝ᵥ g.T ![0, 0, 1] :=
      (g.mg.orthogonal _ _).symm
    rw [oh.mg₂.graph w₂ hw₂] at hdot
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add] at hdot
    exact hdot
  have hexp_sq : (exp w₂).re ^ 2 + (exp w₂).im ^ 2 = Real.exp w₂.re ^ 2 := by
    have h1 : ‖exp w₂‖ ^ 2 = (exp w₂).re ^ 2 + (exp w₂).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h1, Complex.norm_exp]
  have hcs : ((exp w₂).re * a 0 + (exp w₂).im * a 1) ^ 2 ≤ ((1 / 1000) * Real.exp w₂.re) ^ 2 := by
    have h1 : ((exp w₂).re * a 0 + (exp w₂).im * a 1) ^ 2 ≤
        ((exp w₂).re ^ 2 + (exp w₂).im ^ 2) * (a 0 ^ 2 + a 1 ^ 2) := by
      nlinarith only [sq_nonneg ((exp w₂).re * a 1 - (exp w₂).im * a 0)]
    have h2 : Real.exp w₂.re ^ 2 * (a 0 ^ 2 + a 1 ^ 2) ≤ Real.exp w₂.re ^ 2 * (1 / 1000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)
    rw [hexp_sq] at h1
    linarith only [h1, h2, show Real.exp w₂.re ^ 2 * (1 / 1000 : ℝ) ^ 2 = ((1 / 1000) * Real.exp w₂.re) ^ 2 by ring]
  have hδ : |(exp w₂).re * a 0 + (exp w₂).im * a 1| ≤ (1 / 1000) * Real.exp w₂.re :=
    abs_le_of_sq_le_sq hcs (by positivity)
  have hu_mul : |oh.u₂ w₂ * a 2| ≤ |oh.u₂ w₂| := by
    rw [abs_mul]; nlinarith only [ha2_le, abs_nonneg (oh.u₂ w₂)]
  rw [hv2]
  have htri := abs_add_le ((exp w₂).re * a 0 + (exp w₂).im * a 1) (oh.u₂ w₂ * a 2)
  linarith only [htri, hδ, hu_mul, hu₂, hw₂_re, hRin_ge, hs]

/-! ## Smoothness of `g.Ψ` and intrinsic curve length bounds -/

/-- `g.Ψ` is `ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞` at every point of `almostFlatLogRegion`. -/
theorem ThinSlabPairGraph.contMDiffAt_Ψ {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ g.Ψ w₀ := by
  let Ω := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  have hΩ_open : IsOpen Ω := isOpen_almostFlatLogRegion _ _ _ _
  let e := chartAt ℂ (g.Ψ w₀)
  have hp_src : g.Ψ w₀ ∈ e.source := mem_chart_source ℂ (g.Ψ w₀)
  set z₀ : ℂ := e (g.Ψ w₀)
  obtain ⟨hf_sm, hf_inj⟩ := d.regular (g.Ψ w₀) z₀ (e.map_source hp_src)
  let f : ℂ → Fin 3 → ℝ := Y ∘ e.symm
  let ψ : ℂ → ℂ := e ∘ g.Ψ
  have hΨ_cont : ContinuousAt g.Ψ w₀ := g.mg.continuous.continuousAt (hΩ_open.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΨ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] fun w => Y y + g.T.symm (logarithmicGraph g.u w) := by
    filter_upwards [hΩ_open.mem_nhds hw₀, hΨ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hw hwsrc
    change Y (e.symm (e (g.Ψ w))) = Y y + g.T.symm (logarithmicGraph g.u w)
    rw [e.left_inv hwsrc]
    have hgr := congrArg g.T.symm (g.mg.graph w hw)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
    ext j; have hj := congrFun hgr j; simp only [Pi.sub_apply] at hj; simp [Pi.add_apply]; linarith only [hj]
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (contDiffAt_const.add (g.T.symm.contDiff.contDiffAt.comp _
      (logarithmicGraph_contDiffAt (g.mg.smooth w₀ hw₀)))).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ := contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  have hfun : (extChartAt 𝓘(ℝ,ℂ) (g.Ψ w₀) ∘ g.Ψ ∘ (extChartAt 𝓘(ℝ,ℂ) w₀).symm) = ψ := by
    ext x; simp [extChartAt, ψ, e]
  have hpt : (extChartAt 𝓘(ℝ,ℂ) w₀) w₀ = w₀ := by simp
  rw [contMDiffAt_iff, hfun, hpt]
  exact ⟨hΨ_cont, hψ_sm.contDiffWithinAt⟩

/-- General speed-bound intrinsic distance estimate along a smooth curve `γ_w : ℝ → ℂ` in `g.Ψ`. -/
theorem ThinSlabPairGraph.intrinsicEDist_curve_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {γ_w : ℝ → ℂ} {L : ℝ} (_hL : 0 ≤ L)
    (hγ_sm : ContDiff ℝ ∞ γ_w)
    (hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_w t ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t‖ ≤ L) :
    thinSlabIntrinsicEDist d (g.Ψ (γ_w 0)) (g.Ψ (γ_w 1)) ≤ ENNReal.ofReal L := by
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  let γ : ℝ → M := g.Ψ ∘ γ_w
  have hγ_mdiff : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := by
    intro t ht
    have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 g.Ψ (γ_w t) := (g.contMDiffAt_Ψ (hγ_mem t ht)).of_le (by simp)
    have h2 : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ_w t := (hγ_sm.contDiffAt.contMDiffAt).of_le (by simp)
    exact (h1.comp t h2).contMDiffWithinAt
  have hdist : riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ pathELength 𝓘(ℝ,ℂ) γ 0 1 :=
    riemannianEDist_le_pathELength hγ_mdiff rfl rfl zero_le_one
  change riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ ENNReal.ofReal L
  refine hdist.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ ≤ ENNReal.ofReal L := by
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ t := by
      have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 g.Ψ (γ_w t) := (g.contMDiffAt_Ψ (hγ_mem t ht)).of_le (by simp)
      have h2 : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ_w t := (hγ_sm.contDiffAt.contMDiffAt).of_le (by simp)
      exact h1.comp t h2
    have hnorm1 : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ =
        ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)‖ :=
      euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)
    have hcomp : mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1) =
        mvfderiv 𝓘(ℝ,ℝ) ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 := by
      rw [mvfderiv_comp_apply t ((thinSlabEuclideanSmooth d).mdifferentiable one_ne_zero (γ t))
        (hγ_at.mdifferentiableAt one_ne_zero)]
    have hmv : mvfderiv 𝓘(ℝ,ℝ) ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t := by
      rw [mvfderiv, mfderiv_eq_fderiv]; rfl
    have hev : (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) =ᶠ[𝓝 t]
        fun τ : ℝ => coordinateToEuclidean (Y y) +
          coordinateToEuclidean (g.T.symm (logarithmicGraph g.u (γ_w τ))) := by
      have hΩ_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
        isOpen_almostFlatLogRegion _ _ _ _
      filter_upwards [hγ_sm.continuous.continuousAt.eventually (hΩ_open.mem_nhds (hγ_mem t ht))] with τ hτ
      have hgr := congrArg g.T.symm (g.mg.graph (γ_w τ) hτ)
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
      have hY : Y (γ τ) = Y y + g.T.symm (logarithmicGraph g.u (γ_w τ)) := by
        ext j; have hj := congrFun hgr j; simp only [Pi.sub_apply] at hj; simp [γ, Pi.add_apply]; linarith only [hj]
      rw [hY, map_add]
    have hd_lg : DifferentiableAt ℝ (fun τ : ℝ => logarithmicGraph g.u (γ_w τ)) t :=
      ((logarithmicGraph_contDiffAt (g.mg.smooth (γ_w t) (hγ_mem t ht))).comp t
        hγ_sm.contDiffAt).differentiableAt (by simp)
    have hderiv_eq : deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t =
        coordinateToEuclidean (g.T.symm (deriv (fun τ : ℝ => logarithmicGraph g.u (γ_w τ)) t)) := by
      rw [hev.deriv_eq, deriv_const_add]
      have h1 := ((coordinateToEuclidean.comp g.T.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
        hd_lg.hasDerivAt).deriv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h1
    have hderiv_lg : deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t =
        coordinateToEuclidean (deriv (fun τ : ℝ => logarithmicGraph g.u (γ_w τ)) t) := by
      have h1 := (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t hd_lg.hasDerivAt).deriv
      simpa only [Function.comp_def] using h1
    have hnorm_eq : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ =
        ‖deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t‖ := by
      rw [hnorm1, hcomp, hmv, hderiv_eq, hderiv_lg, orthogonal_coord_norm_eq (orthogonal_symm g.mg.orthogonal)]
    rw [← ofReal_norm, hnorm_eq]
    exact ENNReal.ofReal_le_ofReal (hspeed t ht)
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal L := setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal L * volume (Icc (0 : ℝ) 1) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal L := by simp [Real.volume_Icc]

/-- Angular arc intrinsic distance bound at fixed radius `r` on `g.Ψ`. -/
theorem ThinSlabPairGraph.intrinsicEDist_angular_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
    (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000) {ρ θ₁ θ₂ : ℝ}
    (hρ_lo : s / 4 < ρ) (hρ_hi : ρ < R_loc / (2 * C₂))
    (hθ₁_lo : g.α < θ₁) (hθ₁_hi : θ₁ < g.α + 2 * Real.pi * (part3N : ℝ))
    (hθ₂_lo : g.α < θ₂) (hθ₂_hi : θ₂ < g.α + 2 * Real.pi * (part3N : ℝ)) :
    thinSlabIntrinsicEDist d
      (g.Ψ ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I))
      (g.Ψ ((Real.log ρ : ℂ) + (θ₂ : ℂ) * I)) ≤
      ENNReal.ofReal ((101 / 100) * ρ * |θ₂ - θ₁|) := by
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_lo
  let γ_w : ℝ → ℂ := fun τ => (Real.log ρ : ℂ) + ((θ₁ + τ * (θ₂ - θ₁) : ℝ) : ℂ) * I
  have hγ_sm : ContDiff ℝ ∞ γ_w := by
    change ContDiff ℝ ∞ (fun τ : ℝ => (Real.log ρ : ℂ) + (Complex.ofRealCLM (θ₁ + τ * (θ₂ - θ₁))) * I)
    fun_prop
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_w t ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N := by
    intro t ht
    refine ⟨by simp [γ_w]; exact Real.log_lt_log (by positivity) hρ_lo,
      by simp [γ_w]; exact Real.log_lt_log hρ_pos hρ_hi, ?_, ?_⟩
    · simp only [γ_w, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
      by_cases hle : θ₁ ≤ θ₂ <;> nlinarith only [hθ₁_lo, hθ₂_lo, ht.1, ht.2, hle]
    · simp only [γ_w, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
      by_cases hle : θ₁ ≤ θ₂ <;> nlinarith only [hθ₁_hi, hθ₂_hi, ht.1, ht.2, hle]
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t‖ ≤
        (101 / 100) * ρ * |θ₂ - θ₁| := by
    intro t ht
    set zt := γ_w t
    have hzt := hγ_mem t ht
    have hline : HasDerivAt γ_w (((θ₂ - θ₁ : ℝ) : ℂ) * I) t := by
      have h1 : HasDerivAt (fun τ : ℝ => θ₁ + τ * (θ₂ - θ₁)) (θ₂ - θ₁) t := by
        simpa using ((hasDerivAt_id t).mul_const (θ₂ - θ₁)).const_add θ₁
      simpa [γ_w] using (h1.ofReal_comp.mul_const I).const_add (Real.log ρ : ℂ)
    have hdu := (g.mg.smooth zt hzt).differentiableAt (by simp)
    have hd_lg : HasDerivAt (fun τ : ℝ => logarithmicGraph g.u (γ_w τ))
        (fderiv ℝ (logarithmicGraph g.u) zt (((θ₂ - θ₁ : ℝ) : ℂ) * I)) t := by
      have h := ((logarithmicGraph_contDiffAt (g.mg.smooth zt hzt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def] using h
    have hd_euc := (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t hd_lg).deriv
    change deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t = _ at hd_euc
    rw [hd_euc, logarithmicGraph_fderiv hdu]
    have hre_zt : zt.re = Real.log ρ := by simp [zt, γ_w]
    have hnorm_e : ‖(((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt‖ = ρ * |θ₂ - θ₁| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one,
        Complex.norm_exp, hre_zt, Real.exp_log hρ_pos]; ring
    have hg := g.mg.gradient zt hzt
    have hesq : Real.exp (2 * zt.re) = ρ ^ 2 := by
      rw [hre_zt, show 2 * Real.log ρ = Real.log ρ + Real.log ρ by ring, Real.exp_add, Real.exp_log hρ_pos]; ring
    rw [hesq] at hg
    have hI_sq : fderiv ℝ g.u zt I ^ 2 ≤ (ε * ρ) ^ 2 := by nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt 1)]
    have hsm : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) = (θ₂ - θ₁) * fderiv ℝ g.u zt I := by
      rw [show ((θ₂ - θ₁ : ℝ) : ℂ) * I = (θ₂ - θ₁) • I by simp [Complex.real_smul], map_smul, smul_eq_mul]
    have hdu_sq : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) ^ 2 ≤ (ε * (ρ * |θ₂ - θ₁|)) ^ 2 := by
      have h2 : (θ₂ - θ₁) ^ 2 = |θ₂ - θ₁| ^ 2 := (sq_abs _).symm
      rw [hsm, mul_pow, h2]
      have h1 : |θ₂ - θ₁| ^ 2 * fderiv ℝ g.u zt I ^ 2 ≤ |θ₂ - θ₁| ^ 2 * (ε * ρ) ^ 2 :=
        mul_le_mul_of_nonneg_left hI_sq (sq_nonneg _)
      linarith only [h1, show |θ₂ - θ₁| ^ 2 * (ε * ρ) ^ 2 = (ε * (ρ * |θ₂ - θ₁|)) ^ 2 by ring]
    have hnorm_sq : ‖coordinateToEuclidean ![((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re,
        ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im,
        fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I)]‖ ^ 2 ≤ ((101 / 100) * ρ * |θ₂ - θ₁|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hreim : ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re ^ 2 +
          ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im ^ 2 = (ρ * |θ₂ - θ₁|) ^ 2 := by
        have h1 : ‖(((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt‖ ^ 2 =
            ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re ^ 2 +
            ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h1, hnorm_e]
      have hε_sq : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε1000 2
      have hdu2 : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * (ρ * |θ₂ - θ₁|) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg (ρ * |θ₂ - θ₁|))
        linarith only [hdu_sq, h3, show (ε * (ρ * |θ₂ - θ₁|)) ^ 2 = ε ^ 2 * (ρ * |θ₂ - θ₁|) ^ 2 by ring]
      nlinarith only [hreim, hdu2, sq_nonneg (ρ * |θ₂ - θ₁|)]
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  have hres := g.intrinsicEDist_curve_le (by positivity) hγ_sm hγ_mem hspeed
  simpa [γ_w] using hres

/-- Radial ray intrinsic distance bound at fixed angle `θ` on `g.Ψ`. -/
theorem ThinSlabPairGraph.intrinsicEDist_radial_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
    (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000) {ρ₁ ρ₂ θ : ℝ}
    (hρ₁_lo : s / 4 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂_hi : ρ₂ < R_loc / (2 * C₂))
    (hθ_lo : g.α < θ) (hθ_hi : θ < g.α + 2 * Real.pi * (part3N : ℝ)) :
    thinSlabIntrinsicEDist d
      (g.Ψ ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I))
      (g.Ψ ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)) ≤
      ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by
  have hρ₁_pos : 0 < ρ₁ := lt_trans (by positivity) hρ₁_lo
  let r_fun : ℝ → ℝ := fun τ => ρ₁ + τ * (ρ₂ - ρ₁)
  let γ_w : ℝ → ℂ := fun τ => (Real.log (r_fun τ) : ℂ) + (θ : ℂ) * I
  have hr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r_fun t := fun t ht => by
    dsimp [r_fun]; nlinarith only [hρ₁_pos, hρ₁₂, ht.1]
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_w t ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N := by
    intro t ht
    have hlo : s / 4 < r_fun t := by dsimp [r_fun]; nlinarith only [hρ₁_lo, hρ₁₂, ht.1]
    have hhi : r_fun t < R_loc / (2 * C₂) := by dsimp [r_fun]; nlinarith only [hρ₂_hi, hρ₁₂, ht.2]
    exact ⟨by simp [γ_w]; exact Real.log_lt_log (by positivity) hlo,
      by simp [γ_w]; exact Real.log_lt_log (hr_pos t ht) hhi,
      by simpa [γ_w] using hθ_lo, by simpa [γ_w] using hθ_hi⟩
  have hγ_sm_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ_w t := fun t ht => by
    have hr_sm : ContDiffAt ℝ ∞ r_fun t := by dsimp [r_fun]; fun_prop
    have hlog_sm : ContDiffAt ℝ ∞ (fun τ => Real.log (r_fun τ)) t :=
      (Real.contDiffAt_log.mpr (hr_pos t ht).ne').comp t hr_sm
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t hlog_sm).add contDiffAt_const
  -- Use `riemannianEDist_le_pathELength` directly with `ContMDiffOn` on `Icc 0 1`.
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  let γ : ℝ → M := g.Ψ ∘ γ_w
  have hγ_at : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ t := fun t ht =>
    ((g.contMDiffAt_Ψ (hγ_mem t ht)).of_le (by simp)).comp t ((hγ_sm_at t ht).contMDiffAt.of_le (by simp))
  have hdist : riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ pathELength 𝓘(ℝ,ℂ) γ 0 1 :=
    riemannianEDist_le_pathELength (fun t ht => (hγ_at t ht).contMDiffWithinAt) rfl rfl zero_le_one
  have hγ0 : γ 0 = g.Ψ ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) := by simp [γ, γ_w, r_fun]
  have hγ1 : γ 1 = g.Ψ ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I) := by simp [γ, γ_w, r_fun]
  rw [← hγ0, ← hγ1]
  change riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁))
  refine hdist.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ ≤ ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by
    intro t ht
    set zt := γ_w t
    have hzt := hγ_mem t ht
    have hrt := hr_pos t ht
    have hnorm1 : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ =
        ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)‖ :=
      euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)
    have hcomp : mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1) =
        deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t := by
      rw [← mvfderiv_comp_apply t ((thinSlabEuclideanSmooth d).mdifferentiable one_ne_zero (γ t))
        ((hγ_at t ht).mdifferentiableAt one_ne_zero), mvfderiv, mfderiv_eq_fderiv]; rfl
    have hev : (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) =ᶠ[𝓝 t]
        fun τ : ℝ => coordinateToEuclidean (Y y) +
          coordinateToEuclidean (g.T.symm (logarithmicGraph g.u (γ_w τ))) := by
      have hΩ_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N) :=
        isOpen_almostFlatLogRegion _ _ _ _
      filter_upwards [(hγ_sm_at t ht).continuousAt.eventually (hΩ_open.mem_nhds hzt)] with τ hτ
      have hgr := congrArg g.T.symm (g.mg.graph (γ_w τ) hτ)
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
      have hY : Y (γ τ) = Y y + g.T.symm (logarithmicGraph g.u (γ_w τ)) := by
        ext j; have hj := congrFun hgr j; simp only [Pi.sub_apply] at hj; simp [γ, Pi.add_apply]; linarith only [hj]
      rw [hY, map_add]
    have hline : HasDerivAt γ_w (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) t := by
      have h1 : HasDerivAt r_fun (ρ₂ - ρ₁) t := by
        simpa [r_fun] using ((hasDerivAt_id t).mul_const (ρ₂ - ρ₁)).const_add ρ₁
      have h2 : HasDerivAt (fun τ => Real.log (r_fun τ)) ((ρ₂ - ρ₁) / r_fun t) t := by
        simpa [div_eq_mul_inv] using h1.log hrt.ne'
      simpa [γ_w] using h2.ofReal_comp.add_const ((θ : ℂ) * I)
    have hdu := (g.mg.smooth zt hzt).differentiableAt (by simp)
    have hd_lg : HasDerivAt (fun τ : ℝ => logarithmicGraph g.u (γ_w τ))
        (fderiv ℝ (logarithmicGraph g.u) zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ)) t := by
      have h := ((logarithmicGraph_contDiffAt (g.mg.smooth zt hzt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def] using h
    have hderiv_eq : deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t =
        coordinateToEuclidean (g.T.symm (fderiv ℝ (logarithmicGraph g.u) zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ))) := by
      rw [hev.deriv_eq, deriv_const_add]
      have h1 := ((coordinateToEuclidean.comp g.T.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hd_lg).deriv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h1
    have hre_zt : zt.re = Real.log (r_fun t) := by simp [zt, γ_w]
    have hnorm_e : ‖(((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt‖ = ρ₂ - ρ₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hρ₁₂) hrt.le),
        Complex.norm_exp, hre_zt, Real.exp_log hrt, div_mul_cancel₀ _ hrt.ne']
    have hg := g.mg.gradient zt hzt
    have hesq : Real.exp (2 * zt.re) = r_fun t ^ 2 := by
      rw [hre_zt, show 2 * Real.log (r_fun t) = Real.log (r_fun t) + Real.log (r_fun t) by ring,
        Real.exp_add, Real.exp_log hrt]; ring
    rw [hesq] at hg
    have h1_sq : fderiv ℝ g.u zt 1 ^ 2 ≤ (ε * r_fun t) ^ 2 := by
      nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt I)]
    have hsm : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) = ((ρ₂ - ρ₁) / r_fun t) * fderiv ℝ g.u zt 1 := by
      rw [show (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) = ((ρ₂ - ρ₁) / r_fun t) • (1 : ℂ) by simp [Complex.real_smul],
        map_smul, smul_eq_mul]
    have hdu_sq : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) ^ 2 ≤ (ε * (ρ₂ - ρ₁)) ^ 2 := by
      rw [hsm, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left h1_sq (sq_nonneg ((ρ₂ - ρ₁) / r_fun t))
      have h2 : ((ρ₂ - ρ₁) / r_fun t) ^ 2 * (ε * r_fun t) ^ 2 = (ε * (ρ₂ - ρ₁)) ^ 2 := by
        field_simp [hrt.ne']
      linarith only [h1, h2]
    have hnorm_sq : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ ^ 2 ≤ ((101 / 100) * (ρ₂ - ρ₁)) ^ 2 := by
      rw [hnorm1, hcomp, hderiv_eq, orthogonal_coord_norm_eq (orthogonal_symm g.mg.orthogonal),
        logarithmicGraph_fderiv hdu, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hreim : ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).re ^ 2 +
          ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).im ^ 2 = (ρ₂ - ρ₁) ^ 2 := by
        have h1 : ‖(((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt‖ ^ 2 =
            ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).re ^ 2 +
            ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h1, hnorm_e]
      have hε_sq : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε1000 2
      have hdu2 : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * (ρ₂ - ρ₁) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg (ρ₂ - ρ₁))
        linarith only [hdu_sq, h3, show (ε * (ρ₂ - ρ₁)) ^ 2 = ε ^ 2 * (ρ₂ - ρ₁) ^ 2 by ring]
      nlinarith only [hreim, hdu2, sq_nonneg (ρ₂ - ρ₁)]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq hnorm_sq (by nlinarith only [hρ₁₂]))
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) * volume (Icc (0 : ℝ) 1) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by simp [Real.volume_Icc]

/-! ## Relative closedness of `Σ_{y, R}` inside `V ∩ X⁻¹(ball (X y) R)` -/

/-- Inside the open set `W = V ∩ X⁻¹(ball (X y) R)` on a manifold `M`, the complement
`W \ Σ_{y, R}` is open (every point of `W \ Σ_{y, R}` has a connected open chart neighborhood
contained in `W` and disjoint from `Σ_{y, R}`). -/
theorem thin_slab_extrinsicBallComponent_compl_isOpen {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β) (y : M) (R : ℝ) :
    IsOpen ((V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) R) \
      thinSlabExtrinsicBallComponent Y V y R) := by
  set W : Set M := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) R
  have hW_open : IsOpen W :=
    d.openV.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous))
  rw [isOpen_iff_forall_mem_open]
  intro x ⟨hxW, hx_not⟩
  let e := chartAt ℂ x
  have hx_src : x ∈ e.source := mem_chart_source ℂ x
  have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW_open
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hx_src, by simpa only [mem_preimage, e.left_inv hx_src] using hxW⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_tgt (e x) hex_mem
  let U : Set M := e.symm '' ball (e x) δ
  have hU_eq : U = e.source ∩ e ⁻¹' ball (e x) δ := by
    ext q; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt := (hδ_sub hz).1
      exact ⟨e.map_target hzt, by simpa only [mem_preimage, e.right_inv hzt] using hz⟩
    · rintro ⟨hq_src, hq_ball⟩
      exact ⟨e q, hq_ball, e.left_inv hq_src⟩
  have hU_open : IsOpen U := by
    rw [hU_eq]; exact e.isOpen_inter_preimage isOpen_ball
  have hx_U : x ∈ U := ⟨e x, mem_ball_self hδ_pos, e.left_inv hx_src⟩
  have hU_subW : U ⊆ W := by
    rintro q ⟨z, hz, rfl⟩; exact (hδ_sub hz).2
  have hU_conn : IsPreconnected U :=
    (convex_ball (e x) δ).isPreconnected.image e.symm
      (e.continuousOn_symm.mono (fun z hz => (hδ_sub hz).1))
  refine ⟨U, ?_, hU_open, hx_U⟩
  intro q hqU
  refine ⟨hU_subW hqU, ?_⟩
  intro hq_comp
  apply hx_not
  have hcomp_eq : thinSlabExtrinsicBallComponent Y V y R = connectedComponentIn W q :=
    connectedComponentIn_eq hq_comp
  rw [hcomp_eq]
  exact hU_conn.subset_connectedComponentIn hqU hU_subW hx_U

/-! ## Wide-band annular propagation of strict sheet ordering -/

/-- Wide-band version of `thin_slab_propagate_sheet_lt`, accepting ANY target angles
`θ₁ ∈ [hg₁.α_h + 3π/2, hg₁.α_h + 2π(part3N - 2) - 3π/2]` and
`θ₂ ∈ [hg₂.α_h + 3π/2, hg₂.α_h + 2π(part3N - 2) - 3π/2]`. -/
theorem thin_slab_propagate_sheet_lt_wide {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y₀ y₁ y₂ : M} {s₁ s₂ R_loc₁ R_loc₂ R_min : ℝ}
    {g₁ : ThinSlabPairGraph d y₁ s₁ R_loc₁ part3N c.ε c.C₂ c.C₃}
    {g₂ : ThinSlabPairGraph d y₂ s₂ R_loc₂ part3N c.ε c.C₂ c.C₃}
    (hg₁ : ThinSlabHorizontalPairGraph c d g₁) (hg₂ : ThinSlabHorizontalPairGraph c d g₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hRmin : 0 < R_min)
    (hy₁ : ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hy₂ : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hs₁_R : s₁ < R_min / 32) (hs₂_R : s₂ < R_min / 32)
    (hRout₁ : 2 * R_min < R_loc₁ / (4 * c.C₂))
    (hRout₂ : 2 * R_min < R_loc₂ / (4 * c.C₂))
    {e_out e_p w_out p : ℂ} (he_out : ‖e_out‖ = 1) (he_p : ‖e_p‖ = 1)
    (hw_out1 : 2 * s₁ < ((w_out - spatialGraphProjection 0 1 (Y y₁)) * e_out⁻¹).re)
    (hw_out2 : 2 * s₂ < ((w_out - spatialGraphProjection 0 1 (Y y₂)) * e_out⁻¹).re)
    (hw_out_R : ‖w_out - spatialGraphProjection 0 1 (Y y₀)‖ < (7 / 4) * R_min)
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : p - spatialGraphProjection 0 1 (Y y₀) = (‖p - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    {θ₁ θ₂ : ℝ}
    (hθ₁_lo : hg₁.α_h + 3 * Real.pi / 2 ≤ θ₁)
    (hθ₁_hi : θ₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2)
    (hθ₂_lo : hg₂.α_h + 3 * Real.pi / 2 ≤ θ₂)
    (hθ₂_hi : θ₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2)
    (hθ₁_exp : exp ((θ₁ : ℂ) * I) = e_p) (hθ₂_exp : exp ((θ₂ : ℂ) * I) = e_p)
    (hstart : ∀ (α₁ α₂ : ℝ),
      hg₁.α_h + Real.pi / 2 ≤ α₁ → α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      hg₂.α_h + Real.pi / 2 ≤ α₂ → α₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      exp ((α₁ : ℂ) * I) = e_out → exp ((α₂ : ℂ) * I) = e_out →
      Y y₂ 2 + hg₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) α₂ w_out) <
      Y y₁ 2 + hg₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ w_out)) :
    Y y₂ 2 + hg₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ₂ p) <
    Y y₁ 2 + hg₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ₁ p) := by
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  have hpi := Real.pi_pos
  set Δθ : ℝ := Complex.arg (e_p * e_out⁻¹)
  have hΔ_lo : -Real.pi < Δθ := Complex.neg_pi_lt_arg _
  have hΔ_hi : Δθ ≤ Real.pi := Complex.arg_le_pi _
  have hexp_Δ : exp ((Δθ : ℂ) * I) = e_p * e_out⁻¹ := by
    have hnorm : ‖e_p * e_out⁻¹‖ = 1 := by rw [norm_mul, norm_inv, he_p, he_out, inv_one, mul_one]
    have h := Complex.norm_mul_exp_arg_mul_I (e_p * e_out⁻¹)
    rwa [hnorm, ofReal_one, one_mul] at h
  have hstep_ang : ∀ k : ℕ, k ≤ 3 →
      let t : ℝ := (3 - (k : ℝ)) * (Δθ / 3)
      hg₁.α_h + Real.pi / 2 ≤ θ₁ - t ∧
      θ₁ - t ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 ∧
      hg₂.α_h + Real.pi / 2 ≤ θ₂ - t ∧
      θ₂ - t ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    intro k hk t
    have hk_le : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_lo : -Real.pi ≤ t := by dsimp [t]; nlinarith only [hk_le, hk_nn, hΔ_lo, hΔ_hi]
    have ht_hi : t ≤ Real.pi := by dsimp [t]; nlinarith only [hk_le, hk_nn, hΔ_lo, hΔ_hi]
    exact ⟨by linarith only [hθ₁_lo, ht_hi], by linarith only [hθ₁_hi, ht_lo],
      by linarith only [hθ₂_lo, ht_hi], by linarith only [hθ₂_hi, ht_lo]⟩
  have hstep_lt : ∀ (α₁ α₂ : ℝ) (u_dir : ℂ),
      hg₁.α_h + Real.pi / 2 ≤ α₁ → α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      hg₂.α_h + Real.pi / 2 ≤ α₂ → α₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      ‖u_dir‖ = 1 → exp ((α₁ : ℂ) * I) = u_dir → exp ((α₂ : ℂ) * I) = u_dir →
      ∀ (w_a w_b : ℂ),
        2 * s₁ < ((w_a - y₁') * u_dir⁻¹).re → 2 * s₂ < ((w_a - y₂') * u_dir⁻¹).re →
        ‖w_a - y₀'‖ < (7 / 4) * R_min →
        2 * s₁ < ((w_b - y₁') * u_dir⁻¹).re → 2 * s₂ < ((w_b - y₂') * u_dir⁻¹).re →
        ‖w_b - y₀'‖ < (7 / 4) * R_min →
        Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_a) < Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_a) →
        Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_b) < Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_b) := by
    intro α₁ α₂ u_dir hα11 hα12 hα21 hα22 hu_norm hα1e hα2e w_a w_b hwa1 hwa2 hwaR hwb1 hwb2 hwbR hlt_a
    let U : Set ℂ :=
      {w : ℂ | 2 * s₁ < ((w - y₁') * u_dir⁻¹).re ∧ 2 * s₂ < ((w - y₂') * u_dir⁻¹).re ∧
        ‖w - y₀'‖ < (7 / 4) * R_min}
    have hU_open : IsOpen U := by
      have hc1 : Continuous (fun w : ℂ => ((w - y₁') * u_dir⁻¹).re) :=
        Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
      have hc2 : Continuous (fun w : ℂ => ((w - y₂') * u_dir⁻¹).re) :=
        Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
      have hc3 : Continuous (fun w : ℂ => ‖w - y₀'‖) := (continuous_id.sub continuous_const).norm
      exact (isOpen_lt continuous_const hc1).inter
        ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc3 continuous_const))
    have hU_conv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      have hmix_lt : ∀ {c₀ u v : ℝ}, c₀ < u → c₀ < v → c₀ < a * u + b * v := fun {c₀ u v} hu hv => by
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * c₀ < a * u := mul_lt_mul_of_pos_left hu ha_pos
          have h2 : b * c₀ ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
          have hsum : a * c₀ + b * c₀ = c₀ := by linear_combination c₀ * hab
          linarith only [h1, h2, hsum]
      have hlin : ∀ z' : ℂ, ((a • x + b • y - z') * u_dir⁻¹).re =
          a * ((x - z') * u_dir⁻¹).re + b * ((y - z') * u_dir⁻¹).re := fun z' => by
        have hcomb : a • x + b • y - z' = (a : ℂ) * (x - z') + (b : ℂ) * (y - z') := by
          simp only [Complex.real_smul]
          have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination z' * h1
        rw [hcomb, add_mul, mul_assoc, mul_assoc, add_re, mul_re, mul_re]; simp
      refine ⟨by rw [hlin]; exact hmix_lt hx.1 hy.1, by rw [hlin]; exact hmix_lt hx.2.1 hy.2.1, ?_⟩
      have hball := convex_ball y₀' ((7 / 4) * R_min)
        (mem_ball.mpr (by simpa [dist_eq_norm] using hx.2.2))
        (mem_ball.mpr (by simpa [dist_eq_norm] using hy.2.2)) ha hb hab
      simpa [mem_ball, dist_eq_norm] using hball
    have hU_sub1 : U ⊆ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
      intro w hw
      have hinv : exp (-((α₁ : ℂ) * I)) = u_dir⁻¹ := by rw [Complex.exp_neg, hα1e]
      have hre : 2 * s₁ < ((w - y₁') * exp (-((α₁ : ℂ) * I))).re := by rw [hinv]; exact hw.1
      have hnorm : ‖w - y₁'‖ = ‖(w - y₁') * u_dir⁻¹‖ := by rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
      have htri := norm_add_le (w - y₀') (y₀' - y₁')
      rw [sub_add_sub_cancel] at htri
      have hy1_sym : ‖y₀' - y₁'‖ = ‖y₁' - y₀'‖ := norm_sub_rev _ _
      exact ⟨by linarith only [hre, hs₁], by rw [hnorm]; exact lt_of_lt_of_le hw.1 (Complex.re_le_norm _),
        by linarith only [htri, hy1_sym, hw.2.2, hy₁, hRout₁, hRmin]⟩
    have hU_sub2 : U ⊆ thinSlabHalfAnnulus y₂' (2 * s₂) (R_loc₂ / (4 * c.C₂)) α₂ := by
      intro w hw
      have hinv : exp (-((α₂ : ℂ) * I)) = u_dir⁻¹ := by rw [Complex.exp_neg, hα2e]
      have hre : 2 * s₂ < ((w - y₂') * exp (-((α₂ : ℂ) * I))).re := by rw [hinv]; exact hw.2.1
      have hnorm : ‖w - y₂'‖ = ‖(w - y₂') * u_dir⁻¹‖ := by rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
      have htri := norm_add_le (w - y₀') (y₀' - y₂')
      rw [sub_add_sub_cancel] at htri
      have hy2_sym : ‖y₀' - y₂'‖ = ‖y₂' - y₀'‖ := norm_sub_rev _ _
      exact ⟨by linarith only [hre, hs₂], by rw [hnorm]; exact lt_of_lt_of_le hw.2.1 (Complex.re_le_norm _),
        by linarith only [htri, hy2_sym, hw.2.2, hy₂, hRout₂, hRmin]⟩
    have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα11 hα12
    have hsh2 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₂.mg_h (by positivity) hα21 hα22
    exact thin_slab_clopen_graph_lt d hU_open hU_conv.isPreconnected
      (hsh2.2.2.1.mono hU_sub2) (fun w hw => hsh2.2.2.2.1 w (hU_sub2 hw))
      (fun w hw => hsh2.2.2.2.2 w (hU_sub2 hw))
      (hsh1.2.2.1.mono hU_sub1) (fun w hw => hsh1.2.2.2.1 w (hU_sub1 hw))
      (fun w hw => hsh1.2.2.2.2 w (hU_sub1 hw))
      ⟨hwa1, hwa2, hwaR⟩ hlt_a w_b ⟨hwb1, hwb2, hwbR⟩
  let u_dir : ℕ → ℂ := fun k => e_out * exp (((k : ℝ) * (Δθ / 3) : ℂ) * I)
  let β₁ : ℕ → ℝ := fun k => θ₁ - (3 - (k : ℝ)) * (Δθ / 3)
  let β₂ : ℕ → ℝ := fun k => θ₂ - (3 - (k : ℝ)) * (Δθ / 3)
  let q_pt : ℕ → ℂ := fun k => y₀' + (R_min : ℂ) * u_dir k
  have hu_norm : ∀ k, ‖u_dir k‖ = 1 := fun k => by
    dsimp [u_dir]; rw [norm_mul, he_out, one_mul, Complex.norm_exp]; simp
  have hβ_exp : ∀ k, exp ((β₁ k : ℂ) * I) = u_dir k ∧ exp ((β₂ k : ℂ) * I) = u_dir k := fun k => by
    have hce : exp (-((Δθ : ℂ) * I)) = e_out * e_p⁻¹ := by
      rw [Complex.exp_neg, hexp_Δ, mul_inv, inv_inv]; ring
    have h1 : ∀ θ : ℝ, exp ((θ : ℂ) * I) = e_p →
        exp (((θ - (3 - (k : ℝ)) * (Δθ / 3) : ℝ) : ℂ) * I) = u_dir k := fun θ hθ => by
      have hrew : ((θ - (3 - (k : ℝ)) * (Δθ / 3) : ℝ) : ℂ) * I =
          (θ : ℂ) * I + (-((Δθ : ℂ) * I)) + (((k : ℝ) * (Δθ / 3) : ℂ) * I) := by push_cast; ring
      rw [hrew, exp_add, exp_add, hθ, hce]
      have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
      dsimp [u_dir]; field_simp [hep_ne]
    exact ⟨h1 θ₁ hθ₁_exp, h1 θ₂ hθ₂_exp⟩
  have hq_self : ∀ k, 2 * s₁ < ((q_pt k - y₁') * (u_dir k)⁻¹).re ∧
      2 * s₂ < ((q_pt k - y₂') * (u_dir k)⁻¹).re ∧ ‖q_pt k - y₀'‖ < (7 / 4) * R_min := by
    intro k
    have hu_ne : u_dir k ≠ 0 := by intro h0; have := hu_norm k; rw [h0, norm_zero] at this; norm_num at this
    have h1 : (q_pt k - y₁') * (u_dir k)⁻¹ = (R_min : ℂ) + (y₀' - y₁') * (u_dir k)⁻¹ := by
      dsimp [q_pt]; rw [show y₀' + (R_min : ℂ) * u_dir k - y₁' = (R_min : ℂ) * u_dir k + (y₀' - y₁') by ring,
        add_mul, mul_assoc, mul_inv_cancel₀ hu_ne, mul_one]
    have h2 : (q_pt k - y₂') * (u_dir k)⁻¹ = (R_min : ℂ) + (y₀' - y₂') * (u_dir k)⁻¹ := by
      dsimp [q_pt]; rw [show y₀' + (R_min : ℂ) * u_dir k - y₂' = (R_min : ℂ) * u_dir k + (y₀' - y₂') by ring,
        add_mul, mul_assoc, mul_inv_cancel₀ hu_ne, mul_one]
    have hb1 : |((y₀' - y₁') * (u_dir k)⁻¹).re| < R_min / 16 := by
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hy₁
    have hb2 : |((y₀' - y₂') * (u_dir k)⁻¹).re| < R_min / 16 := by
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hy₂
    have hqR : ‖q_pt k - y₀'‖ = R_min := by
      dsimp [q_pt]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hRmin.le, hu_norm k, mul_one]
    exact ⟨by rw [h1, add_re, ofReal_re]; linarith only [(abs_lt.mp hb1).1, hs₁_R, hRmin],
      by rw [h2, add_re, ofReal_re]; linarith only [(abs_lt.mp hb2).1, hs₂_R, hRmin],
      by linarith only [hqR, hRmin]⟩
  have hq_next : ∀ k, 2 * s₁ < ((q_pt (k + 1) - y₁') * (u_dir k)⁻¹).re ∧
      2 * s₂ < ((q_pt (k + 1) - y₂') * (u_dir k)⁻¹).re := by
    intro k
    have hratio : u_dir (k + 1) * (u_dir k)⁻¹ = exp (((Δθ / 3 : ℝ) : ℂ) * I) := by
      dsimp [u_dir]
      have h1 : (((k + 1 : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) =
          (((k : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) + (((Δθ / 3 : ℝ) : ℂ) * I) := by push_cast; ring
      rw [h1, exp_add]
      have he0 : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
      have hexp0 : exp (((k : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) ≠ 0 := exp_ne_zero _
      field_simp [he0, hexp0]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (Δθ / 3) := by
      have habs : |Δθ / 3| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (Δθ / 3)) (by linarith only [hpi]) habs
      rw [Real.cos_abs, Real.cos_pi_div_three] at h; exact h
    have hre_exp : (exp (((Δθ / 3 : ℝ) : ℂ) * I)).re = Real.cos (Δθ / 3) := by
      rw [exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    have hcalc : ∀ z' : ℂ, ‖z' - y₀'‖ < R_min / 16 → ∀ s_ : ℝ, s_ < R_min / 32 →
        2 * s_ < ((q_pt (k + 1) - z') * (u_dir k)⁻¹).re := fun z' hz' s_ hs_ => by
      have h1 : (q_pt (k + 1) - z') * (u_dir k)⁻¹ =
          (R_min : ℂ) * exp (((Δθ / 3 : ℝ) : ℂ) * I) + (y₀' - z') * (u_dir k)⁻¹ := by
        dsimp [q_pt]
        rw [show y₀' + (R_min : ℂ) * u_dir (k + 1) - z' = (R_min : ℂ) * u_dir (k + 1) + (y₀' - z') by ring,
          add_mul, mul_assoc, hratio]
      have hb : |((y₀' - z') * (u_dir k)⁻¹).re| < R_min / 16 := by
        refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
        rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hz'
      rw [h1, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_exp]
      nlinarith only [hcos, (abs_lt.mp hb).1, hs_, hRmin]
    exact ⟨hcalc y₁' hy₁ s₁ hs₁_R, hcalc y₂' hy₂ s₂ hs₂_R⟩
  have hu0 : u_dir 0 = e_out := by simp [u_dir]
  have h0_lt : Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ 0) (q_pt 0)) <
      Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ 0) (q_pt 0)) := by
    have hba := hstep_ang 0 (by omega)
    have h0_w := hstart (β₁ 0) (β₂ 0) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2
      (by rw [(hβ_exp 0).1, hu0]) (by rw [(hβ_exp 0).2, hu0])
    exact hstep_lt (β₁ 0) (β₂ 0) (u_dir 0) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2 (hu_norm 0)
      (hβ_exp 0).1 (hβ_exp 0).2 w_out (q_pt 0) (by rwa [hu0]) (by rwa [hu0]) hw_out_R
      (hq_self 0).1 (hq_self 0).2.1 (hq_self 0).2.2 h0_w
  have hcircle_step : ∀ k < 3,
      (Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ k) (q_pt k)) <
       Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ k) (q_pt k))) →
      (Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ (k + 1)) (q_pt (k + 1))) <
       Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ (k + 1)) (q_pt (k + 1)))) := by
    intro k hk hlt_k
    have hba := hstep_ang k (by omega)
    have hlt_mid := hstep_lt (β₁ k) (β₂ k) (u_dir k) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2 (hu_norm k)
      (hβ_exp k).1 (hβ_exp k).2 (q_pt k) (q_pt (k + 1))
      (hq_self k).1 (hq_self k).2.1 (hq_self k).2.2
      (hq_next k).1 (hq_next k).2 (hq_self (k + 1)).2.2 hlt_k
    have hclose1 : |β₁ k - β₁ (k + 1)| ≤ Real.pi / 3 := by
      have hdiff : β₁ k - β₁ (k + 1) = -(Δθ / 3) := by dsimp [β₁]; push_cast; ring
      rw [hdiff, abs_neg, abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
    have hclose2 : |β₂ k - β₂ (k + 1)| ≤ Real.pi / 3 := by
      have hdiff : β₂ k - β₂ (k + 1) = -(Δθ / 3) := by dsimp [β₂]; push_cast; ring
      rw [hdiff, abs_neg, abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
    have hL1 := thin_slab_halfLog_eq_of_angle_close (y' := y₁') (w := q_pt (k + 1))
      (by rw [Complex.exp_neg, (hβ_exp k).1]; linarith only [(hq_next k).1, hs₁])
      (by rw [Complex.exp_neg, (hβ_exp (k + 1)).1]; linarith only [(hq_self (k + 1)).1, hs₁]) hclose1
    have hL2 := thin_slab_halfLog_eq_of_angle_close (y' := y₂') (w := q_pt (k + 1))
      (by rw [Complex.exp_neg, (hβ_exp k).2]; linarith only [(hq_next k).2, hs₂])
      (by rw [Complex.exp_neg, (hβ_exp (k + 1)).2]; linarith only [(hq_self (k + 1)).2, hs₂]) hclose2
    rwa [hL1, hL2] at hlt_mid
  have h3_lt := hcircle_step 2 (by omega) (hcircle_step 1 (by omega) (hcircle_step 0 (by omega) h0_lt))
  have hβ1_3 : β₁ 3 = θ₁ := by dsimp [β₁]; norm_num
  have hβ2_3 : β₂ 3 = θ₂ := by dsimp [β₂]; norm_num
  have hu3 : u_dir 3 = e_p := by
    dsimp [u_dir]
    have h1 : (3 : ℂ) * ((Δθ : ℂ) / 3) * I = (Δθ : ℂ) * I := by ring
    rw [h1, hexp_Δ]
    have he0 : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
    field_simp [he0]
  have hp_in : 2 * s₁ < ((p - y₁') * e_p⁻¹).re ∧ 2 * s₂ < ((p - y₂') * e_p⁻¹).re ∧
      ‖p - y₀'‖ < (7 / 4) * R_min := by
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hcalc : ∀ z' : ℂ, ‖z' - y₀'‖ < R_min / 16 → ∀ s_ : ℝ, s_ < R_min / 32 →
        2 * s_ < ((p - z') * e_p⁻¹).re := fun z' hz' s_ hs_ => by
      have h1 : (p - z') * e_p⁻¹ = (‖p - y₀'‖ : ℂ) + (y₀' - z') * e_p⁻¹ := by
        calc (p - z') * e_p⁻¹ = ((p - y₀') + (y₀' - z')) * e_p⁻¹ := by ring
          _ = ((‖p - y₀'‖ : ℂ) * e_p + (y₀' - z')) * e_p⁻¹ :=
              congrArg (fun x : ℂ => (x + (y₀' - z')) * e_p⁻¹) hp_dir
          _ = (‖p - y₀'‖ : ℂ) + (y₀' - z') * e_p⁻¹ := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hb : |((y₀' - z') * e_p⁻¹).re| < R_min / 16 := by
        refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
        rw [norm_mul, norm_inv, he_p, inv_one, mul_one, norm_sub_rev]; exact hz'
      rw [h1, add_re, ofReal_re]; linarith only [hp_low, (abs_lt.mp hb).1, hs_, hRmin]
    exact ⟨hcalc y₁' hy₁ s₁ hs₁_R, hcalc y₂' hy₂ s₂ hs₂_R, by linarith only [hp_high, hRmin]⟩
  have hba3 := hstep_ang 3 le_rfl
  rw [hβ1_3, hβ2_3] at h3_lt
  have hba3' : hg₁.α_h + Real.pi / 2 ≤ θ₁ ∧
      θ₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 ∧
      hg₂.α_h + Real.pi / 2 ≤ θ₂ ∧
      θ₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    simpa [hβ1_3, hβ2_3] using hba3
  exact hstep_lt θ₁ θ₂ e_p hba3'.1 hba3'.2.1 hba3'.2.2.1 hba3'.2.2.2 he_p hθ₁_exp hθ₂_exp
    (q_pt 3) p (by rw [← hu3]; exact (hq_self 3).1) (by rw [← hu3]; exact (hq_self 3).2.1)
    (hq_self 3).2.2 hp_in.1 hp_in.2.1 hp_in.2.2 h3_lt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ThinSlabPairGraph.vertical_coord_dev_le
#print axioms TwoAxisHelicoid.thin_slab_horizontal_re_bound
#print axioms TwoAxisHelicoid.ThinSlabOtherHalfData.second_graph_vertical_dev_le
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.contMDiffAt_Ψ
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.intrinsicEDist_angular_le
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.intrinsicEDist_radial_le
#print axioms TwoAxisHelicoid.thin_slab_extrinsicBallComponent_compl_isOpen
#print axioms TwoAxisHelicoid.thin_slab_propagate_sheet_lt_wide
