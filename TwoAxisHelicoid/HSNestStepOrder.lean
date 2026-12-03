import TwoAxisHelicoid.HSNestStepOrderNear
import TwoAxisHelicoid.HSNestStepOrderFar

/-!
# Thin-slab CM IV Prop II.1.3 nesting sheet ordering everywhere (`StepOrder`)

Combines `thinSlab_nested_ray_order_near` (Near Big-Overlap) and `thinSlab_nested_ray_order_far`
(Far Big-Overlap) with `thinSlab_tight_sheet_lt_from_ray_to_point` to prove
`thinSlab_nested_sheet_lt_everywhere`: in BOTH Big-Overlap regimes, every inner sheet
`φ₂_p ∈ Icc (th₂.α_lo + 6π) (th₂.α_hi - 6π)` of `g'` lies strictly below every sheet
`φ₁_p ∈ Ioo (th₁.α_lo + π) (th₁.α_hi - π)` of `g` at EVERY point `p` in the overlapping annulus
(covering the entirety of `closure B'.base.D` away from the two axes)!
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSNest
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem thinSlab_nested_sheet_lt_everywhere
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
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (hβ : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hβ' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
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
    {p : ℂ} {φ₁_p φ₂_p : ℝ}
    (hp1_lo : (25 / 24 : ℝ) * (s / 4) < ‖p - spatialGraphProjection 0 1 (Y y)‖)
    (hp2_lo : (25 / 24 : ℝ) * (s' / 4) < ‖p - spatialGraphProjection 0 1 (Y y')‖)
    (hp2_hi : ‖p - spatialGraphProjection 0 1 (Y y')‖ < (24 / 25 : ℝ) * (R_loc' / (2 * C₂)))
    (hp1_sum_hi : ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ +
      ‖p - spatialGraphProjection 0 1 (Y y')‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)))
    (hp1_pol : p - spatialGraphProjection 0 1 (Y y) =
      (‖p - spatialGraphProjection 0 1 (Y y)‖ : ℂ) * exp ((φ₁_p : ℂ) * I))
    (hp2_pol : p - spatialGraphProjection 0 1 (Y y') =
      (‖p - spatialGraphProjection 0 1 (Y y')‖ : ℂ) * exp ((φ₂_p : ℂ) * I))
    (hφ₁_p : φ₁_p ∈ Ioo (th₁.α_lo + Real.pi) (th₁.α_hi - Real.pi))
    (hφ₂_p : φ₂_p ∈ Icc (th₂.α_lo + 6 * Real.pi) (th₂.α_hi - 6 * Real.pi)) :
    Y y' 2 + th₂.u_h ((Real.log ‖p - spatialGraphProjection 0 1 (Y y')‖ : ℂ) + (φ₂_p : ℂ) * I) <
    Y y 2 + th₁.u_h ((Real.log ‖p - spatialGraphProjection 0 1 (Y y)‖ : ℂ) + (φ₁_p : ℂ) * I) := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  set d₀ : ℝ := ‖y₂' - y₁'‖
  set e_out : ℂ := if h0 : y₂' - y₁' = 0 then 1 else (y₂' - y₁') / (d₀ : ℂ)
  have he_norm : ‖e_out‖ = 1 := by
    dsimp only [e_out]
    split_ifs with h0
    · exact norm_one
    · have hd0_pos : 0 < d₀ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd0_pos.le, div_self hd0_pos.ne']
  have hy_e : y₂' - y₁' = (d₀ : ℂ) * e_out := by
    dsimp only [e_out]
    split_ifs with h0
    · simp [d₀, h0]
    · have hd0_pos : 0 < d₀ := norm_pos_iff.mpr h0
      have hd0_ne : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0_pos.ne'
      field_simp [hd0_ne]
  have hβ₂_lo : th₂.α_lo < th₂.α_lo + 5 * Real.pi := by linarith only [Real.pi_pos]
  have hβ₂_hi : th₂.α_hi - 5 * Real.pi < th₂.α_hi := by linarith only [Real.pi_pos]
  have hφ₂_p' : φ₂_p ∈ Icc ((th₂.α_lo + 5 * Real.pi) + Real.pi) ((th₂.α_hi - 5 * Real.pi) - Real.pi) :=
    ⟨by linarith only [hφ₂_p.1], by linarith only [hφ₂_p.2]⟩
  rcases hregime with ⟨hnear, hnot8, h32, hbig⟩ | ⟨hfar, h32, hbig⟩
  · obtain ⟨hr2_lo, hr2_hi, hr1_lo, hr1_hi, hw_out⟩ :=
      thinSlab_nested_ray_order_near hp hp' hN hε_pos hε_le hC₂ hscale hscale' hβ hβ' B B' th₁ th₂
        hy'_sm hnear hnot8 h32 hbig he_norm hy_e
    exact thinSlab_tight_sheet_lt_from_ray_to_point d th₁ th₂ (by positivity) (by positivity)
      he_norm hy_e hr2_lo hr2_hi hr1_lo hr1_hi hβ₂_lo hβ₂_hi hw_out
      hp1_lo hp2_lo hp2_hi hp1_sum_hi hp1_pol hp2_pol hφ₁_p hφ₂_p'
  · obtain ⟨hr2_lo, hr2_hi, hr1_lo, hr1_hi, hw_out⟩ :=
      thinSlab_nested_ray_order_far hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ' B B' th₁ th₂
        hR_nest hy'_sm hfar h32 hbig he_norm hy_e
    exact thinSlab_tight_sheet_lt_from_ray_to_point d th₁ th₂ (by positivity) (by positivity)
      he_norm hy_e hr2_lo hr2_hi hr1_lo hr1_hi hβ₂_lo hβ₂_hi hw_out
      hp1_lo hp2_lo hp2_hi hp1_sum_hi hp1_pol hp2_pol hφ₁_p hφ₂_p'

end TwoAxisHelicoid.HSNest
