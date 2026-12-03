import TwoAxisHelicoid.HSStackStepOrder

/-!
# Stacked ordered multivalued graphs and total vertical drop (Nodes C5 & C3)

Combines `thin_slab_lemma_III12_refined` (Node C6) and `thin_slab_step_sheet_lt` (unconditional
single-step ordering for both Alt (1) and Alt (2)) into the unified CM IV Corollary III.1.3 +
Corollary III.1.8 theorem `thin_slab_cor_III13_and_III18`:

Given a base pair `(y₀, s₀)` with curvature control `κ ≤ 4 C₁ / s₀` inside `oh₀.SigmaMinus ∩ B_{R_min}(y₀)`
(`c.C * s₀ < R_min ≤ c.C_b * s₀ / 2`) and any target `p` in the annulus
`(7 / 16) * R_min ≤ ‖p - y₀'‖ ≤ (3 / 2) * R_min`, builds the finite ordered stack stopping at
`(z, s_z)` (`z ∈ Σ_{y₀, R_min / 16}`, `s_z < R_min / 32`) with a top height `h_top` sitting
strictly below EVERY wide-band horizontal sheet of `g₀` at `p` and satisfying the total vertical
separation lower bound:

`c.C₆ * (s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖ ≤ h_top - g_{z, low}(p)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Auxiliary bound `(1 / 2 : ℝ) ≤ (1 / 8 : ℝ) ^ part3SepExp`. -/
private theorem half_le_one_eighth_rpow_part3SepExp : (1 / 2 : ℝ) ≤ (1 / 8 : ℝ) ^ part3SepExp := by
  have h1 : ((1 / 2 : ℝ) ^ (16 : ℕ)) ≤ 1 / 8 := by norm_num
  have h2 : (((1 / 2 : ℝ) ^ (16 : ℕ)) : ℝ) ^ part3SepExp ≤ (1 / 8 : ℝ) ^ part3SepExp :=
    Real.rpow_le_rpow (by positivity) h1 part3SepExp_pos.le
  have h3 : ((1 / 2 : ℝ) ^ (16 : ℕ)) ^ part3SepExp = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [part3SepExp]
  linarith only [h2, h3]

/-- Internal bundled state for a single level `i` of the CM IV Corollary III.1.3 stack. -/
private structure ThinSlabStackNode {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (y₀ : M) (R_loc₀ R_min : ℝ) (oh₀_sm : Set M) (e_p : ℂ) where
  y : M
  s : ℝ
  R_loc : ℝ
  hR_pos : 0 < R_loc
  hR_lo : R_loc₀ / 2 ≤ R_loc
  hR_hi : R_loc ≤ R_loc₀
  hβ_R : Y y 2 ≤ c.β_II13 * R_loc
  pair : ThinSlabPairIII11 d c.C₁ c.R₁ y s
  hy_in : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r
  hscale : 4 * c.C₂ * s < R_loc
  g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃
  hg : ThinSlabHorizontalPairGraph c d g
  hscale_C₀ : 8 * c.C₂ * c.C₀ * s < R_loc
  hscale_C₄ : 4 * c.C₄ * c.C₂ * s < R_loc
  hy_comp : y ∈ thinSlabExtrinsicBallComponent Y V y₀ (R_min / 16)
  hy_dist : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) < R_min / 16
  hs_R : s < R_min / 32
  hsm_sub : (oh_of (pair.mono c.hR₁) hR_pos hy_in hscale_C₀ hβ_R g).SigmaMinus ⊆ oh₀_sm
  h4s_sub : thinSlabExtrinsicBallComponent Y V y (4 * s) ⊆ oh₀_sm
  θ_low : ℝ
  θ_hi : ℝ
  hθ_low_lo : hg.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_low
  hθ_low_hi : θ_low < hg.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2
  hθ_hi_lo : hg.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_hi
  hθ_hi_hi : θ_hi < hg.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2
  hθ_low_exp : exp ((θ_low : ℂ) * I) = e_p
  hθ_hi_exp : exp ((θ_hi : ℂ) * I) = e_p
  hsep_p : ∀ w ∈ thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y)) (2 * s) (R_loc / (4 * c.C₂)) θ_low,
    4 * s ≤ ‖w - spatialGraphProjection 0 1 (Y y)‖ →
    Real.exp (part3SepSheets + 1) * ‖w - spatialGraphProjection 0 1 (Y y)‖ < R_loc / (4 * c.C₂) →
    (c.C₃ / (2 * part3HarnackFactor)) * (s / ‖w - spatialGraphProjection 0 1 (Y y)‖) ^ part3SepExp * s ≤
      (Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_hi w)) -
      (Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_low w))

/-- **Nodes C5 + C3 (CM IV Corollaries III.1.3 & III.1.8)**:
builds the finite ordered stack below `(y₀, s₀)` up to scale/distance `R_min / 32`, returning the
bottom pair `(z, s_z, R_loc_z, g_z, hg_z, θ_z)` and the top stack height `h_top` strictly below every
wide-band horizontal sheet of `g₀` at `p`, with total vertical drop at least
`c.C₆ * (s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖`. -/
theorem thin_slab_cor_III13_and_III18 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (hnest : ∀ {y : M} {s R_loc : ℝ}
      (hp : ThinSlabPairIII11 d c.C₁ 8 y s)
      (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
      (hscale : 8 * c.C₂ * c.C₀ * s < R_loc) (hy_h : Y y 2 ≤ c.β_II13 * R_loc)
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
      {y' : M} {s' R_loc' : ℝ}
      (hp' : ThinSlabPairIII11 d c.C₁ 8 y' s')
      (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
      (hscale' : 8 * c.C₂ * c.C₀ * s' < R_loc') (hy'_h : Y y' 2 ≤ c.β_II13 * R_loc')
      (hy_h' : Y y 2 ≤ c.β_II13 * R_loc')
      (g' : ThinSlabPairGraph d y' s' R_loc' part3N c.ε c.C₂ c.C₃),
      R_loc' + 4 * c.C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc →
      y' ∈ (oh_of hp hR hB hscale hy_h g).SigmaMinus →
      thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
        (oh_of hp hR hB hscale hy_h g).SigmaMinus \
          ((oh_of hp hR hB hscale hy_h g).E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) →
      ((4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
        32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
       (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) →
      (oh_of hp' hR' hB' hscale' hy'_h g').SigmaMinus ⊆
        (oh_of hp hR hB hscale hy_h g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))
    (htilt_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000)
    {y₀ : M} {s₀ R_loc₀ R_min : ℝ}
    (pair₀ : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀)
    (hR₀_lo : r / 8 ≤ R_loc₀) (hR₀_hi : R_loc₀ ≤ r / 4)
    (hy₀_in : dist (coordinateToEuclidean (Y y₀)) 0 ≤ 13 * r / 8)
    (hscale₀ : 4 * c.C₂ * s₀ < R_loc₀)
    (g₀ : ThinSlabPairGraph d y₀ s₀ R_loc₀ part3N c.ε c.C₂ c.C₃)
    (hg₀ : ThinSlabHorizontalPairGraph c d g₀)
    (hscale₀_C₀ : 8 * c.C₂ * c.C₀ * s₀ < R_loc₀)
    (hβ₀_R : Y y₀ 2 ≤ c.β_II13 * R_loc₀)
    (hy₀_h : Y y₀ 2 + c.C_b * s₀ ≤ c.β₀ * r)
    (hs₀_Cbar_Cb : c.C_b * s₀ ≤ (R_loc₀ / 4) / c.Cbar)
    (hRmin_lo : c.C * s₀ < R_min) (hRmin_hi : R_min ≤ c.C_b * s₀ / 2)
    (hκ_min : ∀ q ∈ (oh_of (pair₀.mono c.hR₁) (by linarith only [hR₀_lo, d.r_pos])
        (by linarith only [hy₀_in, hR₀_hi, d.r_pos]) hscale₀_C₀ hβ₀_R g₀).SigmaMinus,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < R_min →
      surfaceCurvatureScale Y q ≤ 4 * c.C₁ / s₀)
    {e_p p : ℂ} (he_p : ‖e_p‖ = 1)
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : p - spatialGraphProjection 0 1 (Y y₀) = (‖p - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p) :
    ∃ (z : M) (s_z R_loc_z : ℝ)
      (pair_z : ThinSlabPairIII11 d c.C₁ c.R₁ z s_z)
      (g_z : ThinSlabPairGraph d z s_z R_loc_z part3N c.ε c.C₂ c.C₃)
      (hg_z : ThinSlabHorizontalPairGraph c d g_z)
      (θ_z h_top : ℝ),
      R_loc₀ / 2 ≤ R_loc_z ∧
      R_loc_z ≤ R_loc₀ ∧
      z ∈ (oh_of (pair₀.mono c.hR₁) (by linarith only [hR₀_lo, d.r_pos])
        (by linarith only [hy₀_in, hR₀_hi, d.r_pos]) hscale₀_C₀ hβ₀_R g₀).SigmaMinus ∪
        thinSlabExtrinsicBallComponent Y V y₀ (4 * s₀) ∧
      z ∈ thinSlabExtrinsicBallComponent Y V y₀ (R_min / 16) ∧
      dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) < R_min / 16 ∧
      dist (coordinateToEuclidean (Y z)) 0 + R_loc_z < 2 * r ∧
      s_z < R_min / 32 ∧
      4 * c.C₂ * s_z < R_loc_z ∧
      hg_z.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_z ∧
      θ_z < hg_z.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2 ∧
      exp ((θ_z : ℂ) * I) = e_p ∧
      (∀ θ₀ : ℝ,
        hg₀.α_h + 3 * Real.pi / 2 ≤ θ₀ →
        θ₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 →
        exp ((θ₀ : ℂ) * I) = e_p →
        h_top < Y y₀ 2 + hg₀.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₀)) θ₀ p)) ∧
      c.C₆ * (s₀ / ‖p - spatialGraphProjection 0 1 (Y y₀)‖) ^ part3SepExp *
          ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤
        h_top - (Y z 2 + hg_z.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y z)) θ_z p)) := by
  have hr : 0 < r := d.r_pos
  have hR₀_pos : 0 < R_loc₀ := by linarith only [hR₀_lo, hr]
  have hs₀ : 0 < s₀ := pair₀.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₃ : 0 < c.C₃ := c.hC₃
  have hC₀ : 1 ≤ c.C₀ := c.hC₀
  have hR₁ : 8 ≤ c.R₁ := c.hR₁
  have hC₄ : 32 ≤ c.C₄ := c.hC₄
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hNS : 10 < part3SepSheets := part3SepSheets_gt_ten
  have hNsep : 2 * part3SepSheets + 24 ≤ (part3N : ℝ) := part3N_ge_sep
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRmin : 0 < R_min := lt_trans (by nlinarith only [hC64, hs₀]) hRmin_lo
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hs₀_Cbar : s₀ * c.Cbar ≤ R_loc₀ / 2 := (le_div_iff₀ hCbar_pos).mp hg₀.hs_Cbar
  -- Master scale comparisons valid for EVERY `R_loc ≥ R_loc₀ / 2`.
  have hExp_2Rmin_lt : Real.exp (part3SepSheets + 1) * (2 * R_min) < (R_loc₀ / 2) / (4 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]
    have h1 : Real.exp (part3SepSheets + 1) * (2 * R_min) ≤
        Real.exp (part3SepSheets + 2) * (c.C_b * s₀) := by
      have hexp : Real.exp (part3SepSheets + 1) ≤ Real.exp (part3SepSheets + 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2R : 2 * R_min ≤ c.C_b * s₀ := by linarith only [hRmin_hi]
      exact mul_le_mul hexp h2R (by positivity) (Real.exp_pos _).le
    have h2 : Real.exp (part3SepSheets + 2) * (c.C_b * s₀) * (4 * c.C₂) <
        s₀ * (256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b) := by
      have hpos : 0 < s₀ * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by positivity
      linarith only [hpos, show Real.exp (part3SepSheets + 2) * (c.C_b * s₀) * (4 * c.C₂) =
        4 * (s₀ * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b) by ring,
        show s₀ * (256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b) =
        256 * (s₀ * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b) by ring]
    have h3 : s₀ * (256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b) ≤ s₀ * c.Cbar :=
      mul_le_mul_of_nonneg_left c.hCbar_ge_sepDom hs₀.le
    have hmul : Real.exp (part3SepSheets + 1) * (2 * R_min) * (4 * c.C₂) ≤
        Real.exp (part3SepSheets + 2) * (c.C_b * s₀) * (4 * c.C₂) :=
      mul_le_mul_of_nonneg_right h1 (by linarith only [hC₂])
    linarith only [hmul, h2, h3, hs₀_Cbar]
  have h2Rmin_lt : 2 * R_min < (R_loc₀ / 2) / (4 * c.C₂) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (part3SepSheets + 1) := Real.one_le_exp (by linarith only [hNS])
    have h1 : 2 * R_min ≤ Real.exp (part3SepSheets + 1) * (2 * R_min) := by nlinarith only [hexp1, hRmin]
    linarith only [h1, hExp_2Rmin_lt]
  have hRmin_lt_r8 : R_min < r / 8 := by
    have h1 : (R_loc₀ / 2) / (4 * c.C₂) ≤ r / 256 := by
      rw [div_le_div_iff₀ (by linarith only [hC₂]) (by norm_num)]; nlinarith only [hC₂, hR₀_hi, hr]
    linarith only [h2Rmin_lt, h1, hRmin, hr]
  have hC₄s₀_lt : c.C₄ * s₀ < R_min / 64 := by
    have h1 : 64 * (c.C₄ * s₀) ≤ c.C * s₀ := by
      have hm := mul_le_mul_of_nonneg_right c.hC_ge_64C₄ hs₀.le; linarith only [hm]
    linarith only [h1, hRmin_lo]
  have hy₀_in_strict : dist (coordinateToEuclidean (Y y₀)) 0 + R_loc₀ < 2 * r := by linarith only [hy₀_in, hR₀_hi, hr]
  set oh₀ := oh_of (pair₀.mono c.hR₁) hR₀_pos hy₀_in_strict hscale₀_C₀ hβ₀_R g₀
  set oh₀_ext : Set M := oh₀.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y₀ (4 * s₀)
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  have hp_pos : 0 < ‖p - y₀'‖ := lt_of_lt_of_le (by positivity) hp_low
  have hβ_of_near : ∀ {q : M} {R_loc : ℝ},
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ c.C_b * s₀ →
      R_loc₀ / 2 ≤ R_loc → Y q 2 ≤ c.β_II13 * R_loc := fun {q R_loc} hqd hR => by
    have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q) (Q := Y y₀)
    have hv_le : Y q 2 - Y y₀ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) := by
      nlinarith only [hsq, sq_nonneg ‖spatialGraphProjection 0 1 (Y q) - y₀'‖,
        dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y₀))]
    have hq_le : Y q 2 ≤ c.β₀ * r := by linarith only [hv_le, hqd, hy₀_h]
    have hR16 : r / 16 ≤ R_loc := by linarith only [hR, hR₀_lo]
    have h1 : c.β₀ * r ≤ (c.β_II13 / 16) * r := mul_le_mul_of_nonneg_right (by linarith only [c.hβ₀_II13]) hr.le
    have h2 : (c.β_II13 / 16) * r ≤ c.β_II13 * R_loc := by nlinarith only [hR16, c.hβ_II13]
    exact hq_le.trans (h1.trans h2)
  -- Helper: any `s` with `s ≤ (R_loc / 2) / c.Cbar` satisfies `8 * C₂ * C₀ * s < R_loc` and `4 * C₄ * C₂ * s < R_loc`.
  have hscales_of_Cbar : ∀ {s R_loc : ℝ}, 0 < s → 0 < R_loc → s ≤ (R_loc / 2) / c.Cbar →
      8 * c.C₂ * c.C₀ * s < R_loc ∧ 4 * c.C₄ * c.C₂ * s < R_loc := by
    intro s R_loc hs hR hsC
    have hmul : s * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hsC
    have h1 : 8 * c.C₂ * c.C₀ < c.Cbar := by
      have ha : 0 < c.C₂ * c.C₀ := by nlinarith only [hC₂, hC₀]
      linarith only [ha, c.hCbar_ge_C₀]
    have h2 : 4 * c.C₄ * c.C₂ < c.Cbar := by
      have ha : 0 < c.C₂ * c.C₄ := by nlinarith only [hC₂, hC₄]
      linarith only [ha, c.hCbar_ge_C₄]
    exact ⟨by nlinarith only [h1, hmul, hs, hR], by nlinarith only [h2, hmul, hs, hR]⟩
  -- Helper: wide-band angle check for any canonical sheet angle.
  have hwide_of_canon : ∀ {α_h θ : ℝ},
      α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ →
      θ < α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2 →
      α_h + 3 * Real.pi / 2 ≤ θ ∧ θ ≤ α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 := by
    intro α_h θ hlo hhi
    have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
      simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
    rw [hN3]
    exact ⟨by nlinarith only [hlo, hNS, hpi3], by nlinarith only [hhi, hNsep, hNS, hpi3]⟩
  -- Helper: `p` lies in `thinSlabHalfAnnulus` of any stack node and satisfies `sep_lower` at `p`.
  have hsep_at_node : ∀ (nd : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p),
      s₀ / 4 ≤ nd.s →
      (c.C₃ / (2 * part3HarnackFactor)) * (s₀ / (8 * ‖p - y₀'‖)) ^ part3SepExp * nd.s ≤
        (Y nd.y 2 + nd.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd.y)) nd.θ_hi p)) -
        (Y nd.y 2 + nd.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd.y)) nd.θ_low p)) := by
    intro nd hs_ge
    set y' := spatialGraphProjection 0 1 (Y nd.y)
    have hy'_dist : ‖y' - y₀'‖ < R_min / 16 :=
      lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y nd.y) (Y y₀)) nd.hy_dist
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hp_re : (3 / 8) * R_min < ((p - y') * e_p⁻¹).re := by
      have h1 : (p - y') * e_p⁻¹ = (‖p - y₀'‖ : ℂ) + (y₀' - y') * e_p⁻¹ := by
        calc (p - y') * e_p⁻¹ = ((p - y₀') + (y₀' - y')) * e_p⁻¹ := by ring
          _ = ((‖p - y₀'‖ : ℂ) * e_p + (y₀' - y')) * e_p⁻¹ :=
              congrArg (fun x : ℂ => (x + (y₀' - y')) * e_p⁻¹) hp_dir
          _ = (‖p - y₀'‖ : ℂ) + (y₀' - y') * e_p⁻¹ := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hb : |((y₀' - y') * e_p⁻¹).re| < R_min / 16 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one, norm_sub_rev]; exact hy'_dist)
      rw [h1, add_re, ofReal_re]; linarith only [hp_low, (abs_lt.mp hb).1]
    have hp_norm_lo : (3 / 8) * R_min < ‖p - y'‖ := by
      have h1 : ‖p - y'‖ = ‖(p - y') * e_p⁻¹‖ := by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]
      rw [h1]; exact lt_of_lt_of_le hp_re (Complex.re_le_norm _)
    have hp_norm_hi : ‖p - y'‖ < 2 * ‖p - y₀'‖ := by
      have htri := norm_add_le (p - y₀') (y₀' - y')
      rw [sub_add_sub_cancel, norm_sub_rev y₀' y'] at htri
      linarith only [htri, hy'_dist, hp_low, hRmin]
    have hp_norm_lt_2R : ‖p - y'‖ < 2 * R_min := by
      have htri := norm_add_le (p - y₀') (y₀' - y')
      rw [sub_add_sub_cancel, norm_sub_rev y₀' y'] at htri
      linarith only [htri, hy'_dist, hp_high, hRmin]
    have hnd_R4 : (R_loc₀ / 2) / (4 * c.C₂) ≤ nd.R_loc / (4 * c.C₂) :=
      div_le_div_of_nonneg_right nd.hR_lo (by linarith only [hC₂])
    have hp_ann : p ∈ thinSlabHalfAnnulus y' (2 * nd.s) (nd.R_loc / (4 * c.C₂)) nd.θ_low := by
      have hinv : exp (-((nd.θ_low : ℂ) * I)) = e_p⁻¹ := by rw [Complex.exp_neg, nd.hθ_low_exp]
      exact ⟨by rw [hinv]; linarith only [hp_re, hRmin], by linarith only [hp_norm_lo, nd.hs_R, hRmin],
        lt_of_lt_of_le (lt_trans hp_norm_lt_2R h2Rmin_lt) hnd_R4⟩
    have hsep := nd.hsep_p p hp_ann (by linarith only [hp_norm_lo, nd.hs_R, hRmin])
      (lt_of_lt_of_le (lt_trans (mul_lt_mul_of_pos_left hp_norm_lt_2R (Real.exp_pos _)) hExp_2Rmin_lt) hnd_R4)
    have hratio : s₀ / (8 * ‖p - y₀'‖) ≤ nd.s / ‖p - y'‖ := by
      rw [div_le_div_iff₀ (by positivity) (lt_trans (by positivity) hp_norm_lo)]
      have h1 : s₀ * ‖p - y'‖ ≤ s₀ * (2 * ‖p - y₀'‖) := mul_le_mul_of_nonneg_left hp_norm_hi.le hs₀.le
      have h2 : s₀ * (2 * ‖p - y₀'‖) ≤ nd.s * (8 * ‖p - y₀'‖) := by nlinarith only [hs_ge, hp_pos]
      exact h1.trans h2
    have hrpow : (s₀ / (8 * ‖p - y₀'‖)) ^ part3SepExp ≤ (nd.s / ‖p - y'‖) ^ part3SepExp :=
      Real.rpow_le_rpow (by positivity) hratio part3SepExp_pos.le
    have hpref_pos : 0 < c.C₃ / (2 * part3HarnackFactor) := div_pos hC₃ (by linarith only [part3HarnackFactor_pos])
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hpref_pos.le) nd.pair.s_pos.le
    exact hmul.trans hsep
  -- Helper: single stack step from any non-stopping node `cur` to `next` at radius `R_loc1`.
  have hstep_node : ∀ (cur : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p)
      (R_loc1 : ℝ),
      R_loc₀ / 2 ≤ R_loc1 →
      R_loc1 + 8 * c.C₂ * c.C₄ * cur.s ≤ cur.R_loc →
      dist (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y y₀)) < R_min / 32 →
      c.C₄ * cur.s < R_min / 32 →
      ∃ next : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p,
        next.R_loc = R_loc1 ∧
        next.y ∈ oh₀_ext ∧
        s₀ / 4 ≤ next.s ∧
        dist (coordinateToEuclidean (Y next.y)) (coordinateToEuclidean (Y cur.y)) < c.C₄ * cur.s ∧
        (∀ θ₁ θ₂ : ℝ,
          cur.hg.α_h + 3 * Real.pi / 2 ≤ θ₁ →
          θ₁ ≤ cur.hg.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 →
          next.hg.α_h + 3 * Real.pi / 2 ≤ θ₂ →
          θ₂ ≤ next.hg.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 →
          exp ((θ₁ : ℂ) * I) = e_p → exp ((θ₂ : ℂ) * I) = e_p →
          Y next.y 2 + next.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y next.y)) θ₂ p) <
          Y cur.y 2 + cur.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y cur.y)) θ₁ p)) := by
    intro cur R_loc1 hR1_lo hR1_shrink hcur_dist hcur_scale
    have hR1_pos : 0 < R_loc1 := by linarith only [hR1_lo, hR₀_pos]
    have hR1_hi : R_loc1 ≤ R_loc₀ := by
      have hpos : 0 < 8 * c.C₂ * c.C₄ * cur.s := by
        have := cur.pair.s_pos; positivity
      linarith only [hR1_shrink, cur.hR_hi, hpos]
    have hcur_β1 : Y cur.y 2 ≤ c.β_II13 * R_loc1 :=
      hβ_of_near (by linarith only [cur.hy_dist, hRmin_hi, hRmin]) hR1_lo
    set oh_cur := oh_of (cur.pair.mono c.hR₁) cur.hR_pos cur.hy_in cur.hscale_C₀ cur.hβ_R cur.g
    obtain ⟨y1, s1, pair1, hy1_sm_cur, hy1_comp_cur, hball1, hy1_dist_cur, hs1_lt_cur, hdich1⟩ :=
      thin_slab_lemma_III12_refined c d cur.pair cur.hR_pos cur.hy_in cur.hscale_C₄ cur.g oh_cur
    have hy1_dist0 : dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y₀)) < R_min / 16 := by
      have htri := dist_triangle (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y cur.y))
        (coordinateToEuclidean (Y y₀))
      linarith only [htri, hy1_dist_cur, hcur_scale, hcur_dist]
    have hy1_sm0 : y1 ∈ oh₀_ext := cur.hsm_sub hy1_sm_cur
    have hs1_ge : s₀ / 4 ≤ s1 := by
      have hκ : surfaceCurvatureScale Y y1 ≤ 4 * c.C₁ / s₀ := by
        rcases hy1_sm0 with hsm | h4₀
        · exact hκ_min y1 hsm (by linarith only [hy1_dist0, hRmin])
        · have hcore_in0 : dist (coordinateToEuclidean (Y y₀)) 0 +
              (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * s₀ < 2 * r := by
            have h1 : s₀ * (16 * (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1)) ≤ s₀ * c.Cbar :=
              mul_le_mul_of_nonneg_left c.hCbar_ge_core hs₀.le
            have hcore_pos : 0 < pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1 := by
              have := pstarSurfaceCoreRadius_pos c.C₁; have := cm4HalfStableFactor_gt_288048; positivity
            have h2 : (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * s₀ < R_loc₀ := by
              nlinarith only [h1, hs₀_Cbar, hcore_pos, hs₀, hR₀_pos]
            linarith only [hy₀_in_strict, h2]
          have hca0 := (pstar_surface_chord_arc_core d (by linarith only [hC₁]) (pair₀.mono c.hR₁_core) hcore_in0).1
          have hy1_8 : y1 ∈ thinSlabExtrinsicBallComponent Y V y₀ (8 * s₀) := by
            refine connectedComponentIn_mono y₀ ?_ h4₀
            intro z ⟨hzV, hzb⟩; exact ⟨hzV, ball_subset_ball (by linarith only [hs₀]) hzb⟩
          have hy1_ed : thinSlabIntrinsicEDist d y₀ y1 ≤ ENNReal.ofReal (c.R₁ * s₀) :=
            (hca0 y1 hy1_8).le.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [c.hR₁_core, hs₀]))
          have h2κ := pair₀.intrinsic_controlled y1 hy1_ed
          rw [pair₀.scale_eq] at h2κ
          have hpos : 0 < c.C₁ / s₀ := div_pos (by linarith only [hC₁]) hs₀
          linarith only [h2κ, hpos, show 2 * (c.C₁ / s₀) = (2 * c.C₁) / s₀ by ring,
            show 4 * c.C₁ / s₀ = 2 * ((2 * c.C₁) / s₀) by ring]
      rw [pair1.scale_eq] at hκ
      have hmul := (div_le_div_iff₀ pair1.s_pos hs₀).mp hκ
      have h1 : c.C₁ * s₀ ≤ c.C₁ * (4 * s1) := by linarith only [hmul]
      linarith only [le_of_mul_le_mul_left h1 (by linarith only [hC₁])]
    have hs1_R : s1 < R_min / 32 := lt_trans hs1_lt_cur hcur_scale
    have hy1_in : dist (coordinateToEuclidean (Y y1)) 0 + R_loc1 < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y₀)) 0
      linarith only [htri, hy1_dist0, hRmin_lt_r8, hy₀_in, hR1_hi, hR₀_hi, hr]
    have h2Rmin_lt1 : 2 * R_min < R_loc1 / (4 * c.C₂) :=
      lt_of_lt_of_le h2Rmin_lt (div_le_div_of_nonneg_right hR1_lo (by linarith only [hC₂]))
    have h2Rmin_lt_cur : 2 * R_min < cur.R_loc / (4 * c.C₂) :=
      lt_of_lt_of_le h2Rmin_lt (div_le_div_of_nonneg_right cur.hR_lo (by linarith only [hC₂]))
    have hscale1 : 4 * c.C₂ * s1 < R_loc1 := by
      have h1 : 2 * R_min * (4 * c.C₂) < R_loc1 := (lt_div_iff₀ (by linarith only [hC₂])).mp h2Rmin_lt1
      have h2 : s1 < 2 * R_min := by linarith only [hs1_R, hRmin]
      have h3 : 4 * c.C₂ * s1 < 4 * c.C₂ * (2 * R_min) := mul_lt_mul_of_pos_left h2 (by linarith only [hC₂])
      linarith only [h1, h3]
    have hβ1 : Y y1 2 ≤ c.β_II13 * R_loc1 :=
      hβ_of_near (by linarith only [hy1_dist0, hRmin_hi, hRmin]) hR1_lo
    have hs1_Cbar : s1 ≤ (R_loc1 / 2) / c.Cbar := by
      have h1 : s1 ≤ c.C_b * s₀ := by linarith only [hs1_R, hRmin_hi, hRmin]
      have h2 : (R_loc₀ / 4) / c.Cbar ≤ (R_loc1 / 2) / c.Cbar :=
        div_le_div_of_nonneg_right (by linarith only [hR1_lo]) hCbar_pos.le
      exact h1.trans (hs₀_Cbar_Cb.trans h2)
    obtain ⟨hscale1_C₀, hscale1_C₄⟩ := hscales_of_Cbar pair1.s_pos hR1_pos hs1_Cbar
    obtain ⟨g1⟩ := c.thmII22 M Y V r β d y1 s1 R_loc1 (pair1.mono c.hR₁) hR1_pos hy1_in hscale1
    have htilt1 := htilt_of (pair1.mono c.hR₁) hscale1_C₀ hβ1 g1
    obtain ⟨hg1⟩ := thin_slab_horizontal_regraph_with_sep c d pair1.memV pair1.s_pos
      (by linarith only [hR1_lo, hR₀_lo]) hscale1 g1 hs1_Cbar htilt1
    have hy1_comp0 : y1 ∈ thinSlabExtrinsicBallComponent Y V y₀ (R_min / 16) := by
      have hsub : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y cur.y)) (c.C₄ * cur.s) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₀)) (R_min / 16) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < R_min / 16
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y cur.y))
          (coordinateToEuclidean (Y y₀))
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y cur.y)) < c.C₄ * cur.s := mem_ball.mp hqb
        linarith only [htri, hqb', hcur_scale, hcur_dist]
      have hcur_self : cur.y ∈ thinSlabExtrinsicBallComponent Y V cur.y (c.C₄ * cur.s) :=
        mem_connectedComponentIn ⟨cur.pair.memV, mem_ball_self (by nlinarith only [hC₄, cur.pair.s_pos])⟩
      change y1 ∈ connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y₀)) (R_min / 16)) y₀
      rw [connectedComponentIn_eq cur.hy_comp]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hcur_self
        ((connectedComponentIn_subset _ _).trans hsub) hy1_comp_cur
    have h4s1_sub : thinSlabExtrinsicBallComponent Y V y1 (4 * s1) ⊆
        oh_cur.SigmaMinus \ (oh_cur.E ∪ thinSlabExtrinsicBallComponent Y V cur.y (4 * cur.s)) := by
      have hcore_in : dist (coordinateToEuclidean (Y y1)) 0 +
          (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * s1 < 2 * r := by
        have hmul : s1 * c.Cbar ≤ R_loc1 / 2 := (le_div_iff₀ hCbar_pos).mp hg1.hs_Cbar
        have h1 : s1 * (16 * (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1)) ≤ s1 * c.Cbar :=
          mul_le_mul_of_nonneg_left c.hCbar_ge_core pair1.s_pos.le
        have hcore_pos : 0 < pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1 := by
          have := pstarSurfaceCoreRadius_pos c.C₁; have := cm4HalfStableFactor_gt_288048; positivity
        have h2 : (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * s1 < R_loc1 := by
          nlinarith only [h1, hmul, hcore_pos, pair1.s_pos, hR1_pos]
        linarith only [hy1_in, h2]
      have hca := (pstar_surface_chord_arc_core d (by linarith only [hC₁]) (pair1.mono c.hR₁_core) hcore_in).1
      intro q hq4
      have hq8 : q ∈ thinSlabExtrinsicBallComponent Y V y1 (8 * s1) := by
        refine connectedComponentIn_mono y1 ?_ hq4
        intro z ⟨hzV, hzb⟩; exact ⟨hzV, ball_subset_ball (by linarith only [pair1.s_pos]) hzb⟩
      have hq_ed : thinSlabIntrinsicEDist d y1 q ≤ ENNReal.ofReal (c.R₁ * s1) :=
        (hca q hq8).le.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [c.hR₁_core, pair1.s_pos]))
      exact hball1 hq_ed
    have h4s1_sub_0 : thinSlabExtrinsicBallComponent Y V y1 (4 * s1) ⊆ oh₀_ext :=
      (h4s1_sub.trans sdiff_subset).trans cur.hsm_sub
    have hsm_sub1 : (oh_of (pair1.mono c.hR₁) hR1_pos hy1_in hscale1_C₀ hβ1 g1).SigmaMinus ⊆ oh₀_ext := by
      have hR_budget : R_loc1 + 4 * c.C₂ * (dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y cur.y)) + cur.s) ≤ cur.R_loc := by
        have hs_le : cur.s ≤ c.C₄ * cur.s := by nlinarith only [hC₄, cur.pair.s_pos]
        nlinarith only [hR1_shrink, hy1_dist_cur, hs_le, hC₂]
      have hdich_nest : (4 * cur.s < dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y cur.y)) ∧
            32 * s1 ≤ dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y cur.y))) ∨
          (y1 ∉ thinSlabExtrinsicBallComponent Y V cur.y (8 * cur.s) ∧ 32 * s1 ≤ cur.s) := by
        rcases hdich1 with ⟨hfar, h128⟩ | ⟨-, h32, hnot8⟩
        · exact Or.inl ⟨hfar, by linarith only [h128, pair1.s_pos]⟩
        · exact Or.inr ⟨hnot8, h32⟩
      exact (hnest (cur.pair.mono c.hR₁) cur.hR_pos cur.hy_in cur.hscale_C₀ cur.hβ_R cur.g
        (pair1.mono c.hR₁) hR1_pos hy1_in hscale1_C₀ hβ1 hcur_β1 g1 hR_budget hy1_sm_cur h4s1_sub hdich_nest).trans
        (union_subset cur.hsm_sub cur.h4s_sub)
    obtain ⟨θ_low, θ_hi, htl1, htl2, hth1, hth2, htle, hthe, -, hsep1⟩ := hg1.canonical_sheets pair1.s_pos he_p
    let next : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p :=
      { y := y1, s := s1, R_loc := R_loc1, hR_pos := hR1_pos, hR_lo := hR1_lo, hR_hi := hR1_hi, hβ_R := hβ1,
        pair := pair1, hy_in := hy1_in, hscale := hscale1, g := g1, hg := hg1,
        hscale_C₀ := hscale1_C₀, hscale_C₄ := hscale1_C₄, hy_comp := hy1_comp0, hy_dist := hy1_dist0,
        hs_R := hs1_R, hsm_sub := hsm_sub1, h4s_sub := h4s1_sub_0, θ_low := θ_low, θ_hi := θ_hi,
        hθ_low_lo := htl1, hθ_low_hi := htl2, hθ_hi_lo := hth1, hθ_hi_hi := hth2,
        hθ_low_exp := htle, hθ_hi_exp := hthe, hsep_p := hsep1 }
    refine ⟨next, rfl, hy1_sm0, hs1_ge, hy1_dist_cur, ?_⟩
    intro θ₁ θ₂ h11 h12 h21 h22 h1e h2e
    exact thin_slab_step_sheet_lt pair1 oh_cur cur.hg hg1 cur.pair.s_pos hRmin
      (lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y cur.y) (Y y₀)) cur.hy_dist)
      (lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y y1) (Y y₀)) hy1_dist0)
      cur.hs_R hs1_R h2Rmin_lt_cur h2Rmin_lt1 cur.hscale hscale1 hy1_in hy1_sm_cur hball1
      (by linarith only [hy1_dist_cur, hcur_scale, hRmin]) hdich1
      he_p hp_low hp_high hp_dir h11 h12 h21 h22 h1e h2e
  -- Construct node 0 and step once to node 1 at `R_loc₁ = R_loc₀ - 8 * c.C₂ * c.C₄ * s₀`.
  obtain ⟨-, hscale₀_C₄⟩ := hscales_of_Cbar hs₀ hR₀_pos hg₀.hs_Cbar
  obtain ⟨θ₀_low, θ₀_hi, h0l1, h0l2, h0h1, h0h2, h0le, h0he, -, hsep0⟩ := hg₀.canonical_sheets hs₀ he_p
  let nd₀ : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p :=
    { y := y₀, s := s₀, R_loc := R_loc₀, hR_pos := hR₀_pos, hR_lo := by linarith only [hR₀_pos],
      hR_hi := le_rfl, hβ_R := hβ₀_R,
      pair := pair₀, hy_in := hy₀_in_strict, hscale := hscale₀, g := g₀, hg := hg₀,
      hscale_C₀ := hscale₀_C₀, hscale_C₄ := hscale₀_C₄,
      hy_comp := mem_connectedComponentIn ⟨pair₀.memV, mem_ball_self (by positivity)⟩,
      hy_dist := by rw [dist_self]; positivity,
      hs_R := by nlinarith only [hC₄s₀_lt, hC₄, hs₀],
      hsm_sub := subset_union_left,
      h4s_sub := subset_union_right,
      θ_low := θ₀_low, θ_hi := θ₀_hi, hθ_low_lo := h0l1, hθ_low_hi := h0l2,
      hθ_hi_lo := h0h1, hθ_hi_hi := h0h2, hθ_low_exp := h0le, hθ_hi_exp := h0he, hsep_p := hsep0 }
  set R_loc₁ : ℝ := R_loc₀ - 8 * c.C₂ * c.C₄ * s₀
  have hR₁_1516 : (15 / 16) * R_loc₀ ≤ R_loc₁ := by
    have h1 : s₀ * (64 * c.C₂ * c.C₄) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_C₄ hs₀.le
    dsimp only [R_loc₁]
    linarith only [h1, hs₀_Cbar, show 8 * c.C₂ * c.C₄ * s₀ = (1 / 8) * (s₀ * (64 * c.C₂ * c.C₄)) by ring]
  obtain ⟨nd₁, hnd₁_R, hnd₁_sm, hnd₁_sge, hnd₁_dist0, hnd₁_lt0⟩ :=
    hstep_node nd₀ R_loc₁ (by linarith only [hR₁_1516, hR₀_pos]) (by dsimp [nd₀, R_loc₁]; linarith)
      (by show dist _ _ < _; rw [dist_self]; positivity) (by show c.C₄ * s₀ < _; linarith only [hC₄s₀_lt, hRmin])
  set h_top : ℝ := Y nd₁.y 2 + nd₁.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd₁.y)) nd₁.θ_hi p)
  have htop_lt_g0 : ∀ θ₀ : ℝ,
      hg₀.α_h + 3 * Real.pi / 2 ≤ θ₀ →
      θ₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 →
      exp ((θ₀ : ℂ) * I) = e_p →
      h_top < Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ p) := by
    intro θ₀ h1 h2 hexp
    have hw := hwide_of_canon nd₁.hθ_hi_lo nd₁.hθ_hi_hi
    exact hnd₁_lt0 θ₀ nd₁.θ_hi h1 h2 hw.1 hw.2 hexp nd₁.hθ_hi_exp
  -- Half-space lower bound `0 ≤ g_{nd, low}(p)` for any stack node and upper bound `h_top ≤ 2 * c.β₀ * r`.
  have hlow_nonneg : ∀ (nd : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p),
      0 ≤ Y nd.y 2 + nd.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd.y)) nd.θ_low p) := by
    intro nd
    have hw := hwide_of_canon nd.hθ_low_lo nd.hθ_low_hi
    have hsh := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := nd.θ_low) nd.hg.mg_h
      (by linarith only [nd.pair.s_pos])
      (by linarith only [hw.1, Real.pi_pos]) (by linarith only [hw.2, Real.pi_pos])
    set y' := spatialGraphProjection 0 1 (Y nd.y)
    have hy'_dist : ‖y' - y₀'‖ < R_min / 16 :=
      lt_of_le_of_lt (norm_spatialGraphProjection_sub_le_dist (Y nd.y) (Y y₀)) nd.hy_dist
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hp_re : (3 / 8) * R_min < ((p - y') * e_p⁻¹).re := by
      have h1 : (p - y') * e_p⁻¹ = (‖p - y₀'‖ : ℂ) + (y₀' - y') * e_p⁻¹ := by
        calc (p - y') * e_p⁻¹ = ((p - y₀') + (y₀' - y')) * e_p⁻¹ := by ring
          _ = ((‖p - y₀'‖ : ℂ) * e_p + (y₀' - y')) * e_p⁻¹ :=
              congrArg (fun x : ℂ => (x + (y₀' - y')) * e_p⁻¹) hp_dir
          _ = (‖p - y₀'‖ : ℂ) + (y₀' - y') * e_p⁻¹ := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hb : |((y₀' - y') * e_p⁻¹).re| < R_min / 16 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rw [norm_mul, norm_inv, he_p, inv_one, mul_one, norm_sub_rev]; exact hy'_dist)
      rw [h1, add_re, ofReal_re]; linarith only [hp_low, (abs_lt.mp hb).1]
    have hp_norm_lo : (3 / 8) * R_min < ‖p - y'‖ := by
      have h1 : ‖p - y'‖ = ‖(p - y') * e_p⁻¹‖ := by rw [norm_mul, norm_inv, he_p, inv_one, mul_one]
      rw [h1]; exact lt_of_lt_of_le hp_re (Complex.re_le_norm _)
    have hp_norm_hi : ‖p - y'‖ < 2 * R_min := by
      have htri := norm_add_le (p - y₀') (y₀' - y')
      rw [sub_add_sub_cancel, norm_sub_rev y₀' y'] at htri
      linarith only [htri, hy'_dist, hp_high, hRmin]
    have hnd_R4 : (R_loc₀ / 2) / (4 * c.C₂) ≤ nd.R_loc / (4 * c.C₂) :=
      div_le_div_of_nonneg_right nd.hR_lo (by linarith only [hC₂])
    have hp_ann : p ∈ thinSlabHalfAnnulus y' (2 * nd.s) (nd.R_loc / (4 * c.C₂)) nd.θ_low := by
      have hinv : exp (-((nd.θ_low : ℂ) * I)) = e_p⁻¹ := by rw [Complex.exp_neg, nd.hθ_low_exp]
      exact ⟨by rw [hinv]; linarith only [hp_re, hRmin], by linarith only [hp_norm_lo, nd.hs_R, hRmin],
        lt_of_lt_of_le (lt_trans hp_norm_hi h2Rmin_lt) hnd_R4⟩
    have hξ := hsh.1 p hp_ann
    have hgr := hsh.2.2.2.2 p hp_ann
    have hY2 : Y (nd.g.Ψ (nd.hg.w_map (thinSlabHalfLog y' nd.θ_low p))) 2 = Y nd.y 2 + nd.hg.u_h (thinSlabHalfLog y' nd.θ_low p) := by
      simpa [euclideanGraph] using congrFun hgr 2
    have hV : nd.g.Ψ (nd.hg.w_map (thinSlabHalfLog y' nd.θ_low p)) ∈ V :=
      (connectedComponentIn_subset _ _ (nd.g.mapsTo_comp _ (nd.hg.w_map_mem_full nd.pair.s_pos hξ))).1
    rw [← hY2]
    exact hHS _ (subset_closure hV)
  have htop_le : h_top ≤ 2 * c.β₀ * r := by
    have hN3 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
      simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
    have hN30' : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
    obtain ⟨θ₀, hθ0_lo, hθ0_lt, hθ0_exp⟩ := thin_slab_exists_angle_in_band (hg₀.α_h + 3 * Real.pi / 2) he_p
    have hθ0_hi : θ₀ ≤ hg₀.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - 3 * Real.pi / 2 := by
      rw [hN3]; nlinarith only [hθ0_lt, hN30', hpi3]
    have htop_lt := htop_lt_g0 θ₀ hθ0_lo hθ0_hi hθ0_exp
    have hsh0 := thin_slab_horizontal_multigraph_sheet_on_halfplane (θ_mid := θ₀) hg₀.mg_h
      (by linarith only [hs₀]) (by linarith only [hθ0_lo, Real.pi_pos]) (by linarith only [hθ0_hi, Real.pi_pos])
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hp_ann0 : p ∈ thinSlabHalfAnnulus y₀' (2 * s₀) (R_loc₀ / (4 * c.C₂)) θ₀ := by
      have hinv : exp (-((θ₀ : ℂ) * I)) = e_p⁻¹ := by rw [Complex.exp_neg, hθ0_exp]
      have hmul : (p - y₀') * e_p⁻¹ = (‖p - y₀'‖ : ℂ) := by
        conv_lhs => rw [hp_dir]
        rw [mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hR4_le : (R_loc₀ / 2) / (4 * c.C₂) ≤ R_loc₀ / (4 * c.C₂) :=
        div_le_div_of_nonneg_right (by linarith only [hR₀_pos]) (by linarith only [hC₂])
      exact ⟨by rw [hinv, hmul, ofReal_re]; exact hp_pos,
        by nlinarith only [hp_low, hRmin_lo, hC64, hs₀],
        lt_of_lt_of_le (lt_trans (by linarith only [hp_high, hRmin]) h2Rmin_lt) hR4_le⟩
    have hξ₀ := hsh0.1 p hp_ann0
    have hw₀ := hg₀.w_map_mem_full hs₀ hξ₀
    have hgr0 := hsh0.2.2.2.2 p hp_ann0
    have hY2_0 : Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ p))) 2 = Y y₀ 2 + hg₀.u_h (thinSlabHalfLog y₀' θ₀ p) := by
      simpa [euclideanGraph] using congrFun hgr0 2
    have hnorm_e : ‖exp (-((θ₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hξ₀_re : Real.exp (thinSlabHalfLog y₀' θ₀ p).re = ‖p - y₀'‖ := by
      simp only [thinSlabHalfLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, norm_mul, hnorm_e, mul_one]
      exact Real.exp_log hp_pos
    have hw₀_re : Real.exp (hg₀.w_map (thinSlabHalfLog y₀' θ₀ p)).re ≤ (11 / 10) * ‖p - y₀'‖ := by
      have h1 := thin_slab_horizontal_re_bound hg₀ hs₀ hξ₀
      rw [hξ₀_re] at h1; exact h1
    have hv0 := ThinSlabPairGraph.vertical_coord_dev_le g₀ hg₀.htilt_g hw₀
    have hu0 := ThinSlabPairGraph.height_near_center_bound g₀ hs₀ (by linarith only [hC₂]) hscale₀
      c.hε_pos c.hε_le_part3Eps hw₀ (by nlinarith only [hp_low, hRmin_lo, hC64, hs₀]) hw₀_re
    have hp_Cb : ‖p - y₀'‖ ≤ (3 / 4) * c.C_b * s₀ := hp_high.trans (by linarith only [hRmin_hi])
    have h32s : 32 * s₀ ≤ c.C_b * s₀ := by nlinarith only [hCb, hs₀]
    have hY2_le : Y (g₀.Ψ (hg₀.w_map (thinSlabHalfLog y₀' θ₀ p))) 2 ≤ c.β₀ * r := by
      linarith only [(abs_le.mp hv0).2, hu0, hw₀_re, hp_Cb, h32s, hy₀_h, hs₀]
    nlinarith only [htop_lt, hY2_0, hY2_le, c.hβ₀_pos, hr]
  -- Fuel-bounded recursion: each non-stopping step drops `g_{cur, low}(p)` by at least `Δ_min > 0`,
  -- and keeps `R_loc₁ - 8 * c.C₂ * sum_dist ≤ cur.R_loc` with `R_loc₀ / 2 ≤ R_loc_next`.
  set K_pref : ℝ := (c.C₃ / (2 * part3HarnackFactor)) * (s₀ / (8 * ‖p - y₀'‖)) ^ part3SepExp
  have hKpref_pos : 0 < K_pref := mul_pos (div_pos hC₃ (by linarith only [part3HarnackFactor_pos]))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hKpref_ge_512 : 512 * c.C₂ * c.C₄ * c.β₀ ≤ K_pref := by
    have hratio : 1 / (6 * c.C_b) ≤ s₀ / (8 * ‖p - y₀'‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ‖p - y₀'‖ ≤ (3 / 4) * c.C_b * s₀ := hp_high.trans (by linarith only [hRmin_hi])
      linarith only [h1]
    have hrpow : (1 / (6 * c.C_b)) ^ part3SepExp ≤ (s₀ / (8 * ‖p - y₀'‖)) ^ part3SepExp :=
      Real.rpow_le_rpow (by positivity) hratio part3SepExp_pos.le
    have hpref_pos : 0 < c.C₃ / (2 * part3HarnackFactor) := div_pos hC₃ (by linarith only [part3HarnackFactor_pos])
    exact c.hβ₀_c5_Rloc.trans (mul_le_mul_of_nonneg_left hrpow hpref_pos.le)
  set Δ_min : ℝ := K_pref * (s₀ / 4)
  have hΔ_pos : 0 < Δ_min := mul_pos hKpref_pos (by positivity)
  have hR_next_lo : ∀ (cur : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p) (sum_dist : ℝ),
      0 ≤ sum_dist →
      R_loc₁ - 8 * c.C₂ * sum_dist ≤ cur.R_loc →
      K_pref * (sum_dist / c.C₄ + cur.s) ≤
        h_top - (Y cur.y 2 + cur.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y cur.y)) cur.θ_low p)) →
      R_loc₀ / 2 ≤ cur.R_loc - 8 * c.C₂ * c.C₄ * cur.s := by
    intro cur sum_dist hsum0 hRinv hdrop
    have hlow_cur := hlow_nonneg cur
    have hdrop_le : h_top - (Y cur.y 2 + cur.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y cur.y)) cur.θ_low p)) ≤
        2 * c.β₀ * r := by
      linarith only [htop_le, hlow_cur]
    have htot_nn : 0 ≤ sum_dist / c.C₄ + cur.s := add_nonneg (div_nonneg hsum0 (by linarith only [hC₄])) cur.pair.s_pos.le
    have hmul1 : 512 * c.C₂ * c.C₄ * c.β₀ * (sum_dist / c.C₄ + cur.s) ≤ 2 * c.β₀ * r :=
      (mul_le_mul_of_nonneg_right hKpref_ge_512 htot_nn).trans (hdrop.trans hdrop_le)
    have hrew : 512 * c.C₂ * c.C₄ * c.β₀ * (sum_dist / c.C₄ + cur.s) =
        c.β₀ * (512 * c.C₂ * (sum_dist + c.C₄ * cur.s)) := by
      have hC4ne : c.C₄ ≠ 0 := by linarith only [hC₄]
      field_simp [hC4ne]
    rw [hrew] at hmul1
    have h512 : 512 * c.C₂ * (sum_dist + c.C₄ * cur.s) ≤ 2 * r :=
      le_of_mul_le_mul_left (by linarith only [hmul1]) c.hβ₀_pos
    have h8_le : 8 * c.C₂ * (sum_dist + c.C₄ * cur.s) ≤ R_loc₀ / 4 := by
      linarith only [h512, hR₀_lo]
    linarith only [hRinv, hR₁_1516, h8_le, hR₀_pos,
      show 8 * c.C₂ * (sum_dist + c.C₄ * cur.s) = 8 * c.C₂ * sum_dist + 8 * c.C₂ * c.C₄ * cur.s by ring]
  have hrec : ∀ (fuel : ℕ) (cur : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p) (sum_dist : ℝ),
      cur.y ∈ oh₀_ext →
      s₀ / 4 ≤ cur.s →
      0 ≤ sum_dist →
      R_loc₁ - 8 * c.C₂ * sum_dist ≤ cur.R_loc →
      dist (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y nd₁.y)) ≤ sum_dist →
      K_pref * (sum_dist / c.C₄ + cur.s) ≤
        h_top - (Y cur.y 2 + cur.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y cur.y)) cur.θ_low p)) →
      2 * c.β₀ * r - (h_top - (Y cur.y 2 + cur.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y cur.y)) cur.θ_low p))) <
        ((fuel : ℝ) + 1) * Δ_min →
      ∃ nd_f : ThinSlabStackNode c d oh_of y₀ R_loc₀ R_min oh₀_ext e_p,
        nd_f.y ∈ oh₀_ext ∧
        K_pref * (R_min / (64 * c.C₄)) ≤
          h_top - (Y nd_f.y 2 + nd_f.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd_f.y)) nd_f.θ_low p)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur sum_dist hsm hsge hsum0 hRinv hsum_d hdrop hfuel
      by_cases hstop : R_min / 32 ≤ dist (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y y₀)) ∨
          R_min / 32 ≤ c.C₄ * cur.s
      · refine ⟨cur, hsm, le_trans ?_ hdrop⟩
        apply mul_le_mul_of_nonneg_left _ hKpref_pos.le
        rcases hstop with hfar | hbig
        · have htri := dist_triangle (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y nd₁.y))
            (coordinateToEuclidean (Y y₀))
          have hsum_ge : R_min / 64 ≤ sum_dist := by linarith only [htri, hfar, hsum_d, hnd₁_dist0, hC₄s₀_lt]
          have hdiv : R_min / (64 * c.C₄) ≤ sum_dist / c.C₄ := by
            rw [div_le_div_iff₀ (by linarith only [hC₄]) (by linarith only [hC₄])]; nlinarith only [hsum_ge, hC₄]
          linarith only [hdiv, cur.pair.s_pos]
        · have hdiv : R_min / (64 * c.C₄) ≤ cur.s := by
            rw [div_le_iff₀ (by linarith only [hC₄])]; linarith only [hbig, hRmin]
          have h0 : 0 ≤ sum_dist / c.C₄ := div_nonneg hsum0 (by linarith only [hC₄])
          linarith only [hdiv, h0]
      · exfalso
        push Not at hstop
        obtain ⟨next, -, hnext_sm, hnext_sge, hnext_dist, hnext_lt⟩ :=
          hstep_node cur (cur.R_loc - 8 * c.C₂ * c.C₄ * cur.s)
            (hR_next_lo cur sum_dist hsum0 hRinv hdrop) (by linarith) hstop.1 hstop.2
        have hw1 := hwide_of_canon cur.hθ_low_lo cur.hθ_low_hi
        have hw2 := hwide_of_canon next.hθ_hi_lo next.hθ_hi_hi
        have hlt_step := hnext_lt cur.θ_low next.θ_hi hw1.1 hw1.2 hw2.1 hw2.2 cur.hθ_low_exp next.hθ_hi_exp
        have hsep_next := hsep_at_node next hnext_sge
        have hlow_next := hlow_nonneg next
        have hdrop_next : h_top - (Y next.y 2 + next.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y next.y)) next.θ_low p)) ≤
            2 * c.β₀ * r := by
          linarith only [htop_le, hlow_next]
        have hΔ_le : Δ_min ≤ K_pref * next.s := mul_le_mul_of_nonneg_left hnext_sge hKpref_pos.le
        simp only [Nat.cast_zero, zero_add, one_mul] at hfuel
        linarith only [hfuel, hlt_step, hsep_next, hdrop_next, hΔ_le]
    | succ k ih =>
      intro cur sum_dist hsm hsge hsum0 hRinv hsum_d hdrop hfuel
      by_cases hstop : R_min / 32 ≤ dist (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y y₀)) ∨
          R_min / 32 ≤ c.C₄ * cur.s
      · refine ⟨cur, hsm, le_trans ?_ hdrop⟩
        apply mul_le_mul_of_nonneg_left _ hKpref_pos.le
        rcases hstop with hfar | hbig
        · have htri := dist_triangle (coordinateToEuclidean (Y cur.y)) (coordinateToEuclidean (Y nd₁.y))
            (coordinateToEuclidean (Y y₀))
          have hsum_ge : R_min / 64 ≤ sum_dist := by linarith only [htri, hfar, hsum_d, hnd₁_dist0, hC₄s₀_lt]
          have hdiv : R_min / (64 * c.C₄) ≤ sum_dist / c.C₄ := by
            rw [div_le_div_iff₀ (by linarith only [hC₄]) (by linarith only [hC₄])]; nlinarith only [hsum_ge, hC₄]
          linarith only [hdiv, cur.pair.s_pos]
        · have hdiv : R_min / (64 * c.C₄) ≤ cur.s := by
            rw [div_le_iff₀ (by linarith only [hC₄])]; linarith only [hbig, hRmin]
          have h0 : 0 ≤ sum_dist / c.C₄ := div_nonneg hsum0 (by linarith only [hC₄])
          linarith only [hdiv, h0]
      · push Not at hstop
        obtain ⟨next, hnext_R, hnext_sm, hnext_sge, hnext_dist, hnext_lt⟩ :=
          hstep_node cur (cur.R_loc - 8 * c.C₂ * c.C₄ * cur.s)
            (hR_next_lo cur sum_dist hsum0 hRinv hdrop) (by linarith) hstop.1 hstop.2
        have hw1 := hwide_of_canon cur.hθ_low_lo cur.hθ_low_hi
        have hw2 := hwide_of_canon next.hθ_hi_lo next.hθ_hi_hi
        have hlt_step := hnext_lt cur.θ_low next.θ_hi hw1.1 hw1.2 hw2.1 hw2.2 cur.hθ_low_exp next.hθ_hi_exp
        have hsep_next := hsep_at_node next hnext_sge
        have hRinv_next : R_loc₁ - 8 * c.C₂ * (sum_dist + c.C₄ * cur.s) ≤ next.R_loc := by
          rw [hnext_R]; linarith only [hRinv,
            show 8 * c.C₂ * (sum_dist + c.C₄ * cur.s) = 8 * c.C₂ * sum_dist + 8 * c.C₂ * c.C₄ * cur.s by ring]
        have hsum_next_d : dist (coordinateToEuclidean (Y next.y)) (coordinateToEuclidean (Y nd₁.y)) ≤
            sum_dist + c.C₄ * cur.s := by
          have htri := dist_triangle (coordinateToEuclidean (Y next.y)) (coordinateToEuclidean (Y cur.y))
            (coordinateToEuclidean (Y nd₁.y))
          linarith only [htri, hnext_dist, hsum_d]
        have hdiv_eq : (sum_dist + c.C₄ * cur.s) / c.C₄ + next.s = (sum_dist / c.C₄ + cur.s) + next.s := by
          have hC4ne : c.C₄ ≠ 0 := by linarith only [hC₄]
          field_simp [hC4ne]
        have hdrop_next : K_pref * ((sum_dist + c.C₄ * cur.s) / c.C₄ + next.s) ≤
            h_top - (Y next.y 2 + next.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y next.y)) next.θ_low p)) := by
          rw [hdiv_eq, mul_add]
          linarith only [hdrop, hlt_step, hsep_next]
        have hΔ_le : Δ_min ≤ K_pref * next.s := mul_le_mul_of_nonneg_left hnext_sge hKpref_pos.le
        have hfuel_next : 2 * c.β₀ * r -
            (h_top - (Y next.y 2 + next.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y next.y)) next.θ_low p))) <
            ((k : ℝ) + 1) * Δ_min := by
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
          rw [hcast] at hfuel
          linarith only [hfuel, hlt_step, hsep_next, hΔ_le]
        exact ih next (sum_dist + c.C₄ * cur.s) hnext_sm hnext_sge (by nlinarith only [hsum0, hC₄, cur.pair.s_pos])
          hRinv_next hsum_next_d hdrop_next hfuel_next
  -- Launch recursion from `nd₁` with `fuel := Nat.ceil (2 * c.β₀ * r / Δ_min)`.
  set fuel₀ : ℕ := Nat.ceil (2 * c.β₀ * r / Δ_min)
  have hdrop1 : K_pref * (0 / c.C₄ + nd₁.s) ≤
      h_top - (Y nd₁.y 2 + nd₁.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd₁.y)) nd₁.θ_low p)) := by
    simpa only [zero_div, zero_add] using hsep_at_node nd₁ hnd₁_sge
  have hfuel1 : 2 * c.β₀ * r -
      (h_top - (Y nd₁.y 2 + nd₁.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd₁.y)) nd₁.θ_low p))) <
      ((fuel₀ : ℝ) + 1) * Δ_min := by
    have hceil : 2 * c.β₀ * r / Δ_min ≤ (fuel₀ : ℝ) := Nat.le_ceil _
    have hmul : 2 * c.β₀ * r ≤ (fuel₀ : ℝ) * Δ_min := (div_le_iff₀ hΔ_pos).mp hceil
    have hpos_drop : 0 < h_top - (Y nd₁.y 2 + nd₁.hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y nd₁.y)) nd₁.θ_low p)) :=
      lt_of_lt_of_le (by have h := mul_pos hKpref_pos nd₁.pair.s_pos; simpa only [zero_div, zero_add] using h) hdrop1
    linarith only [hmul, hpos_drop, hΔ_pos]
  obtain ⟨nd_f, hndf_sm, hndf_drop⟩ := hrec fuel₀ nd₁ 0 hnd₁_sm hnd₁_sge le_rfl
    (by rw [hnd₁_R]; linarith) (by rw [dist_self]) hdrop1 hfuel1
  -- Convert `K_pref * (R_min / (64 * c.C₄))` into `c.C₆ * (s₀ / ‖p - y₀'‖)^part3SepExp * ‖p - y₀'‖`.
  have hfinal_drop : c.C₆ * (s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖ ≤ K_pref * (R_min / (64 * c.C₄)) := by
    have hsplit : (s₀ / (8 * ‖p - y₀'‖)) ^ part3SepExp =
        (1 / 8 : ℝ) ^ part3SepExp * (s₀ / ‖p - y₀'‖) ^ part3SepExp := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    have hhalf := half_le_one_eighth_rpow_part3SepExp
    have hRmin_ge : (2 / 3) * ‖p - y₀'‖ ≤ R_min := by linarith only [hp_high]
    have hpref_pos : 0 < c.C₃ / (2 * part3HarnackFactor) := div_pos hC₃ (by linarith only [part3HarnackFactor_pos])
    have hrpow_pos : 0 < (s₀ / ‖p - y₀'‖) ^ part3SepExp := Real.rpow_pos_of_pos (by positivity) _
    have hstep1 : (c.C₃ / (2 * part3HarnackFactor)) * ((1 / 2) * (s₀ / ‖p - y₀'‖) ^ part3SepExp) *
        ((2 / 3) * ‖p - y₀'‖ / (64 * c.C₄)) ≤ K_pref * (R_min / (64 * c.C₄)) := by
      dsimp only [K_pref]
      rw [hsplit]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hrpow_pos.le) hpref_pos.le)
        (div_le_div_of_nonneg_right hRmin_ge (by linarith only [hC₄])) (by positivity) (by positivity)
    have hconst : c.C₆ ≤ (c.C₃ / (2 * part3HarnackFactor)) * (1 / 2) * ((2 / 3) / (64 * c.C₄)) := by
      rw [c.hC₆_def]
      have hH : 0 < part3HarnackFactor := part3HarnackFactor_pos
      have h1 : (c.C₃ / (2 * part3HarnackFactor)) * (1 / 2) * ((2 / 3) / (64 * c.C₄)) =
          c.C₃ / (384 * part3HarnackFactor * c.C₄) := by field_simp [hH.ne', (show c.C₄ ≠ 0 by linarith only [hC₄])]; ring
      rw [h1]
      exact div_le_div_of_nonneg_left hC₃.le (by positivity) (by nlinarith only [hH, hC₄])
    have hrew : (c.C₃ / (2 * part3HarnackFactor)) * ((1 / 2) * (s₀ / ‖p - y₀'‖) ^ part3SepExp) *
        ((2 / 3) * ‖p - y₀'‖ / (64 * c.C₄)) =
        ((c.C₃ / (2 * part3HarnackFactor)) * (1 / 2) * ((2 / 3) / (64 * c.C₄))) *
          ((s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖) := by ring
    have hstep2 : c.C₆ * (s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖ ≤
        ((c.C₃ / (2 * part3HarnackFactor)) * (1 / 2) * ((2 / 3) / (64 * c.C₄))) *
          ((s₀ / ‖p - y₀'‖) ^ part3SepExp * ‖p - y₀'‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hconst (by positivity)
    linarith only [hstep1, hstep2, hrew]
  exact ⟨nd_f.y, nd_f.s, nd_f.R_loc, nd_f.pair, nd_f.g, nd_f.hg, nd_f.θ_low, h_top,
    nd_f.hR_lo, nd_f.hR_hi, hndf_sm, nd_f.hy_comp, nd_f.hy_dist, nd_f.hy_in, nd_f.hs_R, nd_f.hscale,
    nd_f.hθ_low_lo, nd_f.hθ_low_hi, nd_f.hθ_low_exp, htop_lt_g0, hfinal_drop.trans hndf_drop⟩

end TwoAxisHelicoid.HSStack
