import TwoAxisHelicoid.ThinSlabUTSRegraph
import TwoAxisHelicoid.ThinSlabUTSWindow

/-!
# Thin-slab UTS adapter: Node B4 (`(III.2.8)-TS`, CM7 Lemma 1.8′)

Combines `thin_slab_multigraph_plane_tilt`, `thin_slab_multigraph_scale_bound`,
`thin_slab_sheet_outer_normal_bound` (Lemma 4.3 via local re-graphing), and
`almostFlatMultigraph_uts_window` to prove `s ≤ R / C̄` and `‖σ • n_V - e₃‖ ≤ δ / 8`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-! ## Node B4: Frame-free UTS outer tilt transfer (`(III.2.8)-TS`, CM7 Lemma 1.8′) -/

/-- **Node B4 (`(III.2.8)-TS`, CM7 Lemma 1.8′ in thin-slab frame-free form).**
For an `AlmostFlatMultigraph` lying in a thin two-sided horizontal slab `|X (Ψ w) 2 - c₃| ≤ h`
(with `|c₃| ≤ h`, so `|X (Ψ w) 2| ≤ 2 * h`), with consecutive sheet separation `≥ C₃ * s` on
`N_sep ≥ 3` sheets at radius `s`, outer radius `ρ_o ≥ R / C₂`, and anchor radius `ρ_* = K_δ * h`:
1. `s ≤ R / C̄` (scale smallness from `thin_slab_multigraph_scale_bound`);
2. `∃ V : ℂ, ‖V‖ ≤ ε ∧ ∃ σ ∈ {1, -1}, ‖σ • n_V - e₃‖ ≤ δ / 8` (tilt transfer from
   `thin_slab_sheet_outer_normal_bound` + `utsSlopeUnitNormal_lip` + `almostFlatMultigraph_uts_window`);
3. Full UTS slope & Hessian estimate on the window `e * R₀ ≤ exp z.re ≤ 2^{k+1} R₀ / e`. -/
theorem thin_slab_uts_outer_tilt_transfer {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N_tot : ℕ} {ε s R C₂ C₃ Cbar δ K_δ h c₃ M_uts : ℝ}
    {k : ℕ} {ℓ : ℤ} {R₀ : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N_tot ε)
    (hρ₁ : 0 < ρ₁) (_hs : 0 < s) (hR : 0 < R) (_hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hCbar : 0 < Cbar) (_hδ : 0 < δ) (hKδ : 5 ≤ K_δ) (hh : 0 < h) (hR₀ : 0 < R₀)
    (hMuts : 0 < M_uts)
    (hNtot : 3 ≤ N_tot)
    (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hR₀_le : R₀ ≤ M_uts * s)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : ρ₁ ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ ρ₂)
    (hα1 : α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1))
    (hα2 : 2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      α + 2 * Real.pi * (N_tot : ℝ))
    (hsign : (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        0 < sublinearSepSeparation u w) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot →
        sublinearSepSeparation u w < 0))
    -- Outer radius, slab, and plane-tilt hypotheses
    (hρ_mid_gt : ρ₁ < R / (2 * C₂)) (hρ_mid_lt : R / (2 * C₂) < ρ₂)
    (htilt_small : 4 * C₂ * h / R + Real.pi * ε / 2 ≤ 21 / 100)
    (hc₃ : |c₃| ≤ h)
    (hslab : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot, |X (Ψ w) 2 - c₃| ≤ h)
    -- Total vertical drop across `N_tot` sheets at radius `s`
    {θ_sep : ℝ}
    (hw_sep0 : (Real.log s : ℂ) + (θ_sep : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot)
    (hw_sepk : (Real.log s : ℂ) + ((θ_sep + ((N_tot - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈
      almostFlatLogRegion ρ₁ ρ₂ α N_tot)
    (hdrop : ((N_tot - 1 : ℕ) : ℝ) * C₃ * s ≤
      |u ((Real.log s : ℂ) + (θ_sep : ℂ) * I) -
       u ((Real.log s : ℂ) + ((θ_sep + ((N_tot - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)|)
    -- Scale and anchor inequalities (satisfied by Node B7's choice of `K_δ` and `β₀`)
    (hscale_Cbar : 6 * h * Cbar ≤ ((N_tot - 1 : ℕ) : ℝ) * C₃ * R)
    (hanchor_low : Real.log R₀ + 1 ≤ Real.log (K_δ * h))
    (hanchor_high : Real.log (K_δ * h) ≤ Real.log (2 ^ (k + 1) * R₀) - 1)
    (hKδ_outer : 1860 ≤ (δ / 16) * Real.sqrt K_δ)
    (hKδ_inner : utsPairFactor * ε * Real.sqrt (6 * M_uts / (((N_tot - 1 : ℕ) : ℝ) * C₃ * K_δ)) ≤ δ / 32)
    (hanchor_uts_outer : utsPairFactor * ε * Real.sqrt (K_δ * h / (2 ^ (k + 1) * R₀)) ≤ δ / 32) :
    s ≤ R / Cbar ∧
    Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 4 * C₂ * h / R + Real.pi * ε / 2 ∧
    ∃ V : ℂ, ‖V‖ ≤ ε ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖coordinateToEuclidean (σ • T.symm (utsSlopeUnitNormal V)) -
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ δ / 8 ∧
      (∀ z : ℂ, Real.log R₀ + 1 ≤ z.re → z.re ≤ Real.log (2 ^ (k + 1) * R₀) - 1 →
        |z.im - (2 * Real.pi * ℓ + 2 * Real.pi)| ≤ Real.pi →
        ‖utsMgSlope u z - V‖ + utsMgHess u z ≤ utsPairFactor * ε *
          (Real.sqrt (Real.exp z.re / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp z.re))) := by
  have hslab2 : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot, |X (Ψ w) 2| ≤ 2 * h := by
    intro w hw
    have h1 := hslab w hw
    rw [abs_le] at h1 hc₃ ⊢
    constructor <;> linarith
  -- Step 1: Plane tilt bound (Lemma 4.2(a)).
  have htilt_raw := thin_slab_multigraph_plane_tilt mg hNtot hρ₁ hε0.le (by positivity : 0 ≤ 2 * h)
    hρ_mid_gt hρ_mid_lt hslab2
  have hrew_tilt : 2 * h / (R / (2 * C₂)) + Real.pi * ε / 2 = 4 * C₂ * h / R + Real.pi * ε / 2 := by
    field_simp [hR.ne']; ring
  rw [hrew_tilt] at htilt_raw
  have htilt21 : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 21 / 100 :=
    htilt_raw.trans htilt_small
  -- Step 2: Scale bound (Lemma 4.2(b)).
  have hscale_raw := thin_slab_multigraph_scale_bound mg (by positivity : 0 ≤ 2 * h) htilt21
    hw_sep0 hw_sepk hslab2 hdrop
  have hNsep_pos : (0 : ℝ) < ((N_tot - 1 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ N_tot - 1 := by omega
    have : (2 : ℝ) ≤ ((N_tot - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hs_le_h : s ≤ 6 * h / (((N_tot - 1 : ℕ) : ℝ) * C₃) := by
    rw [le_div_iff₀ (mul_pos hNsep_pos hC₃)]
    linarith
  have hs_le_Cbar : s ≤ R / Cbar := by
    rw [le_div_iff₀ hCbar]
    have h1 : ((N_tot - 1 : ℕ) : ℝ) * C₃ * (s * Cbar) ≤ 6 * h * Cbar := by
      nlinarith only [hscale_raw, hCbar]
    have h2 : ((N_tot - 1 : ℕ) : ℝ) * C₃ * (s * Cbar) ≤ ((N_tot - 1 : ℕ) : ℝ) * C₃ * R :=
      h1.trans hscale_Cbar
    exact le_of_mul_le_mul_left h2 (mul_pos hNsep_pos hC₃)
  -- Step 3: UTS window bound.
  obtain ⟨V, hV, -, hUTS⟩ := almostFlatMultigraph_uts_window mg hρ₁ hR₀ hε0 (by linarith) htiny
    hlong hlow hhigh hα1 hα2 hsign
  -- Step 4: Anchor point `w_* = log (K_δ * h) + i (2πℓ + 2π)`.
  set ρ_star : ℝ := K_δ * h with hρs_def
  have hρs_pos : 0 < ρ_star := by positivity
  set w_star : ℂ := (Real.log ρ_star : ℂ) + ((2 * Real.pi * (ℓ : ℝ) + 2 * Real.pi : ℝ) : ℂ) * I
  have hw_star_re : w_star.re = Real.log ρ_star := by simp [w_star]
  have hw_star_im : w_star.im = 2 * Real.pi * (ℓ : ℝ) + 2 * Real.pi := by simp [w_star]
  have hball_star : ball w_star 1 ⊆ almostFlatLogRegion ρ₁ ρ₂ α N_tot := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre := abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm _) hz)
    have him := abs_lt.mp (lt_of_le_of_lt (abs_im_le_norm _) hz)
    rw [sub_re, hw_star_re] at hre
    rw [sub_im, hw_star_im] at him
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_l : Real.log ρ₁ ≤ Real.log R₀ - (utsGrowthSheets + 1) := by
      have h := Real.log_le_log hρ₁ hlow
      rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at h
      linarith
    have hlog_u : Real.log (2 ^ k * R₀) + (utsGrowthSheets + 1) ≤ Real.log ρ₂ := by
      have h := Real.log_le_log (by positivity) hhigh
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
      linarith
    have hlog_succ : Real.log (2 ^ (k + 1) * R₀) = Real.log 2 + Real.log (2 ^ k * R₀) := by
      rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    have hN10 := utsGrowthSheets_gt_ten
    have hpi := Real.pi_gt_three
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [hre.1, hanchor_low, hlog_l, hN10]
    · linarith only [hre.2, hanchor_high, hlog_u, hlog_succ, hlog2, hN10]
    · nlinarith only [him.1, hα1, hN10, hpi]
    · nlinarith only [him.2, hα2, hN10, hpi]
  -- Apply Lemma 4.3 via `thin_slab_sheet_outer_normal_bound` at `w_star`.
  let σ : ℝ := if 0 ≤ (T ![0, 0, 1]) 2 then 1 else -1
  have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by rcases hσ_or with h | h <;> simp [h]
  have houter := thin_slab_sheet_outer_normal_bound mg hε0.le hε10 hh htilt21 hball_star
    (by rw [hw_star_re, Real.exp_log hρs_pos, hρs_def]; nlinarith only [hKδ, hh])
    (fun w hw => hslab w (hball_star hw))
  have houter_le : ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w_star))) -
      σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ δ / 16 := by
    have h1 : Real.sqrt (h / Real.exp w_star.re) = 1 / Real.sqrt K_δ := by
      rw [hw_star_re, Real.exp_log hρs_pos, hρs_def,
        show h / (K_δ * h) = 1 / K_δ by field_simp [hh.ne'], Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [h1] at houter
    have h2 : 1860 * (1 / Real.sqrt K_δ) ≤ δ / 16 := by
      rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      exact hKδ_outer
    exact houter.trans h2
  -- Apply UTS at `w_star` and 1-Lipschitzness of `utsSlopeUnitNormal`.
  have huts_star := hUTS w_star (by rwa [hw_star_re]) (by rwa [hw_star_re])
    (by rw [hw_star_im, sub_self, abs_zero]; exact Real.pi_pos.le)
  have hslope_star : ‖utsMgSlope u w_star - V‖ ≤ δ / 16 := by
    have hHnn : 0 ≤ utsMgHess u w_star := norm_nonneg _
    have h1 : ‖utsMgSlope u w_star - V‖ ≤ utsPairFactor * ε *
        (Real.sqrt (ρ_star / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / ρ_star)) := by
      rw [hw_star_re, Real.exp_log hρs_pos] at huts_star
      linarith
    have hinner_ratio : R₀ / ρ_star ≤ 6 * M_uts / (((N_tot - 1 : ℕ) : ℝ) * C₃ * K_δ) := by
      have h1' : R₀ / ρ_star ≤ (M_uts * s) / ρ_star := div_le_div_of_nonneg_right hR₀_le hρs_pos.le
      have h2' : (M_uts * s) / ρ_star ≤ (M_uts * (6 * h / (((N_tot - 1 : ℕ) : ℝ) * C₃))) / (K_δ * h) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_h hMuts.le) hρs_pos.le
      have h3' : (M_uts * (6 * h / (((N_tot - 1 : ℕ) : ℝ) * C₃))) / (K_δ * h) =
          6 * M_uts / (((N_tot - 1 : ℕ) : ℝ) * C₃ * K_δ) := by
        field_simp [hh.ne', hNsep_pos.ne', hC₃.ne', (show K_δ ≠ 0 by linarith)]
      linarith
    have hinner_le : utsPairFactor * ε * Real.sqrt (R₀ / ρ_star) ≤ δ / 32 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner_ratio)
        (mul_nonneg utsPairFactor_pos.le hε0.le)).trans hKδ_inner
    have h2 : utsPairFactor * ε * (Real.sqrt (ρ_star / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / ρ_star)) =
        utsPairFactor * ε * Real.sqrt (K_δ * h / (2 ^ (k + 1) * R₀)) +
          utsPairFactor * ε * Real.sqrt (R₀ / ρ_star) := by rw [hρs_def]; ring
    linarith
  have hlip_star :
      ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w_star))) -
        coordinateToEuclidean (T.symm (utsSlopeUnitNormal V))‖ ≤ δ / 16 := by
    rw [← map_sub, ← map_sub, orthogonal_coord_norm_eq (orthogonal_symm mg.orthogonal), map_sub]
    exact (utsSlopeUnitNormal_lip _ _).trans hslope_star
  -- Triangle inequality + multiply by `σ = ±1` to orient `σ • n_V` toward `+e₃`.
  have hfinal_tilt :
      ‖coordinateToEuclidean (σ • T.symm (utsSlopeUnitNormal V)) -
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ δ / 8 := by
    have htri : ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal V)) -
        σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ δ / 8 := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        (coordinateToEuclidean (T.symm (utsSlopeUnitNormal V)))
        (coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w_star))))
        (σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))
      rw [norm_sub_rev] at hlip_star
      linarith only [h1, hlip_star, houter_le]
    have hσ_mul : coordinateToEuclidean (σ • T.symm (utsSlopeUnitNormal V)) -
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ) =
        σ • (coordinateToEuclidean (T.symm (utsSlopeUnitNormal V)) -
          σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)) := by
      rw [map_smul, smul_sub, smul_smul]
      have hsq : σ * σ = 1 := by rcases hσ_or with h | h <;> simp [h]
      rw [hsq, one_smul]
    rw [hσ_mul, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
    exact htri
  exact ⟨hs_le_Cbar, htilt_raw, V, hV, σ, hσ_or, hfinal_tilt, hUTS⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_uts_outer_tilt_transfer
