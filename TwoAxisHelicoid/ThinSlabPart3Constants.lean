import TwoAxisHelicoid.ThinSlabPart3Interfaces
import TwoAxisHelicoid.ThinSlabUTSAdapter
import TwoAxisHelicoid.ThinSlabUTSGlobalRegraph
import TwoAxisHelicoid.SublinearSepSheetGradientWindow
import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.PStarSurfaceSturm

/-!
# Consolidated acyclic order of constants for CM IV Part III (Node B7)

Fixes the entire CM IV Part III constant hierarchy in strict acyclic order from
`ThinSlabThmII22Data`, `ThinSlabPropII13Data`, and `ThinSlabPStarData`:

`part3SepExp (= 1/16)` → `part3SepSheets` → `part3N`, `part3HarnackFactor` →
`(ε₀, C₂_min)` (Prop II.1.3) → `ε := min part3Eps ε₀` →
`(C₁, C₂, C₃)` (Thm II.2.2) → `(C₀, β_II13)` (Prop II.1.3) →
`R₁ := max R₁_pstar (pstarSurfaceCoreRadius C₁)`, `C₄` (`(P★)` at `32 R₁ C₁`) →
`C₆` (Cor III.1.8) → `C` (UTS inner beat + `64 C₄` + `2 R₁`) →
`C_b` (`(P★)` at `4 C C₁`) → `δ` (cone slope) → `Cbar` (UTS outer beat + scales) →
`K_δ` (Lemma 4.3 anchor) → `β₀` (slab thickness, chosen LAST!).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-! ## Universal Part III numerical parameters (before D1/D4/D5/E0) -/

/-- Fixed sublinear separation exponent `α_sep = 1 / 16` (`< 1 / 2`, beaten by UTS inner decay). -/
def part3SepExp : ℝ := 1 / 16

theorem part3SepExp_pos : 0 < part3SepExp := by norm_num [part3SepExp]

/-- Required sheet count from `sublinear_sep_sheet_grad_log_gradient` at `part3SepExp`. -/
def part3SepSheets : ℝ :=
  Classical.choose (sublinear_sep_sheet_grad_log_gradient part3SepExp_pos)

theorem part3SepSheets_gt_ten : 10 < part3SepSheets :=
  (Classical.choose_spec (sublinear_sep_sheet_grad_log_gradient part3SepExp_pos)).1

theorem part3SepSheets_spec :
    ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R part3SepSheets) →
      (∀ z ∈ sublinearSepSheetRegion R part3SepSheets, 0 < sublinearSepSeparation u z) →
      ∀ a ∈ closedBall (Real.log R : ℂ) 6,
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) a ≤ part3SepExp ^ 2 :=
  (Classical.choose_spec (sublinear_sep_sheet_grad_log_gradient part3SepExp_pos)).2

/-- Universal sheet count `N` large enough for Lemma III.1.6, UTS window, and global re-graphing. -/
def part3N : ℕ :=
  max (2 * Nat.ceil part3SepSheets + 34) (2 * Nat.ceil utsGrowthSheets + 34)

theorem part3N_ge_30 : 30 ≤ part3N := by
  unfold part3N
  exact le_trans (by omega) (le_max_left _ _)

theorem part3N_ge_34 : 34 ≤ part3N := by
  unfold part3N
  exact le_trans (by omega) (le_max_left _ _)

theorem part3N_ge_sep : 2 * part3SepSheets + 24 ≤ (part3N : ℝ) := by
  have h1 : 2 * Nat.ceil part3SepSheets + 34 ≤ part3N := le_max_left _ _
  have h2 : part3SepSheets ≤ (Nat.ceil part3SepSheets : ℝ) := Nat.le_ceil part3SepSheets
  have h3 : (2 * Nat.ceil part3SepSheets + 34 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast h1
  linarith

theorem part3N_ge_uts : 2 * utsGrowthSheets + 24 ≤ (part3N : ℝ) := by
  have h1 : 2 * Nat.ceil utsGrowthSheets + 34 ≤ part3N := le_max_right _ _
  have h2 : utsGrowthSheets ≤ (Nat.ceil utsGrowthSheets : ℝ) := Nat.le_ceil utsGrowthSheets
  have h3 : (2 * Nat.ceil utsGrowthSheets + 34 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast h1
  linarith

/-- Number of radius-`1/2` log-polar Harnack steps bridging `g` and `mg_h` in Lemma III.1.6. -/
def part3HarnackSteps : ℕ := Nat.ceil (4 * (part3SepSheets + 1)) + 32 * part3N + 40

/-- Universal Harnack constant bridging `[s, exp(part3SepSheets + 1) * s]` in Lemma III.1.6. -/
def part3HarnackFactor : ℝ := minimalGraphSeparationHarnackConstant ^ part3HarnackSteps

theorem part3HarnackFactor_ge_one : 1 ≤ part3HarnackFactor :=
  one_le_pow₀ sector_harnack_constant_one_le

theorem part3HarnackFactor_pos : 0 < part3HarnackFactor :=
  lt_of_lt_of_le zero_lt_one part3HarnackFactor_ge_one

/-- Universal inner-radius shift factor `M_uts = exp(utsGrowthSheets + 1) / 2` so that
`R₀ = M_uts * s` satisfies `s / 4 ≤ s / 2 = exp(-(utsGrowthSheets + 1)) * R₀`. -/
def part3Muts : ℝ := Real.exp (utsGrowthSheets + 1) / 2

theorem part3Muts_pos : 0 < part3Muts := by unfold part3Muts; positivity

theorem part3Muts_gt_one : 1 < part3Muts := by
  unfold part3Muts
  have h1 : (2 : ℝ) < Real.exp (utsGrowthSheets + 1) := by
    have hgt := utsGrowthSheets_gt_ten
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact h2.trans_le (Real.exp_le_exp.mpr (by linarith))
  linarith

/-- Universal slope tolerance `part3Eps` small enough for UTS, linear height growth,
and global horizontal re-graphing (`π ε / 2 ≤ 1 / 2000`). -/
def part3Eps : ℝ :=
  min (1 / (10000 * ((part3N : ℝ) + 1))) (1 / (2 * Real.sqrt (max 1 utsMgTinyConstant)))

theorem part3Eps_pos : 0 < part3Eps := by
  unfold part3Eps
  have hN : (0 : ℝ) < (part3N : ℝ) + 1 := by positivity
  have hm : (0 : ℝ) < max 1 utsMgTinyConstant := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact lt_min (by positivity) (by positivity)

theorem part3Eps_le_inv_10000N : part3Eps ≤ 1 / (10000 * ((part3N : ℝ) + 1)) := min_le_left _ _

theorem part3Eps_le_1000 : part3Eps ≤ 1 / 1000 := by
  have hN : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast part3N_ge_30
  have h1 := part3Eps_le_inv_10000N
  have h2 : (1 : ℝ) / (10000 * ((part3N : ℝ) + 1)) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact h1.trans h2

theorem part3Eps_tiny : part3Eps ^ 2 * utsMgTinyConstant ≤ 1 / 2 := by
  have h1 : part3Eps ≤ 1 / (2 * Real.sqrt (max 1 utsMgTinyConstant)) := min_le_right _ _
  have hm_pos : (0 : ℝ) < max 1 utsMgTinyConstant := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsq : part3Eps ^ 2 ≤ (1 / (2 * Real.sqrt (max 1 utsMgTinyConstant))) ^ 2 :=
    pow_le_pow_left₀ part3Eps_pos.le h1 2
  have hval : (1 / (2 * Real.sqrt (max 1 utsMgTinyConstant))) ^ 2 =
      1 / (4 * max 1 utsMgTinyConstant) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
  rw [hval] at hsq
  have hle : utsMgTinyConstant ≤ max 1 utsMgTinyConstant := le_max_right _ _
  by_cases ht : 0 ≤ utsMgTinyConstant
  · calc part3Eps ^ 2 * utsMgTinyConstant
        ≤ (1 / (4 * max 1 utsMgTinyConstant)) * max 1 utsMgTinyConstant :=
          mul_le_mul hsq hle ht (by positivity)
      _ = 1 / 4 := by field_simp [hm_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  · push Not at ht
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le).trans (by norm_num)

theorem part3Eps_height_budget : 2 * Real.pi * (part3N : ℝ) * part3Eps ≤ 1 / 100 := by
  have h1 := part3Eps_le_inv_10000N
  have hN : (0 : ℝ) < (part3N : ℝ) + 1 := by positivity
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h2 : 2 * Real.pi * (part3N : ℝ) * (1 / (10000 * ((part3N : ℝ) + 1))) ≤ 1 / 100 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hN0 : (0 : ℝ) ≤ (part3N : ℝ) := Nat.cast_nonneg _
    nlinarith only [hpi, hN0]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

theorem part3Eps_tilt_budget : Real.pi * part3Eps / 2 ≤ 1 / 2000 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hN : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast part3N_ge_30
  have h1 : part3Eps ≤ 1 / 10000 := by
    refine part3Eps_le_inv_10000N.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  nlinarith only [hpi, h1, part3Eps_pos]

/-! ## Bundled acyclic Part III constant hierarchy (Node B7) -/

/-- Complete acyclic constant package for CM IV Part III, constructed purely from
`ThinSlabThmII22Data`, `ThinSlabPropII13Data`, and `ThinSlabPStarData`. -/
structure ThinSlabPart3Constants where
  ε : ℝ
  C₁ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  C₀ : ℝ
  β_II13 : ℝ
  R₁ : ℝ
  C₄ : ℝ
  C₆ : ℝ
  C : ℝ
  C_b : ℝ
  δ : ℝ
  Cbar : ℝ
  K_δ : ℝ
  β₀ : ℝ
  -- Slope tolerance bounds (`ε = min part3Eps ε₀`)
  hε_pos : 0 < ε
  hε_le_part3Eps : ε ≤ part3Eps
  hε_le_1000 : ε ≤ 1 / 1000
  hε_tiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2
  hε_height_budget : 2 * Real.pi * (part3N : ℝ) * ε ≤ 1 / 100
  hε_tilt_budget : Real.pi * ε / 2 ≤ 1 / 2000
  -- Positivity & baseline order bounds
  hC₁ : 1 ≤ C₁
  hC₂ : 8 ≤ C₂
  hC₃ : 0 < C₃
  hC₀ : 1 ≤ C₀
  hβ_II13 : 0 < β_II13
  hR₁ : 8 ≤ R₁
  hR₁_core : pstarSurfaceCoreRadius C₁ ≤ R₁
  hC₄ : 32 ≤ C₄
  hC₆_def : C₆ = C₃ / (2048 * part3HarnackFactor * C₄)
  hC_ge_64C₄ : 64 * C₄ ≤ C
  hC_ge_2R₁ : 2 * R₁ ≤ C
  hC_ge_64 : 64 ≤ C
  hC_ge_utsStart : 16 * Real.exp 1 * part3Muts ≤ C
  hC_uts_inner :
    (10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2 +
      2 * utsPairFactor * ε * Real.sqrt (2 * part3Muts)) *
      (2 / C) ^ ((7 : ℝ) / 16) ≤ C₆ / 8
  hCb : 32 ≤ C_b
  hδ_pos : 0 < δ
  hδ_le_half : δ ≤ 1 / 2
  hδ_le_sep : δ ≤ (1 / 4) * C₆ * (2 / (3 * C_b)) ^ part3SepExp
  hCbar_ge_C₀ : 64 * C₂ * C₀ ≤ Cbar
  hCbar_ge_C₄ : 64 * C₂ * C₄ ≤ Cbar
  hCbar_ge_Cb : 64 * C₂ * C_b ≤ Cbar
  hCbar_ge_C : 64 * C₂ * C ≤ Cbar
  hCbar_ge_utsDom : 64 * C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts ≤ Cbar
  hCbar_ge_sepDom : 256 * C₂ * Real.exp (part3SepSheets + 2) * C_b ≤ Cbar
  hCbar_ge_utsCb : 256 * C₂ * Real.exp (utsGrowthSheets + 2) * C_b ≤ Cbar
  hCbar_ge_core : 16 * (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) ≤ Cbar
  hCbar_uts_outer :
    2 * utsPairFactor * ε *
      Real.sqrt (6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) / Cbar) ≤ δ / 2
  hKδ_ge_5 : 5 ≤ K_δ
  hKδ_outer : 1860 ≤ (δ / 16) * Real.sqrt K_δ
  hKδ_inner :
    utsPairFactor * ε *
      Real.sqrt (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ)) ≤ δ / 32
  hKδ_anchor_low :
    6 * Real.exp 1 * part3Muts ≤ ((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ
  hβ₀_pos : 0 < β₀
  hβ₀_le_δ48 : β₀ ≤ δ / 48
  hβ₀_II13 : 16 * β₀ ≤ β_II13
  hβ₀_tilt : 128 * C₂ * β₀ ≤ 1 / 2000
  hβ₀_scale_Cbar : 192 * β₀ * Cbar ≤ ((part3N - 1 : ℕ) : ℝ) * C₃
  hβ₀_anchor_high : 64 * Real.exp 1 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1) ≤ 1
  hβ₀_anchor_uts :
    utsPairFactor * ε *
      Real.sqrt (64 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1)) ≤ δ / 32
  hβ₀_propIII22_Rloc : 384 * C₂ * β₀ ≤ δ
  hβ₀_c5_Rloc :
    512 * C₂ * C₄ * β₀ ≤ (C₃ / (2 * part3HarnackFactor)) * (1 / (6 * C_b)) ^ part3SepExp
  -- Instantiated geometric inputs at the chosen constants
  thmII22 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
      (d : ThinSlabVerticalDisk M Y V r β) (y : M) (s R_loc : ℝ),
      ThinSlabPairIII11 d C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      4 * C₂ * s < R_loc →
      Nonempty (ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
  propII13 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
      (d : ThinSlabVerticalDisk M Y V r β),
      ∃ oh_of : ∀ {y : M} {s R_loc : ℝ},
        ThinSlabPairIII11 d C₁ 8 y s →
        0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
        8 * C₂ * C₀ * s < R_loc →
        β * r ≤ β_II13 * R_loc →
        (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃) →
        ThinSlabOtherHalfData d g,
      ∀ {y : M} {s R_loc : ℝ}
        (hp : ThinSlabPairIII11 d C₁ 8 y s)
        (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
        (hscale : 8 * C₂ * C₀ * s < R_loc) (hβ : β * r ≤ β_II13 * R_loc)
        (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
        {y' : M} {s' R_loc' : ℝ}
        (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
        (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
        (hscale' : 8 * C₂ * C₀ * s' < R_loc') (hβ' : β * r ≤ β_II13 * R_loc')
        (g' : ThinSlabPairGraph d y' s' R_loc' part3N ε C₂ C₃),
        R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc →
        y' ∈ (oh_of hp hR hB hscale hβ g).SigmaMinus →
        thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
          (oh_of hp hR hB hscale hβ g).SigmaMinus \
            ((oh_of hp hR hB hscale hβ g).E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) →
        ((4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
          32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
         (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) →
        (oh_of hp' hR' hB' hscale' hβ' g').SigmaMinus ⊆
          (oh_of hp hR hB hscale hβ g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)
  pStar_C₄ :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
      (d : ThinSlabVerticalDisk M Y V r β) (y : M) (s R_loc : ℝ),
      ThinSlabPairIII11 d C₁ R₁ y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      4 * C₄ * C₂ * s < R_loc →
      ∀ (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
        (oh : ThinSlabOtherHalfData d g),
        (∃ z ∈ oh.SigmaMinus,
          z ∈ thinSlabExtrinsicBallComponent Y V y (C₄ * s / 2) ∧
          8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
          32 * R₁ * C₁ ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
            surfaceCurvatureScale Y z) ∨
        (∃ z ∈ oh.SigmaMinus,
          z ∈ thinSlabExtrinsicBallComponent Y V y (C₄ * s / 2) ∧
          dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
          z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
          thinSlabIntrinsicClosedBall d z (2 * s) ⊆
            oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
          32 * R₁ * C₁ ≤ (8 * s) * surfaceCurvatureScale Y z)
  pStar_Cb :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
      (d : ThinSlabVerticalDisk M Y V r β) (y : M) (s R_loc : ℝ),
      ThinSlabPairIII11 d C₁ R₁ y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      4 * C_b * C₂ * s < R_loc →
      ∀ (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
        (oh : ThinSlabOtherHalfData d g),
        (∃ z ∈ oh.SigmaMinus,
          z ∈ thinSlabExtrinsicBallComponent Y V y (C_b * s / 2) ∧
          8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
          4 * C * C₁ ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
            surfaceCurvatureScale Y z) ∨
        (∃ z ∈ oh.SigmaMinus,
          z ∈ thinSlabExtrinsicBallComponent Y V y (C_b * s / 2) ∧
          dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
          z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
          thinSlabIntrinsicClosedBall d z (2 * s) ⊆
            oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
          4 * C * C₁ ≤ (8 * s) * surfaceCurvatureScale Y z)

/-- **Node B7 (acyclic construction of the CM IV Part III constant package).** -/
theorem thin_slab_part3_constants_exists
    (hII22 : ThinSlabThmII22Data) (hII13 : ThinSlabPropII13Data) (hPStar : ThinSlabPStarData) :
    Nonempty ThinSlabPart3Constants := by
  have hN3 : 3 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  obtain ⟨ε₀, C₂_min, hε₀_pos, hC₂_min_8, hII13'⟩ := hII13
  set ε : ℝ := min part3Eps ε₀ with hε_def
  have hε_pos : 0 < ε := lt_min part3Eps_pos hε₀_pos
  have hε_le_part3Eps : ε ≤ part3Eps := min_le_left _ _
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_right _ _
  have hε_le_1000 : ε ≤ 1 / 1000 := hε_le_part3Eps.trans part3Eps_le_1000
  have hε_tiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2 := by
    by_cases ht : 0 ≤ utsMgTinyConstant
    · have hsq : ε ^ 2 ≤ part3Eps ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le_part3Eps 2
      exact (mul_le_mul_of_nonneg_right hsq ht).trans part3Eps_tiny
    · push Not at ht
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le).trans (by norm_num)
  have hε_height_budget : 2 * Real.pi * (part3N : ℝ) * ε ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hε_le_part3Eps (by positivity)).trans part3Eps_height_budget
  have hε_tilt_budget : Real.pi * ε / 2 ≤ 1 / 2000 := by
    have h1 : Real.pi * ε / 2 ≤ Real.pi * part3Eps / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le_part3Eps Real.pi_pos.le) (by norm_num)
    exact h1.trans part3Eps_tilt_budget
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂_ge_min, hC₃, thmII22⟩ :=
    hII22 part3N ε C₂_min hN3 hε_pos hε_le_1000 hC₂_min_8
  have hC₂ : 8 ≤ C₂ := hC₂_min_8.trans hC₂_ge_min
  obtain ⟨C₀, β_II13, hC₀, hβ_II13, propII13⟩ :=
    hII13' part3N ε C₁ C₂ C₃ hN3 hε_pos hε_le_1000 hε_le_ε₀
      part3N_ge_uts hε_tiny hε_height_budget hC₁ hC₂_ge_min hC₃
  obtain ⟨R₁_pstar, hR₁_pstar, hPStar_jump⟩ :=
    hPStar part3N ε C₁ C₂ C₃ hN3 hε_pos hε_le_1000
      part3N_ge_uts hε_tiny hε_height_budget hC₁ hC₂ hC₃
  set R₁ : ℝ := max R₁_pstar (pstarSurfaceCoreRadius C₁) with hR₁_def
  have hR₁ : 8 ≤ R₁ := hR₁_pstar.trans (le_max_left _ _)
  have hR₁_core : pstarSurfaceCoreRadius C₁ ≤ R₁ := le_max_right _ _
  have hT₁ : 0 < 32 * R₁ * C₁ := by positivity
  obtain ⟨C₄, hC₄, pStar_C₄_raw⟩ := hPStar_jump (32 * R₁ * C₁) hT₁
  have pStar_C₄ :
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
        (d : ThinSlabVerticalDisk M Y V r β) (y : M) (s R_loc : ℝ),
        ThinSlabPairIII11 d C₁ R₁ y s →
        0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
        4 * C₄ * C₂ * s < R_loc →
        ∀ (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
          (oh : ThinSlabOtherHalfData d g),
          (∃ z ∈ oh.SigmaMinus,
            z ∈ thinSlabExtrinsicBallComponent Y V y (C₄ * s / 2) ∧
            8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
            32 * R₁ * C₁ ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
              surfaceCurvatureScale Y z) ∨
          (∃ z ∈ oh.SigmaMinus,
            z ∈ thinSlabExtrinsicBallComponent Y V y (C₄ * s / 2) ∧
            dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
            z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
            thinSlabIntrinsicClosedBall d z (2 * s) ⊆
              oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
            32 * R₁ * C₁ ≤ (8 * s) * surfaceCurvatureScale Y z) := by
    intro M _ _ _ _ Y V r β d y s R_loc pair hR hB hscale g oh
    exact pStar_C₄_raw M Y V r β d y s R_loc (pair.mono (le_max_left _ _)) hR hB hscale g oh
  set C₆ : ℝ := C₃ / (2048 * part3HarnackFactor * C₄) with hC₆_def
  have hHF_pos : 0 < part3HarnackFactor := part3HarnackFactor_pos
  have hC₆_pos : 0 < C₆ := by positivity
  set A_in : ℝ :=
    10 * (part3N : ℝ) * Real.exp 1 * part3Muts + 2 +
      2 * utsPairFactor * ε * Real.sqrt (2 * part3Muts) with hAin_def
  have hAin_pos : 0 < A_in := by
    have := utsPairFactor_pos; have := part3Muts_pos; positivity
  set C : ℝ :=
    max (max (max (64 * C₄) (2 * R₁)) (max 64 (16 * Real.exp 1 * part3Muts)))
      (2 * (8 * A_in / C₆) ^ 4) with hC_def
  have hC_ge_64C₄ : 64 * C₄ ≤ C :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC_ge_2R₁ : 2 * R₁ ≤ C :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC_ge_64 : 64 ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC_ge_utsStart : 16 * Real.exp 1 * part3Muts ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC_ge_pow : 2 * (8 * A_in / C₆) ^ 4 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge_64
  have hC_uts_inner : A_in * (2 / C) ^ ((7 : ℝ) / 16) ≤ C₆ / 8 := by
    have h2C_pos : 0 < 2 / C := by positivity
    have h2C_le_one : 2 / C ≤ 1 := by rw [div_le_one hC_pos]; linarith
    have hexp : (2 / C) ^ ((7 : ℝ) / 16) ≤ (2 / C) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_ge h2C_pos h2C_le_one (by norm_num)
    have hpow : (2 / C) ^ ((1 : ℝ) / 4) ≤ C₆ / (8 * A_in) := by
      have hbase : 2 / C ≤ (C₆ / (8 * A_in)) ^ (4 : ℕ) := by
        rw [div_le_iff₀ hC_pos]
        have hpos1 : 0 < (8 * A_in / C₆) ^ (4 : ℕ) := by positivity
        have hinv : (C₆ / (8 * A_in)) ^ (4 : ℕ) = ((8 * A_in / C₆) ^ (4 : ℕ))⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hinv]
        have hmul := mul_le_mul_of_nonneg_left hC_ge_pow (inv_nonneg.mpr hpos1.le)
        have hcancel : ((8 * A_in / C₆) ^ (4 : ℕ))⁻¹ * (2 * (8 * A_in / C₆) ^ (4 : ℕ)) = 2 := by
          field_simp [hpos1.ne']
        linarith
      calc (2 / C) ^ ((1 : ℝ) / 4)
          ≤ ((C₆ / (8 * A_in)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow h2C_pos.le hbase (by norm_num)
        _ = ((C₆ / (8 * A_in)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_natCast]; norm_num
        _ = (C₆ / (8 * A_in)) ^ ((4 : ℝ) * ((1 : ℝ) / 4)) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = C₆ / (8 * A_in) := by norm_num
    calc A_in * (2 / C) ^ ((7 : ℝ) / 16)
        ≤ A_in * (2 / C) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hexp hAin_pos.le
      _ ≤ A_in * (C₆ / (8 * A_in)) := mul_le_mul_of_nonneg_left hpow hAin_pos.le
      _ = C₆ / 8 := by field_simp [hAin_pos.ne']
  have hT₂ : 0 < 4 * C * C₁ := by positivity
  obtain ⟨C_b, hCb, pStar_Cb_raw⟩ := hPStar_jump (4 * C * C₁) hT₂
  have pStar_Cb :
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β : ℝ)
        (d : ThinSlabVerticalDisk M Y V r β) (y : M) (s R_loc : ℝ),
        ThinSlabPairIII11 d C₁ R₁ y s →
        0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
        4 * C_b * C₂ * s < R_loc →
        ∀ (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
          (oh : ThinSlabOtherHalfData d g),
          (∃ z ∈ oh.SigmaMinus,
            z ∈ thinSlabExtrinsicBallComponent Y V y (C_b * s / 2) ∧
            8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
            4 * C * C₁ ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
              surfaceCurvatureScale Y z) ∨
          (∃ z ∈ oh.SigmaMinus,
            z ∈ thinSlabExtrinsicBallComponent Y V y (C_b * s / 2) ∧
            dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
            z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
            thinSlabIntrinsicClosedBall d z (2 * s) ⊆
              oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
            4 * C * C₁ ≤ (8 * s) * surfaceCurvatureScale Y z) := by
    intro M _ _ _ _ Y V r β d y s R_loc pair hR hB hscale g oh
    exact pStar_Cb_raw M Y V r β d y s R_loc (pair.mono (le_max_left _ _)) hR hB hscale g oh
  set δ : ℝ := min (1 / 2) ((1 / 4) * C₆ * (2 / (3 * C_b)) ^ part3SepExp) with hδ_def
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    have : 0 < (2 / (3 * C_b)) ^ part3SepExp := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_sep : δ ≤ (1 / 4) * C₆ * (2 / (3 * C_b)) ^ part3SepExp := min_le_right _ _
  set B_out : ℝ :=
    (4 * utsPairFactor * ε / δ) ^ 2 * (6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1))
  set Cbar : ℝ :=
    max (max (max (64 * C₂ * C₀) (64 * C₂ * C₄)) (max (64 * C₂ * C_b) (64 * C₂ * C)))
      (max (max (64 * C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts)
          (max (256 * C₂ * Real.exp (part3SepSheets + 2) * C_b)
            (256 * C₂ * Real.exp (utsGrowthSheets + 2) * C_b)))
        (max (max 1 B_out) (16 * (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1))))
  have hCbar_ge_C₀ : 64 * C₂ * C₀ ≤ Cbar :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCbar_ge_C₄ : 64 * C₂ * C₄ ≤ Cbar :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCbar_ge_Cb : 64 * C₂ * C_b ≤ Cbar :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCbar_ge_C : 64 * C₂ * C ≤ Cbar :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCbar_ge_utsDom : 64 * C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts ≤ Cbar :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCbar_ge_sepDom : 256 * C₂ * Real.exp (part3SepSheets + 2) * C_b ≤ Cbar :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hCbar_ge_utsCb : 256 * C₂ * Real.exp (utsGrowthSheets + 2) * C_b ≤ Cbar :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hCbar_ge_1 : 1 ≤ Cbar :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCbar_ge_Bout : B_out ≤ Cbar :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCbar_ge_core : 16 * (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) ≤ Cbar :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCbar_pos : 0 < Cbar := lt_of_lt_of_le zero_lt_one hCbar_ge_1
  have hCbar_uts_outer :
      2 * utsPairFactor * ε *
        Real.sqrt (6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) / Cbar) ≤ δ / 2 := by
    have hU : 0 < utsPairFactor := utsPairFactor_pos
    have hnum_pos : 0 < 6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) := by positivity
    have hsq : 6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) / Cbar ≤
        (δ / (4 * utsPairFactor * ε)) ^ 2 := by
      rw [div_le_iff₀ hCbar_pos]
      have hfactor : 0 < (4 * utsPairFactor * ε / δ) ^ 2 := by positivity
      have hinv : (δ / (4 * utsPairFactor * ε)) ^ 2 =
          ((4 * utsPairFactor * ε / δ) ^ 2)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv]
      have hmul := mul_le_mul_of_nonneg_right hCbar_ge_Bout (inv_nonneg.mpr hfactor.le)
      have hcancel : B_out * ((4 * utsPairFactor * ε / δ) ^ 2)⁻¹ =
          6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) := by
        dsimp [B_out]; field_simp [hfactor.ne']
      linarith
    have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc 2 * utsPairFactor * ε *
            Real.sqrt (6 * C_b * C₂ * Real.exp (utsGrowthSheets + 1) / Cbar)
        ≤ 2 * utsPairFactor * ε * (δ / (4 * utsPairFactor * ε)) :=
          mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = δ / 2 := by field_simp [hU.ne', hε_pos.ne']; ring
  have hN1_pos : (0 : ℝ) < ((part3N - 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ part3N - 1 := by have := part3N_ge_30; omega
    have : (1 : ℝ) ≤ ((part3N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  set K_δ : ℝ :=
    max (max 5 ((1860 * 16 / δ) ^ 2))
      (max ((32 * utsPairFactor * ε / δ) ^ 2 *
          (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃)))
        (6 * Real.exp 1 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃)))
  have hKδ_ge_5 : 5 ≤ K_δ := (le_max_left _ _).trans (le_max_left _ _)
  have hKδ_pos : 0 < K_δ := lt_of_lt_of_le (by norm_num) hKδ_ge_5
  have hKδ_outer : 1860 ≤ (δ / 16) * Real.sqrt K_δ := by
    have h1 : (1860 * 16 / δ) ^ 2 ≤ K_δ := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : 1860 * 16 / δ ≤ Real.sqrt K_δ := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ 1860 * 16 / δ)] using Real.sqrt_le_sqrt h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ / 16)
    have h4 : (δ / 16) * (1860 * 16 / δ) = 1860 := by field_simp [hδ_pos.ne']
    linarith
  have hKδ_inner :
      utsPairFactor * ε *
        Real.sqrt (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ)) ≤ δ / 32 := by
    have hU := utsPairFactor_pos; have hM := part3Muts_pos
    have h1 : (32 * utsPairFactor * ε / δ) ^ 2 *
        (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃)) ≤ K_δ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hsq : 6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ) ≤
        (δ / (32 * utsPairFactor * ε)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hfac : 0 < (32 * utsPairFactor * ε / δ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((part3N - 1 : ℕ) : ℝ) * C₃ * (δ / (32 * utsPairFactor * ε)) ^ 2)
      have hsimp : ((part3N - 1 : ℕ) : ℝ) * C₃ * (δ / (32 * utsPairFactor * ε)) ^ 2 *
          ((32 * utsPairFactor * ε / δ) ^ 2 *
            (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃))) = 6 * part3Muts := by
        field_simp [hN1_pos.ne', hC₃.ne', hδ_pos.ne', hU.ne', hε_pos.ne']
      nlinarith only [hmul, hsimp]
    have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc utsPairFactor * ε *
            Real.sqrt (6 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ))
        ≤ utsPairFactor * ε * (δ / (32 * utsPairFactor * ε)) :=
          mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = δ / 32 := by field_simp [hU.ne', hε_pos.ne']
  have hKδ_anchor_low :
      6 * Real.exp 1 * part3Muts ≤ ((part3N - 1 : ℕ) : ℝ) * C₃ * K_δ := by
    have h1 : 6 * Real.exp 1 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * C₃) ≤ K_δ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 := (div_le_iff₀ (by positivity : 0 < ((part3N - 1 : ℕ) : ℝ) * C₃)).mp h1
    linarith
  set K_min : ℝ := (C₃ / (2 * part3HarnackFactor)) * (1 / (6 * C_b)) ^ part3SepExp
  have hKmin_pos : 0 < K_min := mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  set β₀ : ℝ :=
    min
      (min (min (δ / 48) (β_II13 / 16))
        (min (1 / (256000 * C₂)) ((((part3N - 1 : ℕ) : ℝ) * C₃) / (192 * Cbar))))
      (min (min (1 / (64 * Real.exp 1 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1)))
          ((δ / (32 * utsPairFactor * ε)) ^ 2 /
            (64 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1))))
        (min (δ / (384 * C₂)) (K_min / (512 * C₂ * C₄))))
  have hβ₀_pos : 0 < β₀ := by
    have hU := utsPairFactor_pos
    exact lt_min
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hβ₀_le_δ48 : β₀ ≤ δ / 48 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hβ₀_II13 : 16 * β₀ ≤ β_II13 := by
    have h1 : β₀ ≤ β_II13 / 16 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hβ₀_tilt : 128 * C₂ * β₀ ≤ 1 / 2000 := by
    have h1 : β₀ ≤ 1 / (256000 * C₂) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 128 * C₂)
    have h3 : 128 * C₂ * (1 / (256000 * C₂)) = 1 / 2000 := by
      calc 128 * C₂ * (1 / (256000 * C₂)) = (1 / 2000) * (C₂ / C₂) := by ring
        _ = 1 / 2000 := by rw [div_self (by linarith), mul_one]
    linarith
  have hβ₀_scale_Cbar : 192 * β₀ * Cbar ≤ ((part3N - 1 : ℕ) : ℝ) * C₃ := by
    have h1 : β₀ ≤ (((part3N - 1 : ℕ) : ℝ) * C₃) / (192 * Cbar) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 192 * Cbar)).mp h1
    linarith
  have hβ₀_anchor_high : 64 * Real.exp 1 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1) ≤ 1 := by
    have h1 : β₀ ≤ 1 / (64 * Real.exp 1 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1)) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 64 * Real.exp 1 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1))).mp h1
    linarith
  have hβ₀_anchor_uts :
      utsPairFactor * ε *
        Real.sqrt (64 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1)) ≤ δ / 32 := by
    have hU := utsPairFactor_pos
    have h1 : β₀ ≤ (δ / (32 * utsPairFactor * ε)) ^ 2 /
        (64 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1)) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 64 * K_δ * C₂ * Real.exp (utsGrowthSheets + 1))).mp h1
    have h3 : 64 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1) ≤
        (δ / (32 * utsPairFactor * ε)) ^ 2 := by linarith
    have hrt := (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    calc utsPairFactor * ε *
            Real.sqrt (64 * K_δ * β₀ * C₂ * Real.exp (utsGrowthSheets + 1))
        ≤ utsPairFactor * ε * (δ / (32 * utsPairFactor * ε)) :=
          mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = δ / 32 := by field_simp [hU.ne', hε_pos.ne']
  have hβ₀_propIII22_Rloc : 384 * C₂ * β₀ ≤ δ := by
    have h1 : β₀ ≤ δ / (384 * C₂) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 384 * C₂)).mp h1
    linarith
  have hβ₀_c5_Rloc : 512 * C₂ * C₄ * β₀ ≤ K_min := by
    have h1 : β₀ ≤ K_min / (512 * C₂ * C₄) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 512 * C₂ * C₄)).mp h1
    linarith
  exact ⟨{
    ε := ε, C₁ := C₁, C₂ := C₂, C₃ := C₃, C₀ := C₀, β_II13 := β_II13, R₁ := R₁, C₄ := C₄, C₆ := C₆,
    C := C, C_b := C_b, δ := δ, Cbar := Cbar, K_δ := K_δ, β₀ := β₀,
    hε_pos := hε_pos, hε_le_part3Eps := hε_le_part3Eps, hε_le_1000 := hε_le_1000,
    hε_tiny := hε_tiny, hε_height_budget := hε_height_budget, hε_tilt_budget := hε_tilt_budget,
    hC₁ := hC₁, hC₂ := hC₂, hC₃ := hC₃, hC₀ := hC₀, hβ_II13 := hβ_II13,
    hR₁ := hR₁, hR₁_core := hR₁_core, hC₄ := hC₄,
    hC₆_def := hC₆_def, hC_ge_64C₄ := hC_ge_64C₄, hC_ge_2R₁ := hC_ge_2R₁,
    hC_ge_64 := hC_ge_64, hC_ge_utsStart := hC_ge_utsStart, hC_uts_inner := hC_uts_inner,
    hCb := hCb, hδ_pos := hδ_pos, hδ_le_half := hδ_le_half, hδ_le_sep := hδ_le_sep,
    hCbar_ge_C₀ := hCbar_ge_C₀, hCbar_ge_C₄ := hCbar_ge_C₄, hCbar_ge_Cb := hCbar_ge_Cb,
    hCbar_ge_C := hCbar_ge_C, hCbar_ge_utsDom := hCbar_ge_utsDom,
    hCbar_ge_sepDom := hCbar_ge_sepDom, hCbar_ge_utsCb := hCbar_ge_utsCb,
    hCbar_ge_core := hCbar_ge_core,
    hCbar_uts_outer := hCbar_uts_outer, hKδ_ge_5 := hKδ_ge_5, hKδ_outer := hKδ_outer,
    hKδ_inner := hKδ_inner, hKδ_anchor_low := hKδ_anchor_low, hβ₀_pos := hβ₀_pos,
    hβ₀_le_δ48 := hβ₀_le_δ48, hβ₀_II13 := hβ₀_II13, hβ₀_tilt := hβ₀_tilt,
    hβ₀_scale_Cbar := hβ₀_scale_Cbar, hβ₀_anchor_high := hβ₀_anchor_high,
    hβ₀_anchor_uts := hβ₀_anchor_uts, hβ₀_propIII22_Rloc := hβ₀_propIII22_Rloc,
    hβ₀_c5_Rloc := hβ₀_c5_Rloc,
    thmII22 := thmII22, propII13 := propII13, pStar_C₄ := pStar_C₄, pStar_Cb := pStar_Cb
  }⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_part3_constants_exists
