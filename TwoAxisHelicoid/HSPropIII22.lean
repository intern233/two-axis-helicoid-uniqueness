import TwoAxisHelicoid.PaperUnconditionalThinSlab
import TwoAxisHelicoid.HSNestMain
import TwoAxisHelicoid.HSStackOrder
import TwoAxisHelicoid.HSConstants
import TwoAxisHelicoid.CurvatureConicalDescent
import TwoAxisHelicoid.ThinSlabStartPair

/-!
# Half-Space CM IV Proposition III.2.2, Conical Descent Contradiction, and Near-Plane Curvature Estimate

Closes Part 1 of Colding–Minicozzi IV Theorem 0.2 unconditionally under the pure one-sided
half-space hypothesis `∀ q ∈ closure V, 0 ≤ Y q 2` (zero two-sided slab bound, zero `TraceData`):

* `hs_prop_III22`: half-space conical descent step preserving `Y y 2 ≤ hsStartBeta c * r` and
  `t ≤ hsStartScaleFactor c * hsStartBeta c * r`.
* `hs_cmiv_descent_contradiction`: rules out any blow-up pair inside `B_{5r/4}(0)` below height
  `hsStartBeta c * r` with scale `≤ hsStartScaleFactor c * hsStartBeta c * r`.
* `hs_vertical_near_plane_curvature_estimate`: **unconditional Part 1 of CM IV Theorem 0.2** —
  universal constants `β₁ ∈ (0, 1/20]` and `K₁ ≥ 1` such that every vertical minimal disk in
  `B_{2r}(0) ∩ {x₃ ≥ 0}` satisfies `surfaceCurvatureScale Y p ≤ K₁ / r` at every `p ∈ V` with
  `dist (X p) 0 < (6 / 5) * r` and `Y p 2 ≤ β₁ * r`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.HSStack
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## 1. Universal Half-Space Starting Constants & Height-Modulated Radius -/

/-- Scale-to-height ratio `3 / (2 * c.C * c.δ)` preserved by every conical descent step. -/
def hsStartScaleFactor (c : ThinSlabPart3Constants) : ℝ :=
  3 / (2 * c.C * c.δ)

theorem hsStartScaleFactor_pos (c : ThinSlabPart3Constants) : 0 < hsStartScaleFactor c := by
  unfold hsStartScaleFactor
  have hC : 64 ≤ c.C := c.hC_ge_64
  have hδ : 0 < c.δ := c.hδ_pos
  positivity

/-- Universal initial height ratio `β_start > 0` ensuring all half-space Prop II.1.3,
`Cbar`, and fixed-fraction UTS bounds hold simultaneously across every descent step. -/
def hsStartBeta (c : ThinSlabPart3Constants) : ℝ :=
  let A : ℝ := hsUtsEtaAnc c * hsUtsR2Min c
  let M : ℝ := hsStartScaleFactor c
  let U : ℝ := max 1 (utsPairFactor * c.ε)
  min (min (min (c.β₀ / (2 * (1 + c.C_b * M))) (1 / (32 * c.C_b * c.Cbar * M)))
           (min (A / (2 * Real.exp 1 * part3Muts * M))
                ((c.δ / (384 * U)) ^ 2 * A / (part3Muts * M))))
      (min (min ((c.δ / 64) * A / (15 * Real.exp 1 * part3Muts * M))
                ((c.δ / 64) * A / 3))
           (1 / 10))

theorem hsStartBeta_pos (c : ThinSlabPart3Constants) : 0 < hsStartBeta c := by
  have hA : 0 < hsUtsEtaAnc c * hsUtsR2Min c := mul_pos (hsUtsEtaAnc_pos c) (hsUtsR2Min_pos c)
  have hM : 0 < hsStartScaleFactor c := hsStartScaleFactor_pos c
  have hU : 0 < max (1 : ℝ) (utsPairFactor * c.ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hCbar : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hMuts : 0 < part3Muts := part3Muts_pos
  have hδ : 0 < c.δ := c.hδ_pos
  have hβ₀ : 0 < c.β₀ := c.hβ₀_pos
  unfold hsStartBeta
  refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min (lt_min ?_ ?_) (by norm_num)) <;> positivity

theorem hsStartBeta_le_tenth (c : ThinSlabPart3Constants) : hsStartBeta c ≤ 1 / 10 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem hsStartBeta_height_sum (c : ThinSlabPart3Constants) :
    (1 + c.C_b * hsStartScaleFactor c) * hsStartBeta c ≤ c.β₀ := by
  have hM : 0 < hsStartScaleFactor c := hsStartScaleFactor_pos c
  have hCb : 32 ≤ c.C_b := c.hCb
  have hpos : 0 < 1 + c.C_b * hsStartScaleFactor c := by positivity
  have h1 : hsStartBeta c ≤ c.β₀ / (2 * (1 + c.C_b * hsStartScaleFactor c)) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + c.C_b * hsStartScaleFactor c))).mp h1
  linarith only [h2, c.hβ₀_pos]

theorem hsStartBeta_le_half_β₀ (c : ThinSlabPart3Constants) : hsStartBeta c ≤ c.β₀ / 2 := by
  have hM : 0 < hsStartScaleFactor c := hsStartScaleFactor_pos c
  have hCb : 32 ≤ c.C_b := c.hCb
  have hge1 : 1 ≤ 1 + c.C_b * hsStartScaleFactor c := by nlinarith only [hM, hCb]
  have h1 : hsStartBeta c ≤ c.β₀ / (2 * (1 + c.C_b * hsStartScaleFactor c)) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : c.β₀ / (2 * (1 + c.C_b * hsStartScaleFactor c)) ≤ c.β₀ / 2 :=
    div_le_div_of_nonneg_left c.hβ₀_pos.le (by norm_num) (by linarith only [hge1])
  exact h1.trans h2

theorem hsStartBeta_Cbar_Cb (c : ThinSlabPart3Constants) :
    c.C_b * (hsStartScaleFactor c * hsStartBeta c) ≤ (1 / 32) / c.Cbar := by
  have hM : 0 < hsStartScaleFactor c := hsStartScaleFactor_pos c
  have hCb : 32 ≤ c.C_b := c.hCb
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hCbar : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have h1 : hsStartBeta c ≤ 1 / (32 * c.C_b * c.Cbar * hsStartScaleFactor c) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h2 := (le_div_iff₀ (by positivity : 0 < 32 * c.C_b * c.Cbar * hsStartScaleFactor c)).mp h1
  rw [le_div_iff₀ hCbar]
  linarith only [h2, show c.C_b * (hsStartScaleFactor c * hsStartBeta c) * c.Cbar =
    (1 / 32) * (hsStartBeta c * (32 * c.C_b * c.Cbar * hsStartScaleFactor c)) by ring]

theorem hsStartBeta_uts_bounds (c : ThinSlabPart3Constants) {r s₀ y2 : ℝ}
    (hr : 0 < r) (_hs₀ : 0 < s₀) (_hy2_nn : 0 ≤ y2)
    (hy2_le : y2 ≤ hsStartBeta c * r)
    (hs₀_le : s₀ ≤ hsStartScaleFactor c * hsStartBeta c * r) :
    2 * Real.exp 1 * part3Muts * s₀ ≤ hsUtsEtaAnc c * hsUtsR2Min c * r ∧
    6 * (utsPairFactor * c.ε) *
      Real.sqrt (part3Muts * s₀ / (hsUtsEtaAnc c * hsUtsR2Min c * r)) ≤ c.δ / 64 ∧
    15 * (Real.exp 1 * part3Muts * s₀) / (hsUtsEtaAnc c * hsUtsR2Min c * r) ≤ c.δ / 64 ∧
    3 * y2 / (hsUtsEtaAnc c * hsUtsR2Min c * r) ≤ c.δ / 64 := by
  set A : ℝ := hsUtsEtaAnc c * hsUtsR2Min c
  set M : ℝ := hsStartScaleFactor c
  set U : ℝ := max 1 (utsPairFactor * c.ε)
  have hA : 0 < A := mul_pos (hsUtsEtaAnc_pos c) (hsUtsR2Min_pos c)
  have hM : 0 < M := hsStartScaleFactor_pos c
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMuts : 0 < part3Muts := part3Muts_pos
  have hδ : 0 < c.δ := c.hδ_pos
  have hCU_nn : 0 ≤ utsPairFactor * c.ε := by have := utsPairFactor_pos; have := c.hε_pos; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : hsStartBeta c ≤ A / (2 * Real.exp 1 * part3Muts * M) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1 * part3Muts * M)).mp h1
    have h3 : 2 * Real.exp 1 * part3Muts * s₀ ≤ 2 * Real.exp 1 * part3Muts * (M * hsStartBeta c * r) :=
      mul_le_mul_of_nonneg_left hs₀_le (by positivity)
    have h4 : 2 * Real.exp 1 * part3Muts * (M * hsStartBeta c * r) =
        (hsStartBeta c * (2 * Real.exp 1 * part3Muts * M)) * r := by ring
    nlinarith only [h2, h3, h4, hr]
  · have h1 : hsStartBeta c ≤ (c.δ / (384 * U)) ^ 2 * A / (part3Muts * M) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < part3Muts * M)).mp h1
    have hrat : part3Muts * s₀ / (A * r) ≤ (c.δ / (384 * U)) ^ 2 := by
      rw [div_le_iff₀ (mul_pos hA hr)]
      have h3 : part3Muts * s₀ ≤ part3Muts * (M * hsStartBeta c * r) :=
        mul_le_mul_of_nonneg_left hs₀_le hMuts.le
      have h4 : part3Muts * (M * hsStartBeta c * r) = (hsStartBeta c * (part3Muts * M)) * r := by ring
      nlinarith only [h2, h3, h4, hr]
    have hrt : Real.sqrt (part3Muts * s₀ / (A * r)) ≤ c.δ / (384 * U) :=
      (Real.sqrt_le_sqrt hrat).trans_eq (Real.sqrt_sq (by positivity))
    calc 6 * (utsPairFactor * c.ε) * Real.sqrt (part3Muts * s₀ / (A * r))
        ≤ 6 * (utsPairFactor * c.ε) * (c.δ / (384 * U)) := mul_le_mul_of_nonneg_left hrt (by positivity)
      _ ≤ 6 * U * (c.δ / (384 * U)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)
      _ = c.δ / 64 := by field_simp [hU.ne']; ring
  · have h1 : hsStartBeta c ≤ (c.δ / 64) * A / (15 * Real.exp 1 * part3Muts * M) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 15 * Real.exp 1 * part3Muts * M)).mp h1
    rw [div_le_iff₀ (mul_pos hA hr)]
    have h3 : 15 * (Real.exp 1 * part3Muts * s₀) ≤ 15 * (Real.exp 1 * part3Muts * (M * hsStartBeta c * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₀_le (by positivity)) (by norm_num)
    have h4 : 15 * (Real.exp 1 * part3Muts * (M * hsStartBeta c * r)) =
        (hsStartBeta c * (15 * Real.exp 1 * part3Muts * M)) * r := by ring
    nlinarith only [h2, h3, h4, hr]
  · have h1 : hsStartBeta c ≤ (c.δ / 64) * A / 3 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 : 3 * hsStartBeta c ≤ (c.δ / 64) * A := by linarith only [h1]
    rw [div_le_iff₀ (mul_pos hA hr)]
    nlinarith only [h2, hy2_le, hr]

/-- Height-modulated local radius `R_loc(y) ∈ [r / 8, r / 4]` for half-space `HSCMIVPair`. -/
def hsPropIII22RLoc (c : ThinSlabPart3Constants) {M : Type} (Y : M → Fin 3 → ℝ) (r : ℝ)
    (y : M) : ℝ :=
  r / 8 + (24 * c.C₂ / c.δ) * Y y 2

private theorem hsPropIII22RLoc_bounds {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2) {y : M} (hyV : y ∈ V) (hy_le : Y y 2 ≤ c.β₀ * r) :
    r / 8 ≤ hsPropIII22RLoc c Y r y ∧ hsPropIII22RLoc c Y r y ≤ r / 4 := by
  have hy0 : 0 ≤ Y y 2 := hHS y (subset_closure hyV)
  have hC₂ : 0 < c.C₂ := by linarith only [c.hC₂]
  have hδ : 0 < c.δ := c.hδ_pos
  have hr : 0 < r := d.r_pos
  unfold hsPropIII22RLoc
  constructor
  · have hnn : 0 ≤ (24 * c.C₂ / c.δ) * Y y 2 := mul_nonneg (div_nonneg (by positivity) hδ.le) hy0
    linarith only [hnn]
  · have h1 : (24 * c.C₂ / c.δ) * Y y 2 ≤ (24 * c.C₂ / c.δ) * (c.β₀ * r) :=
      mul_le_mul_of_nonneg_left hy_le (div_nonneg (by positivity) hδ.le)
    have h2 : (24 * c.C₂ / c.δ) * (c.β₀ * r) ≤ r / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      have h3 := mul_le_mul_of_nonneg_right c.hβ₀_propIII22_Rloc hr.le
      have hpos : 0 < c.C₂ * c.β₀ * r := by have := c.hβ₀_pos; positivity
      linarith only [h3, hpos, show 24 * c.C₂ * (c.β₀ * r) = (1 / 16) * (384 * c.C₂ * c.β₀ * r) by ring]
    linarith only [h1, h2]

private theorem hsPropIII22RLoc_beta {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2) {y : M} (hyV : y ∈ V) (hy_le : Y y 2 ≤ c.β₀ * r) :
    Y y 2 ≤ c.β_II13 * hsPropIII22RLoc c Y r y := by
  have hlo := (hsPropIII22RLoc_bounds c d hHS hyV hy_le).1
  have h1 : c.β₀ * r ≤ (c.β_II13 / 16) * r :=
    mul_le_mul_of_nonneg_right (by linarith only [c.hβ₀_II13]) d.r_pos.le
  have h2 : (c.β_II13 / 16) * r ≤ c.β_II13 * hsPropIII22RLoc c Y r y := by
    nlinarith only [hlo, c.hβ_II13, d.r_pos]
  exact hy_le.trans (h1.trans h2)

/-! ## 2. Half-Space Inductive CM IV Pair & Proposition III.2.2 -/

/-- Inductive half-space CM IV Proposition III.2.2 blow-up pair `(y, s)`. -/
structure HSCMIVPair {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (y : M) (s : ℝ) : Prop where
  pair : ThinSlabPairIII11 d c.C₁ c.R₁ y s
  hy_h : Y y 2 ≤ hsStartBeta c * r
  hs_le : s ≤ hsStartScaleFactor c * hsStartBeta c * r
  hκ_local :
    ∀ (hR_pos : 0 < hsPropIII22RLoc c Y r y)
      (hy_in : dist (coordinateToEuclidean (Y y)) 0 + hsPropIII22RLoc c Y r y < 2 * r)
      (hscale_C₀ : 8 * c.C₂ * c.C₀ * s < hsPropIII22RLoc c Y r y)
      (hβ : Y y 2 ≤ c.β_II13 * hsPropIII22RLoc c Y r y)
      (g : ThinSlabPairGraph d y s (hsPropIII22RLoc c Y r y) part3N c.ε c.C₂ c.C₃),
      ∀ q ∈ (oh_of (pair.mono c.hR₁) hR_pos hy_in hscale_C₀ hβ g).SigmaMinus,
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ c.C * s →
        surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y y

/-- **Half-Space CM IV Proposition III.2.2 (Conical Descent Step)**:
from any `HSCMIVPair` `(y₀, s₀)` inside `B̄_{13 r / 8}(0)`, produces a next `HSCMIVPair` `(y, t)`
satisfying `(c.δ / 3) * dist (X y) (X y₀) ≤ Y y₀ 2 - Y y 2` and `(c.C / 2) * s₀ ≤ dist (X y) (X y₀)`. -/
theorem hs_prop_III22 {M : Type} [TopologicalSpace M] [T2Space M]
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
      (_hy_h' : Y y 2 ≤ c.β_II13 * R_loc')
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
    {y₀ : M} {s₀ : ℝ} (cm₀ : HSCMIVPair c d oh_of y₀ s₀)
    (hy₀_in : dist (coordinateToEuclidean (Y y₀)) 0 ≤ 13 * r / 8) :
    ∃ (y : M) (t : ℝ),
      HSCMIVPair c d oh_of y t ∧
      (c.δ / 3) * dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) ≤
        Y y₀ 2 - Y y 2 ∧
      (c.C / 2) * s₀ ≤ dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀)) := by
  have hr : 0 < r := d.r_pos
  have hs₀ : 0 < s₀ := cm₀.pair.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₀ : 1 ≤ c.C₀ := c.hC₀
  have hR₁ : 8 ≤ c.R₁ := c.hR₁
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hCb : 32 ≤ c.C_b := c.hCb
  have hN1 : 1 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hNS10 : 10 < part3SepSheets := part3SepSheets_gt_ten
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hy₀_β₀ : Y y₀ 2 ≤ c.β₀ * r :=
    cm₀.hy_h.trans (mul_le_mul_of_nonneg_right ((hsStartBeta_le_half_β₀ c).trans (by linarith only [c.hβ₀_pos])) hr.le)
  have hy₀_sum : Y y₀ 2 + c.C_b * s₀ ≤ c.β₀ * r := by
    have h1 : c.C_b * s₀ ≤ c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) :=
      mul_le_mul_of_nonneg_left cm₀.hs_le (by linarith only [hCb])
    have h2 : Y y₀ 2 + c.C_b * s₀ ≤ (1 + c.C_b * hsStartScaleFactor c) * hsStartBeta c * r := by
      linarith only [cm₀.hy_h, h1, show (1 + c.C_b * hsStartScaleFactor c) * hsStartBeta c * r =
        hsStartBeta c * r + c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) by ring]
    exact h2.trans (mul_le_mul_of_nonneg_right (hsStartBeta_height_sum c) hr.le)
  set R_loc₀ : ℝ := hsPropIII22RLoc c Y r y₀
  obtain ⟨hR₀_lo, hR₀_hi⟩ := hsPropIII22RLoc_bounds c d hHS cm₀.pair.memV hy₀_β₀
  have hR₀_pos : 0 < R_loc₀ := by linarith only [hR₀_lo, hr]
  have hβ₀_R : Y y₀ 2 ≤ c.β_II13 * R_loc₀ := hsPropIII22RLoc_beta c d hHS cm₀.pair.memV hy₀_β₀
  have hs₀_Cbar_Cb : c.C_b * s₀ ≤ (R_loc₀ / 4) / c.Cbar := by
    have h1 : c.C_b * s₀ ≤ c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) :=
      mul_le_mul_of_nonneg_left cm₀.hs_le (by linarith only [hCb])
    have h2 : c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) =
        (c.C_b * (hsStartScaleFactor c * hsStartBeta c)) * r := by ring
    have h3 : (c.C_b * (hsStartScaleFactor c * hsStartBeta c)) * r ≤ ((1 / 32) / c.Cbar) * r :=
      mul_le_mul_of_nonneg_right (hsStartBeta_Cbar_Cb c) hr.le
    have h4 : ((1 / 32) / c.Cbar) * r = (r / 32) / c.Cbar := by ring
    have h5 : (r / 32) / c.Cbar ≤ (R_loc₀ / 4) / c.Cbar :=
      div_le_div_of_nonneg_right (by linarith only [hR₀_lo]) hCbar_pos.le
    linarith only [h1, h2, h3, h4, h5]
  have hs₀_Cbar : s₀ ≤ (R_loc₀ / 2) / c.Cbar := by
    have h1 : s₀ ≤ c.C_b * s₀ := by nlinarith only [hCb, hs₀]
    have h2 : (R_loc₀ / 4) / c.Cbar ≤ (R_loc₀ / 2) / c.Cbar :=
      div_le_div_of_nonneg_right (by linarith only [hR₀_pos]) hCbar_pos.le
    exact h1.trans (hs₀_Cbar_Cb.trans h2)
  have hs₀_Cbar_mul : s₀ * c.Cbar ≤ R_loc₀ / 2 := (le_div_iff₀ hCbar_pos).mp hs₀_Cbar
  have hscale₀_C₀ : 8 * c.C₂ * c.C₀ * s₀ < R_loc₀ := by
    have h1 : s₀ * (64 * c.C₂ * c.C₀) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_C₀ hs₀.le
    have h2 : 0 < 8 * c.C₂ * c.C₀ * s₀ := by positivity
    linarith only [h1, h2, hs₀_Cbar_mul, hR₀_pos, show s₀ * (64 * c.C₂ * c.C₀) = 8 * (8 * c.C₂ * c.C₀ * s₀) by ring]
  have hscale₀ : 4 * c.C₂ * s₀ < R_loc₀ := by
    have hpos : 0 < c.C₂ * s₀ := by nlinarith only [hC₂, hs₀]
    have h4 : 4 * c.C₂ * s₀ ≤ 8 * c.C₂ * c.C₀ * s₀ := by
      have : 4 * (c.C₂ * s₀) ≤ 8 * c.C₀ * (c.C₂ * s₀) := by nlinarith only [hpos, hC₀]
      linarith only [this, show 8 * c.C₀ * (c.C₂ * s₀) = 8 * c.C₂ * c.C₀ * s₀ by ring]
    linarith only [h4, hscale₀_C₀]
  have hscale₀_Cb : 4 * c.C_b * c.C₂ * s₀ < R_loc₀ := by
    have h1 : s₀ * (64 * c.C₂ * c.C_b) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_Cb hs₀.le
    have h2 : 0 < 4 * c.C_b * c.C₂ * s₀ := by positivity
    linarith only [h1, h2, hs₀_Cbar_mul, hR₀_pos, show s₀ * (64 * c.C₂ * c.C_b) = 16 * (4 * c.C_b * c.C₂ * s₀) by ring]
  have hy₀_B : dist (coordinateToEuclidean (Y y₀)) 0 + R_loc₀ < 2 * r := by linarith only [hy₀_in, hR₀_hi, hr]
  -- Step 1: Build `g₀`, global horizontal re-graphing `hg₀`, and `oh₀`.
  obtain ⟨g₀⟩ := c.thmII22 M Y V r β d y₀ s₀ R_loc₀ (cm₀.pair.mono hR₁) hR₀_pos hy₀_B hscale₀
  have htilt₀ := htilt_of (cm₀.pair.mono hR₁) hscale₀_C₀ hβ₀_R g₀
  obtain ⟨hg₀⟩ := thin_slab_horizontal_regraph_with_sep c d cm₀.pair.memV hs₀
    (by linarith only [hR₀_lo, hr]) hscale₀ g₀ hs₀_Cbar htilt₀
  set oh₀ := oh_of (cm₀.pair.mono hR₁) hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀
  have hsm_sub_V : oh₀.SigmaMinus ⊆ V :=
    fun q hq => (connectedComponentIn_subset _ _ (oh₀.SigmaMinus_sub_comp hq)).1
  have hκ_cont : Continuous (surfaceCurvatureScale Y) := surfaceCurvatureScale_continuous d.regular d.minimal
  have hX_cont : Continuous (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous
  have hdist0_cont : Continuous (fun q : M => dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀))) :=
    hX_cont.dist continuous_const
  -- Step 2: Invoke `(P★)` at threshold `4 * c.C * c.C₁` and rule out Alt (2) via `cm₀.hκ_local`.
  have hK_hi_nonempty : ∃ z ∈ closure oh₀.SigmaMinus,
      dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) ≤ c.C_b * s₀ / 2 ∧
      4 * c.C * c.C₁ ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) *
        surfaceCurvatureScale Y z := by
    rcases c.pStar_Cb M Y V r β d y₀ s₀ R_loc₀ cm₀.pair hR₀_pos hy₀_B hscale₀_Cb g₀ oh₀ with
      ⟨z, hz_sm, hz_comp, -, hz_curv⟩ | ⟨z, hz_sm, -, hz_le8, -, -, hz_curv⟩
    · have hz_dist : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) < c.C_b * s₀ / 2 :=
        mem_ball.mp (connectedComponentIn_subset _ _ hz_comp).2
      exact ⟨z, subset_closure hz_sm, hz_dist.le, hz_curv⟩
    · exfalso
      have h8_le_C : 8 * s₀ ≤ c.C * s₀ := by nlinarith only [hC64, hs₀]
      have hκz : surfaceCurvatureScale Y z ≤ 2 * surfaceCurvatureScale Y y₀ :=
        cm₀.hκ_local hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀ z hz_sm (hz_le8.trans h8_le_C)
      rw [cm₀.pair.scale_eq] at hκz
      have hmul : (8 * s₀) * surfaceCurvatureScale Y z ≤ 16 * c.C₁ := by
        have h1 := mul_le_mul_of_nonneg_left hκz (by positivity : 0 ≤ 8 * s₀)
        have h2 : (8 * s₀) * (2 * (c.C₁ / s₀)) = 16 * c.C₁ := by field_simp [hs₀.ne']; ring
        linarith only [h1, h2]
      nlinarith only [hz_curv, hmul, hC64, hC₁]
  -- Step 3: Minimize `dist (X ·) (X y₀)` over compact `K_hi`.
  let K_hi : Set M := {q ∈ closure oh₀.SigmaMinus |
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ c.C_b * s₀ / 2 ∧
    4 * c.C * c.C₁ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) *
      surfaceCurvatureScale Y q}
  have hK_hi_closed : IsClosed K_hi :=
    isClosed_closure.inter
      ((isClosed_le hdist0_cont continuous_const).inter
        (isClosed_le continuous_const (hdist0_cont.mul hκ_cont)))
  have hK_hi_compact : IsCompact K_hi :=
    d.isCompact_closure.of_isClosed_subset hK_hi_closed (fun q hq => closure_mono hsm_sub_V hq.1)
  obtain ⟨x₀, hx₀_K, hx₀_min⟩ := hK_hi_compact.exists_isMinOn hK_hi_nonempty hdist0_cont.continuousOn
  set R_min : ℝ := dist (coordinateToEuclidean (Y x₀)) (coordinateToEuclidean (Y y₀))
  have hRmin_hi : R_min ≤ c.C_b * s₀ / 2 := hx₀_K.2.1
  have hRmin_curv : 4 * c.C * c.C₁ ≤ R_min * surfaceCurvatureScale Y x₀ := hx₀_K.2.2
  have h8Rmin_lt : 8 * R_min < R_loc₀ / (4 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]
    have hexp : 1 ≤ Real.exp (part3SepSheets + 2) := Real.one_le_exp (by linarith only [hNS10])
    have h1 : 16 * c.C₂ * c.C_b < 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by
      have ha : 0 < c.C₂ * c.C_b := by positivity
      have hb : 16 * (c.C₂ * c.C_b) < 256 * Real.exp (part3SepSheets + 2) * (c.C₂ * c.C_b) := by
        nlinarith only [ha, hexp]
      linarith only [hb]
    have h2 : s₀ * (16 * c.C₂ * c.C_b) < s₀ * c.Cbar :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 c.hCbar_ge_sepDom) hs₀
    have h3 : 8 * R_min * (4 * c.C₂) ≤ s₀ * (16 * c.C₂ * c.C_b) := by
      have h4 : 8 * R_min ≤ 4 * c.C_b * s₀ := by linarith only [hRmin_hi]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 4 * c.C₂)
      linarith only [h5, show 4 * c.C_b * s₀ * (4 * c.C₂) = s₀ * (16 * c.C₂ * c.C_b) by ring]
    linarith only [h2, h3, hs₀_Cbar_mul, hR₀_pos]
  have hR0_45 : R_loc₀ / (4 * c.C₂) = (5 / 4) * (R_loc₀ / (5 * c.C₂)) := by ring
  -- Step 4: `x₀ ∈ oh₀.SigmaMinus`, `c.C * s₀ < R_min`, and `hκ_min`.
  have hx₀_sm : x₀ ∈ oh₀.SigmaMinus := by
    by_contra hnot
    have hx₀_fr : x₀ ∈ frontier oh₀.SigmaMinus := ⟨hx₀_K.1, by rwa [oh₀.open_SigmaMinus.interior_eq]⟩
    have hRmin_lt5 : R_min < R_loc₀ / (5 * c.C₂) := by
      linarith only [h8Rmin_lt, hR0_45, dist_nonneg (x := coordinateToEuclidean (Y x₀)) (y := coordinateToEuclidean (Y y₀))]
    rcases oh₀.frontier_sub x₀ hx₀_fr hRmin_lt5 with hx₀_Ehat | hRmin_le4
    · by_cases hRmin_gt2 : 2 * s₀ < R_min
      · have hbd := thin_slab_Ehat_curvature_bound g₀ oh₀ hN1 hs₀ (by linarith only [hC₂]) hscale₀
          c.hε_pos.le c.hε_le_1000 (c.hε_height_budget.trans (by norm_num)) hx₀_Ehat hRmin_gt2 hRmin_lt5
        nlinarith only [hbd, hRmin_curv, hC64, hC₁]
      · push Not at hRmin_gt2
        have hκx₀_hi : 2 * surfaceCurvatureScale Y y₀ < surfaceCurvatureScale Y x₀ := by
          rw [cm₀.pair.scale_eq]
          have h1 : 4 * c.C * c.C₁ ≤ (2 * s₀) * surfaceCurvatureScale Y x₀ :=
            hRmin_curv.trans (mul_le_mul_of_nonneg_right hRmin_gt2 (surfaceCurvatureScale_nonnegative Y x₀))
          have h2 : 2 * (c.C₁ / s₀) * (2 * s₀) = 4 * c.C₁ := by field_simp [hs₀.ne']; ring
          have h3 : 2 * (c.C₁ / s₀) * (2 * s₀) < surfaceCurvatureScale Y x₀ * (2 * s₀) := by
            nlinarith only [h1, h2, hC64, hC₁]
          exact lt_of_mul_lt_mul_right h3 (by positivity)
        let U_hi : Set M := {q : M |
          dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < c.C * s₀ ∧
          2 * surfaceCurvatureScale Y y₀ < surfaceCurvatureScale Y q}
        have hU_open : IsOpen U_hi :=
          (isOpen_lt hdist0_cont continuous_const).inter (isOpen_lt continuous_const hκ_cont)
        have hx₀_U : x₀ ∈ U_hi := ⟨by nlinarith only [hRmin_gt2, hC64, hs₀], hκx₀_hi⟩
        obtain ⟨q, hqU, hq_sm⟩ := mem_closure_iff.mp hx₀_K.1 U_hi hU_open hx₀_U
        have hκq := cm₀.hκ_local hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀ q hq_sm hqU.1.le
        linarith only [hqU.2, hκq]
    · have hκx₀_hi : 2 * surfaceCurvatureScale Y y₀ < surfaceCurvatureScale Y x₀ := by
        rw [cm₀.pair.scale_eq]
        have h1 : 4 * c.C * c.C₁ ≤ (4 * s₀) * surfaceCurvatureScale Y x₀ :=
          hRmin_curv.trans (mul_le_mul_of_nonneg_right hRmin_le4 (surfaceCurvatureScale_nonnegative Y x₀))
        have h2 : 2 * (c.C₁ / s₀) * (4 * s₀) = 8 * c.C₁ := by field_simp [hs₀.ne']; ring
        have h3 : 2 * (c.C₁ / s₀) * (4 * s₀) < surfaceCurvatureScale Y x₀ * (4 * s₀) := by
          nlinarith only [h1, h2, hC64, hC₁]
        exact lt_of_mul_lt_mul_right h3 (by positivity)
      let U_hi : Set M := {q : M |
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < c.C * s₀ ∧
        2 * surfaceCurvatureScale Y y₀ < surfaceCurvatureScale Y q}
      have hU_open : IsOpen U_hi :=
        (isOpen_lt hdist0_cont continuous_const).inter (isOpen_lt continuous_const hκ_cont)
      have hx₀_U : x₀ ∈ U_hi := ⟨by nlinarith only [hRmin_le4, hC64, hs₀], hκx₀_hi⟩
      obtain ⟨q, hqU, hq_sm⟩ := mem_closure_iff.mp hx₀_K.1 U_hi hU_open hx₀_U
      have hκq := cm₀.hκ_local hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀ q hq_sm hqU.1.le
      linarith only [hqU.2, hκq]
  have hRmin_lo : c.C * s₀ < R_min := by
    by_contra hle
    push Not at hle
    have hκx₀ := cm₀.hκ_local hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀ x₀ hx₀_sm hle
    rw [cm₀.pair.scale_eq] at hκx₀
    have hmul : R_min * surfaceCurvatureScale Y x₀ ≤ 2 * c.C * c.C₁ := by
      have h1 : R_min * surfaceCurvatureScale Y x₀ ≤ (c.C * s₀) * (2 * (c.C₁ / s₀)) :=
        mul_le_mul hle hκx₀ (surfaceCurvatureScale_nonnegative Y x₀) (by positivity)
      have h2 : (c.C * s₀) * (2 * (c.C₁ / s₀)) = 2 * c.C * c.C₁ := by field_simp [hs₀.ne']
      linarith only [h1, h2]
    nlinarith only [hRmin_curv, hmul, hC64, hC₁]
  have hRmin_pos : 0 < R_min := lt_trans (by nlinarith only [hC64, hs₀]) hRmin_lo
  have hκ_min : ∀ q ∈ oh₀.SigmaMinus,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < R_min →
      surfaceCurvatureScale Y q ≤ 4 * c.C₁ / s₀ := by
    intro q hq_sm hqd
    by_cases hnear : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ c.C * s₀
    · have h1 := cm₀.hκ_local hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀ q hq_sm hnear
      rw [cm₀.pair.scale_eq] at h1
      have hpos : 0 < c.C₁ / s₀ := div_pos (by linarith only [hC₁]) hs₀
      linarith only [h1, hpos, show 4 * c.C₁ / s₀ = 4 * (c.C₁ / s₀) by ring]
    · push Not at hnear
      have hnotK : q ∉ K_hi := fun hqK => not_lt_of_ge (hx₀_min hqK) hqd
      have hlt : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) *
          surfaceCurvatureScale Y q < 4 * c.C * c.C₁ := by
        by_contra hge; push Not at hge
        exact hnotK ⟨subset_closure hq_sm, hqd.le.trans hRmin_hi, hge⟩
      have hmul : (c.C * s₀) * surfaceCurvatureScale Y q ≤
          dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) * surfaceCurvatureScale Y q :=
        mul_le_mul_of_nonneg_right hnear.le (surfaceCurvatureScale_nonnegative Y q)
      have hlt2 : (c.C * s₀) * surfaceCurvatureScale Y q < (c.C * s₀) * (4 * c.C₁ / s₀) := by
        have hcancel : (c.C * s₀) * (4 * c.C₁ / s₀) = 4 * c.C * c.C₁ := by field_simp [hs₀.ne']
        linarith only [hmul, hlt, hcancel]
      exact (lt_of_mul_lt_mul_left hlt2 (by positivity)).le
  -- Step 5: Extrinsic point selection on `K_pick := closure oh₀.SigmaMinus ∩ X⁻¹(B̄_{R_min / 2}(X x₀))`.
  have hdistx₀_cont : Continuous (fun q : M => dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x₀))) :=
    hX_cont.dist continuous_const
  let K_pick : Set M := {q ∈ closure oh₀.SigmaMinus |
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x₀)) ≤ R_min / 2}
  have hK_pick_closed : IsClosed K_pick :=
    isClosed_closure.inter (isClosed_le hdistx₀_cont continuous_const)
  have hK_pick_compact : IsCompact K_pick :=
    d.isCompact_closure.of_isClosed_subset hK_pick_closed (fun q hq => closure_mono hsm_sub_V hq.1)
  have hK_pick_nonempty : K_pick.Nonempty := ⟨x₀, hx₀_K.1, by rw [dist_self]; positivity⟩
  let w_obj : M → ℝ := fun q =>
    (R_min / 2 - dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x₀))) *
      surfaceCurvatureScale Y q
  have hw_cont : Continuous w_obj := (continuous_const.sub hdistx₀_cont).mul hκ_cont
  obtain ⟨y, hy_pick, hy_max⟩ := hK_pick_compact.exists_isMaxOn hK_pick_nonempty hw_cont.continuousOn
  have hy_dx₀ : dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y x₀)) ≤ R_min / 2 := hy_pick.2
  set d_slack : ℝ := R_min / 2 - dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y x₀))
  have hd_slack_ge0 : 0 ≤ d_slack := sub_nonneg.mpr hy_dx₀
  have hw_lb : 2 * c.C * c.C₁ ≤ d_slack * surfaceCurvatureScale Y y := by
    have hmax := hy_max (show x₀ ∈ K_pick from ⟨hx₀_K.1, by rw [dist_self]; positivity⟩)
    change (R_min / 2 - dist (coordinateToEuclidean (Y x₀)) (coordinateToEuclidean (Y x₀))) *
        surfaceCurvatureScale Y x₀ ≤ d_slack * surfaceCurvatureScale Y y at hmax
    rw [dist_self, sub_zero] at hmax
    linarith only [hmax, hRmin_curv]
  have hd_slack_pos : 0 < d_slack := by
    by_contra h0
    have heq : d_slack = 0 := le_antisymm (not_lt.mp h0) hd_slack_ge0
    rw [heq, zero_mul] at hw_lb
    nlinarith only [hw_lb, hC64, hC₁]
  have hκy_pos : 0 < surfaceCurvatureScale Y y := by
    by_contra h0
    have heq : surfaceCurvatureScale Y y = 0 :=
      le_antisymm (not_lt.mp h0) (surfaceCurvatureScale_nonnegative Y y)
    rw [heq, mul_zero] at hw_lb
    nlinarith only [hw_lb, hC64, hC₁]
  set t : ℝ := c.C₁ / surfaceCurvatureScale Y y
  have ht_pos : 0 < t := div_pos (by linarith only [hC₁]) hκy_pos
  have hκy_eq : surfaceCurvatureScale Y y = c.C₁ / t := by dsimp [t]; field_simp [hκy_pos.ne']
  have hd_slack_le : d_slack ≤ R_min / 2 := by
    dsimp only [d_slack]; linarith only [dist_nonneg (x := coordinateToEuclidean (Y y)) (y := coordinateToEuclidean (Y x₀))]
  have h2Ct_le : 2 * c.C * t ≤ d_slack := by
    have h1 : (2 * c.C * t) * surfaceCurvatureScale Y y ≤ d_slack * surfaceCurvatureScale Y y := by
      have hcancel : (2 * c.C * t) * (c.C₁ / t) = 2 * c.C * c.C₁ := by field_simp [ht_pos.ne']
      rw [← hκy_eq] at hcancel
      linarith only [hw_lb, hcancel]
    exact le_of_mul_le_mul_right h1 hκy_pos
  have ht_hi : 2 * c.C * t ≤ R_min / 2 := h2Ct_le.trans hd_slack_le
  set ρ : ℝ := dist (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
  have hρ_lo : R_min / 2 ≤ ρ := by
    have htri := dist_triangle (coordinateToEuclidean (Y x₀)) (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y y₀))
    rw [dist_comm (coordinateToEuclidean (Y x₀)) (coordinateToEuclidean (Y y))] at htri
    linarith only [htri, hy_dx₀]
  have hρ_hi : ρ ≤ (3 / 2) * R_min := by
    have htri := dist_triangle (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y x₀)) (coordinateToEuclidean (Y y₀))
    linarith only [htri, hy_dx₀]
  have hρ_gt_4s₀ : 4 * s₀ < ρ := by
    have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
    linarith only [h1, hρ_lo, hs₀]
  have hρ_lt_R5 : ρ < R_loc₀ / (5 * c.C₂) := by linarith only [hρ_hi, h8Rmin_lt, hR0_45, hRmin_pos]
  -- Step 6: `y ∉ oh₀.Ehat`, `y ∈ oh₀.SigmaMinus`, `ℬ̄_{ρ / 2}(y) ⊆ oh₀.SigmaMinus`, `ThinSlabPairIII11`.
  have hy_not_Ehat : y ∉ oh₀.Ehat := by
    intro hyE
    have hbd := thin_slab_Ehat_curvature_bound g₀ oh₀ hN1 hs₀ (by linarith only [hC₂]) hscale₀
      c.hε_pos.le c.hε_le_1000 (c.hε_height_budget.trans (by norm_num)) hyE
      (by linarith only [hρ_gt_4s₀, hs₀]) hρ_lt_R5
    have hρ_curv : 2 * c.C * c.C₁ ≤ ρ * surfaceCurvatureScale Y y :=
      hw_lb.trans (mul_le_mul_of_nonneg_right (hd_slack_le.trans hρ_lo) hκy_pos.le)
    nlinarith only [hbd, hρ_curv, hC64, hC₁]
  have hy_sm : y ∈ oh₀.SigmaMinus := by
    by_contra hnot
    have hy_fr : y ∈ frontier oh₀.SigmaMinus := ⟨hy_pick.1, by rwa [oh₀.open_SigmaMinus.interior_eq]⟩
    rcases oh₀.frontier_sub y hy_fr hρ_lt_R5 with hE | hle4
    · exact hy_not_Ehat hE
    · linarith only [hle4, hρ_gt_4s₀]
  have hyV : y ∈ V := hsm_sub_V hy_sm
  have hball_y_sm : thinSlabIntrinsicClosedBall d y (ρ / 2) ⊆ oh₀.SigmaMinus :=
    oh₀.intrinsic_ball_in_SigmaMinus y hy_sm hy_not_Ehat hρ_gt_4s₀
      (by linarith only [hρ_hi, h8Rmin_lt, hR0_45, hRmin_pos])
  have hlocal_pick : ∀ q ∈ closure oh₀.SigmaMinus,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ d_slack / 2 →
      surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y y := by
    intro q hq_cl hqd
    have hq_dx₀ : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x₀)) ≤ R_min / 2 - d_slack / 2 := by
      have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))
        (coordinateToEuclidean (Y x₀))
      dsimp only [d_slack] at hqd ⊢; linarith only [htri, hqd]
    have hq_pick : q ∈ K_pick := ⟨hq_cl, by linarith only [hq_dx₀, hd_slack_pos]⟩
    have hmax := hy_max hq_pick
    change (R_min / 2 - dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y x₀))) *
        surfaceCurvatureScale Y q ≤ d_slack * surfaceCurvatureScale Y y at hmax
    have hlb : (d_slack / 2) * surfaceCurvatureScale Y q ≤ d_slack * surfaceCurvatureScale Y y :=
      (mul_le_mul_of_nonneg_right (by linarith only [hq_dx₀]) (surfaceCurvatureScale_nonnegative Y q)).trans hmax
    have hlb2 : (d_slack / 2) * surfaceCurvatureScale Y q ≤ (d_slack / 2) * (2 * surfaceCurvatureScale Y y) := by
      linarith only [hlb]
    exact le_of_mul_le_mul_left hlb2 (by linarith only [hd_slack_pos])
  have pair_y : ThinSlabPairIII11 d c.C₁ c.R₁ y t :=
    { memV := hyV
      s_pos := ht_pos
      scale_eq := hκy_eq
      intrinsic_controlled := fun q hq => by
        have hR₁t_le : c.R₁ * t ≤ d_slack / 4 := by
          have h1 : 2 * c.R₁ * t ≤ c.C * t := mul_le_mul_of_nonneg_right c.hC_ge_2R₁ ht_pos.le
          linarith only [h1, h2Ct_le]
        have hq_sm : q ∈ oh₀.SigmaMinus :=
          hball_y_sm (hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hR₁t_le, hd_slack_le, hρ_lo, hd_slack_pos])))
        have hqd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ d_slack / 2 := by
          rw [dist_comm]
          exact (dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq).trans (by linarith only [hR₁t_le, hd_slack_pos])
        exact hlocal_pick q (subset_closure hq_sm) hqd }
  -- Step 7: Apply Node C2 (`HSStack.thin_slab_below_stack_and_cone`) to prove conical descent!
  obtain ⟨hs_anc_lo, hs_uts_s, hs_sin_r, hs_y_r⟩ :=
    hsStartBeta_uts_bounds c hr hs₀ (hHS y₀ (subset_closure cm₀.pair.memV)) cm₀.hy_h cm₀.hs_le
  have hcone : (c.δ / 3) * ρ ≤ Y y₀ 2 - Y y 2 :=
    thin_slab_below_stack_and_cone c d hHS oh_of hnest htilt_of cm₀.pair hR₀_lo hR₀_hi hy₀_in hscale₀ g₀ hg₀
      hscale₀_C₀ hβ₀_R hy₀_sum hs₀_Cbar_Cb hs_anc_lo hs_uts_s hs_sin_r hs_y_r
      hRmin_lo hRmin_hi hκ_min pair_y hy_sm hρ_lo hρ_hi ht_hi hball_y_sm
  -- Step 8: Deduce preserved height `Y y 2 ≤ hsStartBeta c * r` and scale `t ≤ hsStartScaleFactor c * hsStartBeta c * r`!
  have hy_h_next : Y y 2 ≤ hsStartBeta c * r := by
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_lo
    have hpos : 0 < (c.δ / 3) * ρ := mul_pos (by linarith only [c.hδ_pos]) hρ_pos
    linarith only [hcone, hpos, cm₀.hy_h]
  have ht_le_next : t ≤ hsStartScaleFactor c * hsStartBeta c * r := by
    have hy0_nn : 0 ≤ Y y 2 := hHS y (subset_closure hyV)
    have h1 : (c.δ / 3) * (2 * c.C * t) ≤ hsStartBeta c * r := by
      have ha : (c.δ / 3) * (2 * c.C * t) ≤ (c.δ / 3) * ρ :=
        mul_le_mul_of_nonneg_left (ht_hi.trans hρ_lo) (by linarith only [c.hδ_pos])
      linarith only [ha, hcone, hy0_nn, cm₀.hy_h]
    have hCδ_pos : 0 < 2 * c.C * c.δ := by have := c.hδ_pos; positivity
    unfold hsStartScaleFactor
    have h2 : t * (2 * c.C * c.δ) ≤ 3 * (hsStartBeta c * r) := by linarith only [h1]
    have h3 : t ≤ (3 * (hsStartBeta c * r)) / (2 * c.C * c.δ) := (le_div_iff₀ hCδ_pos).mpr h2
    linarith only [h3, show (3 * (hsStartBeta c * r)) / (2 * c.C * c.δ) =
      3 / (2 * c.C * c.δ) * hsStartBeta c * r by ring]
  have hy_β₀ : Y y 2 ≤ c.β₀ * r :=
    hy_h_next.trans (mul_le_mul_of_nonneg_right ((hsStartBeta_le_half_β₀ c).trans (by linarith only [c.hβ₀_pos])) hr.le)
  set R_loc_y : ℝ := hsPropIII22RLoc c Y r y
  obtain ⟨hRy_lo, -⟩ := hsPropIII22RLoc_bounds c d hHS hyV hy_β₀
  have hR_budget : R_loc_y + 4 * c.C₂ * (ρ + s₀) ≤ R_loc₀ := by
    have hdiff : R_loc₀ - R_loc_y = (24 * c.C₂ / c.δ) * (Y y₀ 2 - Y y 2) := by
      dsimp only [R_loc₀, R_loc_y, hsPropIII22RLoc]; ring
    have h1 : (24 * c.C₂ / c.δ) * ((c.δ / 3) * ρ) ≤ (24 * c.C₂ / c.δ) * (Y y₀ 2 - Y y 2) :=
      mul_le_mul_of_nonneg_left hcone (div_nonneg (by positivity) c.hδ_pos.le)
    have h2 : (24 * c.C₂ / c.δ) * ((c.δ / 3) * ρ) = 8 * c.C₂ * ρ := by
      field_simp [c.hδ_pos.ne']; ring
    have h3 : 4 * c.C₂ * (ρ + s₀) ≤ 8 * c.C₂ * ρ := by nlinarith only [hρ_gt_4s₀, hC₂, hs₀]
    linarith only [hdiff, h1, h2, h3]
  have hy₀_β_y : Y y₀ 2 ≤ c.β_II13 * R_loc_y := by
    have h1 : c.β₀ * r ≤ (c.β_II13 / 16) * r :=
      mul_le_mul_of_nonneg_right (by linarith only [c.hβ₀_II13]) hr.le
    have h2 : (c.β_II13 / 16) * r ≤ c.β_II13 * R_loc_y := by nlinarith only [hRy_lo, c.hβ_II13, hr]
    exact hy₀_β₀.trans (h1.trans h2)
  have ht_Cbar_y : t ≤ (R_loc_y / 2) / c.Cbar := by
    have h1 : t ≤ c.C_b * t := by nlinarith only [hCb, ht_pos]
    have h2 : c.C_b * t ≤ c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) :=
      mul_le_mul_of_nonneg_left ht_le_next (by linarith only [hCb])
    have h3 : c.C_b * (hsStartScaleFactor c * hsStartBeta c * r) =
        (c.C_b * (hsStartScaleFactor c * hsStartBeta c)) * r := by ring
    have h4 : (c.C_b * (hsStartScaleFactor c * hsStartBeta c)) * r ≤ ((1 / 32) / c.Cbar) * r :=
      mul_le_mul_of_nonneg_right (hsStartBeta_Cbar_Cb c) hr.le
    have h5 : ((1 / 32) / c.Cbar) * r = (r / 32) / c.Cbar := by ring
    have h6 : (r / 32) / c.Cbar ≤ (R_loc_y / 2) / c.Cbar :=
      div_le_div_of_nonneg_right (by linarith only [hRy_lo, hr]) hCbar_pos.le
    linarith only [h1, h2, h3, h4, h5, h6]
  have cm_y : HSCMIVPair c d oh_of y t :=
    { pair := pair_y
      hy_h := hy_h_next
      hs_le := ht_le_next
      hκ_local := fun hRy_pos hy_B hscale_y_C₀ hβ_y g_y q hq_sm hqd => by
        have hscale_y : 4 * c.C₂ * t < R_loc_y := by
          have hpos : 0 < c.C₂ * t := by nlinarith only [hC₂, ht_pos]
          have h4 : 4 * c.C₂ * t ≤ 8 * c.C₂ * c.C₀ * t := by
            have : 4 * (c.C₂ * t) ≤ 8 * c.C₀ * (c.C₂ * t) := by nlinarith only [hpos, hC₀]
            linarith only [this, show 8 * c.C₀ * (c.C₂ * t) = 8 * c.C₂ * c.C₀ * t by ring]
          linarith only [h4, hscale_y_C₀]
        have htilt_y := htilt_of (pair_y.mono hR₁) hscale_y_C₀ hβ_y g_y
        obtain ⟨hg_y⟩ := thin_slab_horizontal_regraph_with_sep c d pair_y.memV ht_pos
          (by linarith only [hRy_lo, hr]) hscale_y g_y ht_Cbar_y htilt_y
        have h4t_sub : thinSlabExtrinsicBallComponent Y V y (4 * t) ⊆
            oh₀.SigmaMinus \ (oh₀.E ∪ thinSlabExtrinsicBallComponent Y V y₀ (4 * s₀)) := by
          have hcore_in : dist (coordinateToEuclidean (Y y)) 0 +
              (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * t < 2 * r := by
            have hmul : t * c.Cbar ≤ R_loc_y / 2 := (le_div_iff₀ hCbar_pos).mp hg_y.hs_Cbar
            have h1 : t * (16 * (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1)) ≤ t * c.Cbar :=
              mul_le_mul_of_nonneg_left c.hCbar_ge_core ht_pos.le
            have hcore_pos : 0 < pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1 := by
              have := pstarSurfaceCoreRadius_pos c.C₁; have := cm4HalfStableFactor_gt_288048; positivity
            have h2 : (pstarSurfaceCoreRadius c.C₁ + 16 * cm4HalfStableFactor + 1) * t < R_loc_y := by
              nlinarith only [h1, hmul, hcore_pos, ht_pos, hRy_pos]
            linarith only [hy_B, h2]
          have hca := (pstar_surface_chord_arc_core d (by linarith only [hC₁]) (pair_y.mono c.hR₁_core) hcore_in).1
          intro z hz4
          have hz8 : z ∈ thinSlabExtrinsicBallComponent Y V y (8 * t) := by
            refine connectedComponentIn_mono y ?_ hz4
            intro w ⟨hwV, hwb⟩; exact ⟨hwV, ball_subset_ball (by linarith only [ht_pos]) hwb⟩
          have hR₁t_le : c.R₁ * t ≤ ρ / 2 := by
            have h1 : 2 * c.R₁ * t ≤ c.C * t := mul_le_mul_of_nonneg_right c.hC_ge_2R₁ ht_pos.le
            linarith only [h1, ht_hi, hρ_lo, hRmin_pos]
          have hz_sm : z ∈ oh₀.SigmaMinus :=
            hball_y_sm ((hca z hz8).le.trans (ENNReal.ofReal_le_ofReal
              (by nlinarith only [c.hR₁_core, hR₁t_le, ht_pos])))
          refine ⟨hz_sm, ?_⟩
          rintro (hzE | hz4₀)
          · exact Set.disjoint_left.mp oh₀.disjoint_E_SigmaMinus hzE hz_sm
          · have hd4₀ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y₀)) < 4 * s₀ :=
              mem_ball.mp (connectedComponentIn_subset _ _ hz4₀).2
            have hd4y : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) < 4 * t :=
              mem_ball.mp (connectedComponentIn_subset _ _ hz4).2
            have htri := dist_triangle (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y z))
              (coordinateToEuclidean (Y y₀))
            rw [dist_comm (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y z))] at htri
            have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
            have h2 : 128 * t ≤ 2 * c.C * t := by nlinarith only [hC64, ht_pos]
            linarith only [htri, hd4₀, hd4y, h1, h2, ht_hi, hρ_lo, hs₀, ht_pos]
        have hdich_nest : (4 * s₀ < ρ ∧ 32 * t ≤ ρ) ∨
            (y ∉ thinSlabExtrinsicBallComponent Y V y₀ (8 * s₀) ∧ 32 * t ≤ s₀) := by
          left; refine ⟨hρ_gt_4s₀, ?_⟩
          have h1 : 128 * t ≤ 2 * c.C * t := by nlinarith only [hC64, ht_pos]
          linarith only [h1, ht_hi, hρ_lo, ht_pos]
        have hq_sm0 : q ∈ oh₀.SigmaMinus := by
          rcases hnest (cm₀.pair.mono hR₁) hR₀_pos hy₀_B hscale₀_C₀ hβ₀_R g₀
              (pair_y.mono hR₁) hRy_pos hy_B hscale_y_C₀ hβ_y hy₀_β_y g_y hR_budget hy_sm h4t_sub hdich_nest hq_sm with hsm0 | h4₀
          · exact hsm0
          · exfalso
            have hd4₀ : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < 4 * s₀ :=
              mem_ball.mp (connectedComponentIn_subset _ _ h4₀).2
            have htri := dist_triangle (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y q))
              (coordinateToEuclidean (Y y₀))
            rw [dist_comm (coordinateToEuclidean (Y y)) (coordinateToEuclidean (Y q))] at htri
            have h1 : 64 * s₀ < R_min := lt_of_le_of_lt (by nlinarith only [hC64, hs₀]) hRmin_lo
            linarith only [htri, hd4₀, hqd, h2Ct_le, hd_slack_le, hρ_lo, h1, hs₀]
        exact hlocal_pick q (subset_closure hq_sm0) (hqd.trans (by linarith only [h2Ct_le])) }
  exact ⟨y, t, cm_y, hcone, by linarith only [hRmin_lo, hρ_lo]⟩

/-! ## 3. Conical Descent Contradiction & Half-Space Starting Pair -/

private theorem halfSpacePropII13Beta_le_8000 {C₂ : ℝ} (hC₂ : 0 < C₂) :
    halfSpacePropII13Beta C₂ ≤ 1 / (8000 * C₂) := by
  have h1 : halfSpacePropII13Beta C₂ ≤ halfSpacePropII13TiltMax / (40 * C₂) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 : halfSpacePropII13TiltMax ≤ 1 / 480000 := min_le_left _ _
  have h3 : halfSpacePropII13TiltMax / (40 * C₂) ≤ (1 / 480000) / (40 * C₂) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : (1 / 480000 : ℝ) / (40 * C₂) ≤ 1 / (8000 * C₂) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hC₂]
  exact h1.trans (h3.trans h4)

/-- **Half-Space Conical Descent Contradiction**: no vertical minimal disk in `{x₃ ≥ 0}` admits
a starting blow-up pair `(y₀, s₀)` inside `B_{5r/4}(0)` with `Y y₀ 2 ≤ hsStartBeta c * r`,
`s₀ ≤ hsStartScaleFactor c * hsStartBeta c * r`, and `c.C * s₀ ≤ r / 16`. -/
theorem hs_cmiv_descent_contradiction {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂ : 0 < d₂)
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
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : SurfaceEuclideanSpace) (3 * r₀)) p₁ p₂) →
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
    (c : ThinSlabPart3Constants)
    (hε_40k : c.ε ≤ 1 / 40000)
    (hε_hs : c.ε ≤ halfSpacePropII13Eps0 d₂)
    (hC₂_min : thinSlabPropII13C2Min d₁ ≤ c.C₂)
    (hC₀_hs : halfSpacePropII13C0 ≤ c.C₀)
    (hβ_hs : c.β_II13 ≤ halfSpacePropII13Beta c.C₂)
    (d : ThinSlabVerticalDisk M Y V r β)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y₀ : M} {s₀ : ℝ}
    (startPair : ThinSlabBlowupPair Y V c.C c.C₁ y₀ s₀)
    (hy₀_h : Y y₀ 2 ≤ hsStartBeta c * r)
    (hs₀_le : s₀ ≤ hsStartScaleFactor c * hsStartBeta c * r)
    (startCs : c.C * s₀ ≤ r / 16)
    (startNear : dist (coordinateToEuclidean (Y y₀)) 0 < 5 * r / 4) : False := by
  classical
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₂_pos : 0 < c.C₂ := by linarith only [hC₂]
  have hN24 : 24 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hscale_hs : ∀ {s R_loc : ℝ}, 0 < s → 8 * c.C₂ * c.C₀ * s < R_loc →
      8 * c.C₂ * halfSpacePropII13C0 * s < R_loc := fun {s R_loc} hs hsc =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_hs (by positivity)) hs.le).trans_lt hsc
  have hβ_to_hs : ∀ {q : M} {R_loc : ℝ}, 0 < R_loc → Y q 2 ≤ c.β_II13 * R_loc →
      Y q 2 ≤ halfSpacePropII13Beta c.C₂ * R_loc := fun {q R_loc} hR hle =>
    hle.trans (mul_le_mul_of_nonneg_right hβ_hs hR.le)
  have hβ_to_8000 : ∀ {q : M} {R_loc : ℝ}, 0 < R_loc → Y q 2 ≤ c.β_II13 * R_loc →
      Y q 2 ≤ (1 / (8000 * c.C₂)) * R_loc := fun {q R_loc} hR hle =>
    (hβ_to_hs hR hle).trans (mul_le_mul_of_nonneg_right (halfSpacePropII13Beta_le_8000 hC₂_pos) hR.le)
  let B_of : ∀ {y : M} {s R_loc : ℝ}
      (hp : ThinSlabPairIII11 d c.C₁ 8 y s)
      (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
      (hscale : 8 * c.C₂ * c.C₀ * s < R_loc) (hy_h : Y y 2 ≤ c.β_II13 * R_loc)
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃),
      ThinSlabRegionsBundle d g :=
    fun hp hR hB hscale hy_h g =>
      Classical.choice (halfSpace_propII13_regions hd₁ hd₂ hIII24 hHS hp hR hB hN24
        c.hε_pos c.hε_le_1000 hε_hs c.hε_height_budget hC₂_min
        (hscale_hs hp.s_pos hscale) (hβ_to_hs hR hy_h) g)
  let oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g :=
    fun hp hR hB hscale hy_h g => (B_of hp hR hB hscale hy_h g).oh
  have hnest : ∀ {y : M} {s R_loc : ℝ}
      (hp : ThinSlabPairIII11 d c.C₁ 8 y s)
      (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
      (hscale : 8 * c.C₂ * c.C₀ * s < R_loc) (hy_h : Y y 2 ≤ c.β_II13 * R_loc)
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
      {y' : M} {s' R_loc' : ℝ}
      (hp' : ThinSlabPairIII11 d c.C₁ 8 y' s')
      (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
      (hscale' : 8 * c.C₂ * c.C₀ * s' < R_loc') (hy'_h : Y y' 2 ≤ c.β_II13 * R_loc')
      (_hy_h' : Y y 2 ≤ c.β_II13 * R_loc')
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
        (oh_of hp hR hB hscale hy_h g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    intro y s R_loc hp hR hB hscale hy_h g y' s' R_loc' hp' hR' hB' hscale' hy'_h hy_h' g' hR_nest hy'_sm hCore4' hsep
    exact halfSpace_propII13_nesting hHS hp hp' hN24 c.hε_pos hε_40k c.hε_height_budget hC₁ hC₂
      (hscale_hs hp.s_pos hscale) (hscale_hs hp'.s_pos hscale')
      (hβ_to_8000 hR hy_h) (hβ_to_8000 hR' hy_h') (hβ_to_8000 hR' hy'_h)
      (B_of hp hR hB hscale hy_h g) (B_of hp' hR' hB' hscale' hy'_h g')
      hR_nest hy'_sm hCore4' hsep
  have htilt_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      8 * c.C₂ * c.C₀ * s < R_loc →
      Y y 2 ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000 := by
    intro y s R_loc hp hscale hy_h g
    have hR_pos : 0 < R_loc := lt_trans (by have := hp.s_pos; have := c.hC₀; positivity) hscale
    exact (halfSpace_frame_almost_vertical d hHS hp hN24 c.hε_pos hε_40k c.hε_height_budget hC₂
      (hscale_hs hp.s_pos hscale) (hβ_to_8000 hR_pos hy_h) g).trans (by norm_num)
  have hR₁_le_C : c.R₁ ≤ c.C := by linarith only [c.hC_ge_2R₁, c.hR₁]
  have hR₁s₀_in : dist (coordinateToEuclidean (Y y₀)) 0 + c.R₁ * s₀ < 2 * r := by
    have h1 : c.R₁ * s₀ ≤ c.C * s₀ := mul_le_mul_of_nonneg_right hR₁_le_C startPair.s_pos.le
    linarith only [startNear, h1, startCs, d.r_pos]
  have startPairIII : ThinSlabPairIII11 d c.C₁ c.R₁ y₀ s₀ :=
    startPair.toPairIII11 d (by linarith only [c.hR₁]) hR₁_le_C hR₁s₀_in
  have startCM : HSCMIVPair c d oh_of y₀ s₀ :=
    { pair := startPairIII
      hy_h := hy₀_h
      hs_le := hs₀_le
      hκ_local := fun hR_pos hy_B hscale_C₀ hβ g q hq hqd =>
        startPair.controlled q
          ((connectedComponentIn_subset _ _ ((oh_of (startPairIII.mono c.hR₁) hR_pos hy_B hscale_C₀ hβ g).SigmaMinus_sub_comp hq)).1) hqd }
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  let State := { st : M × ℝ //
    HSCMIVPair c d oh_of st.1 st.2 ∧
    (c.δ / 3) * dist (X st.1) (X y₀) ≤ Y y₀ 2 - Y st.1 2 }
  have inside138 : ∀ st : State, dist (X st.1.1) 0 ≤ 13 * r / 8 := by
    intro st
    have h0_le : Y y₀ 2 ≤ c.β₀ * r :=
      hy₀_h.trans (mul_le_mul_of_nonneg_right ((hsStartBeta_le_half_β₀ c).trans (by linarith only [c.hβ₀_pos])) d.r_pos.le)
    have hn_nn : 0 ≤ Y st.1.1 2 := hHS st.1.1 (subset_closure st.2.1.pair.memV)
    have hdrop : Y y₀ 2 - Y st.1.1 2 ≤ 2 * c.β₀ * r := by nlinarith only [h0_le, hn_nn, c.hβ₀_pos, d.r_pos]
    have htrav : (c.δ / 3) * dist (X st.1.1) (X y₀) ≤ 2 * c.β₀ * r := st.2.2.trans hdrop
    have hdist0 : dist (X st.1.1) (X y₀) ≤ r / 4 := by
      have h1 : (c.δ / 3) * dist (X st.1.1) (X y₀) ≤ (c.δ / 3) * (r / 4) := by
        have h2 : 2 * c.β₀ * r ≤ (c.δ / 3) * (r / 4) := by
          nlinarith only [c.hβ₀_le_δ48, c.hδ_pos, d.r_pos]
        linarith only [htrav, h2]
      exact le_of_mul_le_mul_left h1 (by linarith only [c.hδ_pos])
    have htri := dist_triangle (X st.1.1) (X y₀) 0
    change dist (X y₀) 0 < 5 * r / 4 at startNear
    linarith only [htri, hdist0, startNear, d.r_pos]
  have nextState : ∀ st : State, ∃ st' : State,
      (c.δ / 3) * dist (X st'.1.1) (X st.1.1) ≤ Y st.1.1 2 - Y st'.1.1 2 ∧
      (c.C / 2) * st.1.2 ≤ dist (X st'.1.1) (X st.1.1) := by
    intro st
    obtain ⟨y', s', cm', desc', sep'⟩ := hs_prop_III22 c d hHS oh_of hnest htilt_of st.2.1 (inside138 st)
    have hcum : (c.δ / 3) * dist (X y') (X y₀) ≤ Y y₀ 2 - Y y' 2 := by
      have htri := dist_triangle (X y') (X st.1.1) (X y₀)
      have hmul := mul_le_mul_of_nonneg_left htri (by linarith only [c.hδ_pos] : 0 ≤ c.δ / 3)
      change (c.δ / 3) * dist (X y') (X st.1.1) ≤ Y st.1.1 2 - Y y' 2 at desc'
      linarith only [hmul, st.2.2, desc']
    exact ⟨⟨(y', s'), cm', hcum⟩, desc', sep'⟩
  choose advance advance_desc advance_sep using nextState
  let init : State := ⟨(y₀, s₀), startCM, by simp⟩
  let seq : ℕ → State := fun n => Nat.rec init (fun _ st => advance st) n
  let p : ℕ → closure V := fun n => ⟨(seq n).1.1, subset_closure (seq n).2.1.pair.memV⟩
  let h : ℕ → ℝ := fun n => Y (p n).1 2
  let Xcl : closure V → SurfaceEuclideanSpace := fun q => X q.1
  have hXemb : IsClosedEmbedding X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
      d.closedEmbedding
  have hproper : IsProperMap Xcl :=
    (hXemb.comp isClosed_closure.isClosedEmbedding_subtypeVal).isProperMap
  have hκcont : Continuous (fun q : closure V => surfaceCurvatureScale Y q.1) :=
    (surfaceCurvatureScale_continuous d.regular d.minimal).comp continuous_subtype_val
  refine proper_curvature_conical_descent_impossible hproper hκcont p h
    (δ := c.δ / 3) (c := c.C * c.C₁ / 2) (by linarith only [c.hδ_pos]) (by nlinarith only [hC64, hC₁]) ?_ ?_ ?_
  · intro n
    exact hHS (p n).1 (p n).2
  · intro n
    exact advance_desc (seq n)
  · intro n
    have hsep := advance_sep (seq n)
    have hpair := (seq n).2.1.pair
    change c.C * c.C₁ / 2 ≤
      surfaceCurvatureScale Y (seq n).1.1 * dist (X (seq (n + 1)).1.1) (X (seq n).1.1)
    rw [hpair.scale_eq]
    have hs_pos := hpair.s_pos
    have h1 : (c.C₁ / (seq n).1.2) * ((c.C / 2) * (seq n).1.2) ≤
        (c.C₁ / (seq n).1.2) * dist (X (seq (n + 1)).1.1) (X (seq n).1.1) :=
      mul_le_mul_of_nonneg_left hsep (div_nonneg (by linarith only [hC₁]) hs_pos.le)
    have h2 : (c.C₁ / (seq n).1.2) * ((c.C / 2) * (seq n).1.2) = c.C * c.C₁ / 2 := by
      field_simp [hs_pos.ne']
    linarith only [h1, h2]

/-- Half-space Choi–Schoen starting blow-up pair inside `B_{(β_s / 2) * r}(p)` for any `p ∈ V`
with `dist (X p) 0 < (6 / 5) * r`, `Y p 2 ≤ (β_s / 2) * r`, and `K / r < κ(p)`. -/
private theorem hs_start_pair {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β β_s C C₁ K : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β) {p : M} (hp : p ∈ V)
    (hβ_pos : 0 < β_s) (hβ_le : β_s ≤ 1 / 10)
    (hnear : dist (coordinateToEuclidean (Y p)) 0 < (6 / 5) * r)
    (hheight : Y p 2 ≤ (β_s / 2) * r)
    (hC : 0 < C) (hC₁ : 0 < C₁) (hK : 8 * C * C₁ / β_s ≤ K)
    (hlarge : K / r < surfaceCurvatureScale Y p) :
    ∃ (z : M) (s : ℝ),
      ThinSlabBlowupPair Y V C C₁ z s ∧
      Y z 2 ≤ β_s * r ∧
      dist (coordinateToEuclidean (Y z)) 0 < 5 * r / 4 ∧
      C * s ≤ r / 16 ∧
      s ≤ C₁ * r / K := by
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  have hXemb : IsClosedEmbedding X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
      d.closedEmbedding
  let _ : MetricSpace M := hXemb.isEmbedding.comapMetricSpace X
  have hdist_eq (a b : M) : dist a b = dist (X a) (X b) := rfl
  let R : ℝ := (β_s / 4) * r
  have hR : 0 < R := by dsimp [R]; have := d.r_pos; positivity
  have hsubV : ∀ q ∈ closure V, dist (X q) (X p) ≤ 2 * R → q ∈ V := by
    intro q hq hdist
    apply d.mem_V_of_mem_closure_of_dist_lt hq
    have htri := dist_triangle (X q) (X p) 0
    change dist (X p) 0 < (6 / 5) * r at hnear
    change dist (X q) 0 < 2 * r
    dsimp [R] at hdist
    nlinarith only [htri, hdist, hnear, hβ_le, d.r_pos]
  let p' : closure V := ⟨p, subset_closure hp⟩
  have hball_compact : IsCompact (closedBall p' (2 * R)) := by
    have hpre : closedBall p' (2 * R) = (X ∘ Subtype.val) ⁻¹' closedBall (X p) (2 * R) := by
      ext ⟨q, hq⟩
      simp [p', mem_closedBall, Subtype.dist_eq, hdist_eq]
    rw [hpre]
    have : CompactSpace (closure V) := isCompact_iff_compactSpace.mp d.isCompact_closure
    exact (isClosed_closedBall.preimage (hXemb.continuous.comp continuous_subtype_val)).isCompact
  have hκcont : Continuous (fun q : closure V => surfaceCurvatureScale Y q.1) :=
    (surfaceCurvatureScale_continuous d.regular d.minimal).comp continuous_subtype_val
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hκp_pos : 0 < surfaceCurvatureScale Y p' := lt_trans (div_pos hKpos d.r_pos) hlarge
  obtain ⟨z', ρ, hρpos, hρR, hinside, hscale, hκz_pos, hbound⟩ :=
    compact_ball_linear_point_selection hR hball_compact hκcont.continuousOn hκp_pos
  have hz'in : dist (X z'.1) (X p) ≤ 2 * R := by
    have := hinside (mem_closedBall_self hρpos.le)
    simpa only [mem_closedBall, Subtype.dist_eq, hdist_eq] using this
  have hzV : z'.1 ∈ V := hsubV z'.1 z'.2 hz'in
  set s : ℝ := C₁ / surfaceCurvatureScale Y z'.1 with hs_def
  have hs_pos : 0 < s := div_pos hC₁ hκz_pos
  have hprod : (β_s / 4) * K < ρ * surfaceCurvatureScale Y z'.1 := by
    have h1 : R * (K / r) < R * surfaceCurvatureScale Y p' := mul_lt_mul_of_pos_left hlarge hR
    have h2 : R * (K / r) = (β_s / 4) * K := by dsimp [R]; field_simp [d.r_pos.ne']
    linarith only [h1, h2, hscale]
  have hCs_lt : C * s < ρ / 2 := by
    have h1 : 8 * C * C₁ ≤ β_s * K := by rw [mul_comm β_s K]; exact (div_le_iff₀ hβ_pos).mp hK
    have h2 : C * C₁ < (ρ / 2) * surfaceCurvatureScale Y z'.1 := by linarith only [h1, hprod]
    rw [hs_def, ← mul_div_assoc, div_lt_iff₀ hκz_pos]
    exact h2
  have hCs_le : C * s ≤ r / 16 := by
    dsimp [R] at hρR
    nlinarith only [hCs_lt, hρR, hβ_le, d.r_pos]
  have hs_le : s ≤ C₁ * r / K := by
    have h1 : (β_s / 4) * K < R * surfaceCurvatureScale Y z'.1 :=
      lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_right hρR hκz_pos.le)
    have h2 : K < r * surfaceCurvatureScale Y z'.1 := by
      have h3 : (β_s / 4) * K < (β_s / 4) * (r * surfaceCurvatureScale Y z'.1) := by
        dsimp [R] at h1; linarith only [h1]
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    rw [hs_def, div_le_div_iff₀ hκz_pos hKpos]
    nlinarith only [hC₁, h2]
  have hdist_z0 : dist (X z'.1) 0 < 5 * r / 4 := by
    have htri := dist_triangle (X z'.1) (X p) 0
    change dist (X p) 0 < (6 / 5) * r at hnear
    dsimp [R] at hz'in
    nlinarith only [htri, hz'in, hnear, hβ_le, d.r_pos]
  have hz_height : Y z'.1 2 ≤ β_s * r := by
    have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y z'.1) (Q := Y p)
    change dist (X z'.1) (X p) ^ 2 = _ at hsq
    have hv : Y z'.1 2 - Y p 2 ≤ dist (X z'.1) (X p) := by
      nlinarith only [hsq, sq_nonneg ‖spatialGraphProjection 0 1 (Y z'.1) - spatialGraphProjection 0 1 (Y p)‖,
        dist_nonneg (x := X z'.1) (y := X p)]
    dsimp [R] at hz'in
    linarith only [hv, hz'in, hheight]
  refine ⟨z'.1, s, ?_, hz_height, hdist_z0, hCs_le, hs_le⟩
  refine ⟨hzV, hs_pos, ?_, ?_⟩
  · rw [hs_def, div_div_cancel₀ hC₁.ne']
  · intro w hw hdist
    have hdist' : dist (⟨w, subset_closure hw⟩ : closure V) z' ≤ ρ := by
      change dist (X w) (X z'.1) ≤ ρ
      change dist (X w) (X z'.1) ≤ C * s at hdist
      linarith only [hdist, hCs_lt, hρpos]
    exact hbound ⟨w, subset_closure hw⟩ hdist'

/-! ## 4. Unconditional Part 1 of CM IV Theorem 0.2 -/

/-- **Unconditional Part 1 of CM IV Theorem 0.2 (Near-Plane Half-Space Curvature Estimate)**:
there exist universal constants `β₁ ∈ (0, 1 / 20]` and `K₁ ≥ 1` such that for every smooth
embedded minimal disk `V ⊂ B_{2r}(0) ∩ {x₃ ≥ 0}`, every `p ∈ V` with `dist (X p) 0 < (6 / 5) * r`
and `Y p 2 ≤ β₁ * r` satisfies `surfaceCurvatureScale Y p ≤ K₁ / r`. -/
theorem hs_vertical_near_plane_curvature_estimate :
    ∃ (β₁ K₁ : ℝ), 0 < β₁ ∧ β₁ ≤ 1 / 20 ∧ 1 ≤ K₁ ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r : ℝ),
        ThinSlabVerticalDisk M Y V r 2 →
        (∀ q ∈ closure V, 0 ≤ Y q 2) →
        ∀ p ∈ V, dist (coordinateToEuclidean (Y p)) 0 < (6 / 5) * r →
          Y p 2 ≤ β₁ * r →
          surfaceCurvatureScale Y p ≤ K₁ / r := by
  obtain ⟨d₁, d₂, hd₁, hd₂, -, hIII24⟩ := Paper.paper_unconditional_cm1_theorem_III_2_4
  obtain ⟨c, hε_40k, hε_hs, hC₂_min, hC₀_hs, hβ_hs⟩ :=
    hs_part3_constants_exists hd₂
      Paper.paper_unconditional_thin_slab_thm_II_2_2
      Paper.paper_unconditional_thin_slab_prop_II_1_3
      thin_slab_pstar_data
  set β_s : ℝ := hsStartBeta c
  have hβ_pos : 0 < β_s := hsStartBeta_pos c
  have hβ_10 : β_s ≤ 1 / 10 := hsStartBeta_le_tenth c
  have hM_pos : 0 < hsStartScaleFactor c := hsStartScaleFactor_pos c
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  set K₁ : ℝ := max 1 (max (8 * c.C * c.C₁ / β_s) (c.C₁ / (hsStartScaleFactor c * β_s)))
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  have hK₁_start : 8 * c.C * c.C₁ / β_s ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁_scale : c.C₁ / (hsStartScaleFactor c * β_s) ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨β_s / 2, K₁, half_pos hβ_pos, by linarith only [hβ_10], hK₁_ge1, ?_⟩
  intro M _ _ _ _ Y V r d hHS p hp hnear hheight
  by_contra hnot
  push Not at hnot
  obtain ⟨z, s, startPair, hz_h, hz_near, hCs_le, hs_le_K⟩ :=
    hs_start_pair d hp hβ_pos hβ_10 hnear hheight (by linarith only [hC64]) (by linarith only [hC₁]) hK₁_start hnot
  have hs_le : s ≤ hsStartScaleFactor c * β_s * r := by
    have h1 : c.C₁ ≤ K₁ * (hsStartScaleFactor c * β_s) := (div_le_iff₀ (mul_pos hM_pos hβ_pos)).mp hK₁_scale
    have h2 : c.C₁ * r / K₁ ≤ hsStartScaleFactor c * β_s * r := by
      rw [div_le_iff₀ hK₁_pos]
      have h3 := mul_le_mul_of_nonneg_right h1 d.r_pos.le
      linarith only [h3, show hsStartScaleFactor c * β_s * r * K₁ = K₁ * (hsStartScaleFactor c * β_s) * r by ring]
    exact hs_le_K.trans h2
  exact hs_cmiv_descent_contradiction hd₁ hd₂ hIII24 c hε_40k hε_hs hC₂_min hC₀_hs hβ_hs
    d hHS startPair hz_h hs_le hCs_le hz_near

end TwoAxisHelicoid.HSStack
