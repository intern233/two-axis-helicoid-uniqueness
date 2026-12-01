import TwoAxisHelicoid.ThinSlabPropII13NestingEasy
import TwoAxisHelicoid.ThinSlabPropII13NestingBig

/-!
# Track 2 Master Assembly: CM IV Proposition II.1.3 (`ThinSlabPropII13Data`)

Assembles `thinSlab_propII13_regions`, `thinSlab_nested_easy_near`, `thinSlab_nested_easy_far`,
and `thinSlab_nested_big_overlap` into the unconditional bridge:

`theorem thin_slab_prop_II_1_3_of_cm1_thmIII24 : CM1TheoremIII24Statement → ThinSlabPropII13Data`

matching `lean/TwoAxisHelicoid/ThinSlabPart3Interfaces.lean` verbatim with standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Complete nesting dispatch -/

theorem thinSlab_propII13_nesting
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
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hsep :
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
      (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) :
    B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  by_cases hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  · have h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) := by
      rcases hsep with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · linarith only [h, hfar, hs_pos]
    by_cases hbig : (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out
    · exact thinSlab_nested_big_overlap hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' hR_nest hy'_sm hCore4' (Or.inr ⟨hfar, h32, hbig⟩)
    · push Not at hbig
      exact thinSlab_nested_easy_far hp hp' hN hε_pos hε_le hC₁ hC₂ hscale hscale' hβ hβ'
        B B' hR_nest hy'_sm hfar h32 hbig.1 hbig.2
  · push Not at hfar
    have ⟨hnot8, h32⟩ : y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s := by
      rcases hsep with ⟨hgt, -⟩ | h
      · exact absurd hgt (not_lt_of_ge hfar)
      · exact h
    by_cases hbig : 8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out
    · exact thinSlab_nested_big_overlap hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' hR_nest hy'_sm hCore4' (Or.inl ⟨hfar, hnot8, h32, hbig⟩)
    · push Not at hbig
      exact thinSlab_nested_easy_near hp hN hC₂ hscale B B' hy'_sm hnot8 hbig

/-! ## 2. Main Track 2 theorem: `CM1TheoremIII24Statement → ThinSlabPropII13Data` -/

/-- **CM IV Proposition II.1.3 (Nodes D4 + D5)**: unconditionally constructs the lower-half regions
and full stacking nesting from CM I Theorem III.2.4 (`CM1TheoremIII24Statement`). -/
theorem thin_slab_prop_II_1_3_of_cm1_thmIII24
    (hCM1 : CM1TheoremIII24Statement) : ThinSlabPropII13Data := by
  obtain ⟨d₁, d₂, hd₁, hd₂_pos, _, hIII24⟩ := hCM1
  refine ⟨min (thinSlabPropII13Eps0 d₂) (1 / 10000), thinSlabPropII13C2Min d₁,
    lt_min (thinSlabPropII13Eps0_pos hd₂_pos) (by norm_num),
    thinSlabPropII13C2Min_ge_eight d₁, ?_⟩
  intro N ε C₁ C₂ C₃ _ hε_pos hε_milli hε_le0 hN_uts _ hNε hC₁ hC₂_min _
  have hC₂ : 8 ≤ C₂ := (thinSlabPropII13C2Min_ge_eight d₁).trans hC₂_min
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hN : 24 ≤ N := by
    have h1 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN_uts, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have hε_eps0 : ε ≤ thinSlabPropII13Eps0 d₂ := hε_le0.trans (min_le_left _ _)
  have hε_10000 : ε ≤ 1 / 10000 := hε_le0.trans (min_le_right _ _)
  refine ⟨thinSlabPropII13C0, min (thinSlabPropII13Beta C₂) (1 / (16000 * C₂)),
    thinSlabPropII13C0_ge_one, lt_min (thinSlabPropII13Beta_pos hC₂_pos) (by positivity), ?_⟩
  intro M _ _ _ _ Y V r β₀ d
  let B_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * C₂ * thinSlabPropII13C0 * s < R_loc →
      β₀ * r ≤ min (thinSlabPropII13Beta C₂) (1 / (16000 * C₂)) * R_loc →
      (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) →
      ThinSlabRegionsBundle d g :=
    fun hp hR hB hscale hβ g =>
      Classical.choice (thinSlab_propII13_regions hd₁ hd₂_pos hIII24 hp hR hB hN hε_pos hε_milli
        hε_eps0 hNε hC₂_min hscale
        (hβ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)) g)
  refine ⟨fun hp hR hB hscale hβ g => (B_of hp hR hB hscale hβ g).oh, ?_⟩
  intro y s R_loc hp hR hB hscale hβ g y' s' R_loc' hp' hR' hB' hscale' hβ' g'
    hR_nest hy'_sm hCore4' hsep
  exact thinSlab_propII13_nesting hp hp' hN hε_pos hε_10000 hNε hC₁ hC₂ hscale hscale'
    (hβ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le))
    (hβ'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR'.le))
    (B_of hp hR hB hscale hβ g) (B_of hp' hR' hB' hscale' hβ' g')
    hR_nest hy'_sm hCore4' hsep

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_propII13_nesting
#print axioms TwoAxisHelicoid.thin_slab_prop_II_1_3_of_cm1_thmIII24
