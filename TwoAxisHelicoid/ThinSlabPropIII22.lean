import TwoAxisHelicoid.ThinSlabStackingOrder
import TwoAxisHelicoid.CurvatureConicalDescent

/-!
# CM IV Proposition III.2.2, conical descent contradiction, and master thin-slab assembly (Node C1)

Closes the CM IV Part III chain unconditionally from `(ThinSlabThmII22Data, ThinSlabPropII13Data, ThinSlabPStarData)`:

* `ThinSlabCMIVPair`: inductive blow-up pair `(y, s)` carrying `ThinSlabPairIII11 d c.C₁ c.R₁ y s`,
  `4 * c.C₂ * s < r / 8`, and the CM IV `(III.2.1)` local curvature bound on `oh.SigmaMinus ∩ B̄_{C s}(y)`.
* `thin_slab_prop_III22` (**Node C1**): from any `ThinSlabCMIVPair` inside `B̄_{13 r / 8}(0)`, produces
  a next `ThinSlabCMIVPair` `(y', s')` satisfying conical descent
  `(c.δ / 3) * dist (X y') (X y) ≤ Y y 2 - Y y' 2` and separation `(c.C / 2) * s ≤ dist (X y') (X y)`.
* `thin_slab_cmiv_descent_contradiction`: iterates `thin_slab_prop_III22` while preserving
  `dist (X y_n) 0 ≤ 13 * r / 8` and derives `False` via `proper_curvature_conical_descent_impossible`.
* `vertical_thin_slab_estimate_of_part3_inputs`, `thin_slab_estimate_of_part3_inputs`, and
  `positional_end_curvature_of_part3_inputs`: unconditionally assemble
  `VerticalThinSlabEmbeddedMinimalDiskEstimate`, `ThinSlabEmbeddedMinimalDiskEstimate`, and
  `HasBoundedPhysicalEndCurvature` directly from `(ThinSlabThmII22Data, ThinSlabPropII13Data, ThinSlabPStarData)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Height-modulated local radius `R_loc(y) ∈ [r / 8, r / 4]` for `ThinSlabCMIVPair`, automatically
shrinking by at least `8 * c.C₂ * dist (X y') (X y)` along every conical descent step. -/
def thinSlabPropIII22RLoc (c : ThinSlabPart3Constants) {M : Type} (Y : M → Fin 3 → ℝ) (r : ℝ)
    (y : M) : ℝ :=
  r / 8 + (24 * c.C₂ / c.δ) * (Y y 2 + c.β₀ * r)

private theorem thinSlabPropIII22RLoc_bounds {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀) {y : M} (hyV : y ∈ V) :
    r / 8 ≤ thinSlabPropIII22RLoc c Y r y ∧ thinSlabPropIII22RLoc c Y r y ≤ r / 4 := by
  have hslab := abs_le.mp (d.slab y (subset_closure hyV))
  have hC₂ : 0 < c.C₂ := by linarith only [c.hC₂]
  have hδ : 0 < c.δ := c.hδ_pos
  have hr : 0 < r := d.r_pos
  unfold thinSlabPropIII22RLoc
  constructor
  · have hnn : 0 ≤ (24 * c.C₂ / c.δ) * (Y y 2 + c.β₀ * r) :=
      mul_nonneg (div_nonneg (by positivity) hδ.le) (by linarith only [hslab.1])
    linarith only [hnn]
  · have h1 : (24 * c.C₂ / c.δ) * (Y y 2 + c.β₀ * r) ≤ (24 * c.C₂ / c.δ) * (2 * c.β₀ * r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hslab.2]) (div_nonneg (by positivity) hδ.le)
    have h2 : (24 * c.C₂ / c.δ) * (2 * c.β₀ * r) ≤ r / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      have h3 := mul_le_mul_of_nonneg_right c.hβ₀_propIII22_Rloc hr.le
      linarith only [h3, show 24 * c.C₂ * (2 * c.β₀ * r) = (1 / 8) * (384 * c.C₂ * c.β₀ * r) by ring]
    linarith only [h1, h2]

private theorem thinSlabPropIII22RLoc_beta {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀) {y : M} (hyV : y ∈ V) :
    c.β₀ * r ≤ c.β_II13 * thinSlabPropIII22RLoc c Y r y := by
  have hlo := (thinSlabPropIII22RLoc_bounds c d hyV).1
  have h1 : c.β₀ * r ≤ (c.β_II13 / 16) * r :=
    mul_le_mul_of_nonneg_right (by linarith only [c.hβ₀_II13]) d.r_pos.le
  have h2 : (c.β_II13 / 16) * r ≤ c.β_II13 * thinSlabPropIII22RLoc c Y r y := by
    nlinarith only [hlo, c.hβ_II13, d.r_pos]
  exact h1.trans h2

/-- Inductive CM IV Proposition III.2.2 blow-up pair `(y, s)` on a thin-slab vertical disk:
bundles `ThinSlabPairIII11 d c.C₁ c.R₁ y s`, initial scale `4 * c.C₂ * s < r / 8`, and the
CM IV `(III.2.1)` local curvature control on `oh.SigmaMinus ∩ B̄_{c.C * s}(y)` at radius
`thinSlabPropIII22RLoc c Y r y`. -/
structure ThinSlabCMIVPair {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      c.β₀ * r ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (y : M) (s : ℝ) : Prop where
  pair : ThinSlabPairIII11 d c.C₁ c.R₁ y s
  hscale : 4 * c.C₂ * s < r / 8
  hκ_local :
    ∀ (hR_pos : 0 < thinSlabPropIII22RLoc c Y r y)
      (hy_in : dist (coordinateToEuclidean (Y y)) 0 + thinSlabPropIII22RLoc c Y r y < 2 * r)
      (hscale_C₀ : 8 * c.C₂ * c.C₀ * s < thinSlabPropIII22RLoc c Y r y)
      (hβ : c.β₀ * r ≤ c.β_II13 * thinSlabPropIII22RLoc c Y r y)
      (g : ThinSlabPairGraph d y s (thinSlabPropIII22RLoc c Y r y) part3N c.ε c.C₂ c.C₃),
      ∀ q ∈ (oh_of (pair.mono c.hR₁) hR_pos hy_in hscale_C₀ hβ g).SigmaMinus,
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ c.C * s →
        surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y y

/-- **Node C1 (CM IV Proposition III.2.2)**:
from any `ThinSlabCMIVPair` `(y₀, s₀)` inside `B̄_{13 r / 8}(0)`, produces a next `ThinSlabCMIVPair`
`(y, t)` satisfying vertical conical descent `(c.δ / 3) * dist (X y) (X y₀) ≤ Y y₀ 2 - Y y 2`
and scale separation `(c.C / 2) * s₀ ≤ dist (X y) (X y₀)`. -/
theorem thin_slab_prop_III22 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    (oh_of : ∀ {y : M} {s R_loc : ℝ},
      ThinSlabPairIII11 d c.C₁ 8 y s →
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
      8 * c.C₂ * c.C₀ * s < R_loc →
      c.β₀ * r ≤ c.β_II13 * R_loc →
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) →
      ThinSlabOtherHalfData d g)
    (hnest : ∀ {y : M} {s R_loc : ℝ}
      (hp : ThinSlabPairIII11 d c.C₁ 8 y s)
      (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
      (hscale : 8 * c.C₂ * c.C₀ * s < R_loc) (hβ : c.β₀ * r ≤ c.β_II13 * R_loc)
      (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
      {y' : M} {s' R_loc' : ℝ}
      (hp' : ThinSlabPairIII11 d c.C₁ 8 y' s')
      (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
      (hscale' : 8 * c.C₂ * c.C₀ * s' < R_loc') (hβ' : c.β₀ * r ≤ c.β_II13 * R_loc')
      (g' : ThinSlabPairGraph d y' s' R_loc' part3N c.ε c.C₂ c.C₃),
      R_loc' + 4 * c.C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc →
      y' ∈ (oh_of hp hR hB hscale hβ g).SigmaMinus →
      thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
        (oh_of hp hR hB hscale hβ g).SigmaMinus \
          ((oh_of hp hR hB hscale hβ g).E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) →
      ((4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
        32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
       (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) →
      (oh_of hp' hR' hB' hscale' hβ' g').SigmaMinus ⊆
        (oh_of hp hR hB hscale hβ g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))
    {y₀ : M} {s₀ : ℝ} (cm₀ : ThinSlabCMIVPair c d oh_of y₀ s₀)
    (hy₀_in : dist (coordinateToEuclidean (Y y₀)) 0 ≤ 13 * r / 8) :
    ∃ (y : M) (t : ℝ),
      ThinSlabCMIVPair c d oh_of y t ∧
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
  set R_loc₀ : ℝ := thinSlabPropIII22RLoc c Y r y₀
  obtain ⟨hR₀_lo, hR₀_hi⟩ := thinSlabPropIII22RLoc_bounds c d cm₀.pair.memV
  have hR₀_pos : 0 < R_loc₀ := by linarith only [hR₀_lo, hr]
  have hβ₀_R : c.β₀ * r ≤ c.β_II13 * R_loc₀ := thinSlabPropIII22RLoc_beta c d cm₀.pair.memV
  have hscale₀ : 4 * c.C₂ * s₀ < R_loc₀ := lt_of_lt_of_le cm₀.hscale hR₀_lo
  have hy₀_B : dist (coordinateToEuclidean (Y y₀)) 0 + R_loc₀ < 2 * r := by linarith only [hy₀_in, hR₀_hi, hr]
  -- Step 1: Build `g₀`, global horizontal re-graphing `hg₀`, and `oh₀`.
  obtain ⟨g₀⟩ := c.thmII22 M Y V r c.β₀ d y₀ s₀ R_loc₀ (cm₀.pair.mono hR₁) hR₀_pos hy₀_B hscale₀
  obtain ⟨hg₀⟩ := thin_slab_horizontal_regraph_with_sep c d cm₀.pair.memV hs₀ (by linarith only [hR₀_lo, hr]) hscale₀ g₀
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 64 * c.C₂ * c.C_b := by positivity
    linarith only [h1, c.hCbar_ge_Cb]
  have hs₀_Cbar : s₀ * c.Cbar ≤ R_loc₀ / 2 := (le_div_iff₀ hCbar_pos).mp hg₀.hs_Cbar
  have hscale₀_C₀ : 8 * c.C₂ * c.C₀ * s₀ < R_loc₀ := by
    have h1 : s₀ * (64 * c.C₂ * c.C₀) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_C₀ hs₀.le
    have h2 : 0 < 8 * c.C₂ * c.C₀ * s₀ := by positivity
    linarith only [h1, h2, hs₀_Cbar, hR₀_pos, show s₀ * (64 * c.C₂ * c.C₀) = 8 * (8 * c.C₂ * c.C₀ * s₀) by ring]
  have hscale₀_Cb : 4 * c.C_b * c.C₂ * s₀ < R_loc₀ := by
    have h1 : s₀ * (64 * c.C₂ * c.C_b) ≤ s₀ * c.Cbar := mul_le_mul_of_nonneg_left c.hCbar_ge_Cb hs₀.le
    have h2 : 0 < 4 * c.C_b * c.C₂ * s₀ := by positivity
    linarith only [h1, h2, hs₀_Cbar, hR₀_pos, show s₀ * (64 * c.C₂ * c.C_b) = 16 * (4 * c.C_b * c.C₂ * s₀) by ring]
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
    rcases c.pStar_Cb M Y V r c.β₀ d y₀ s₀ R_loc₀ cm₀.pair hR₀_pos hy₀_B hscale₀_Cb g₀ oh₀ with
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
    linarith only [h2, h3, hs₀_Cbar, hR₀_pos]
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
  have hscale_y : 4 * c.C₂ * t < r / 8 := by
    have h1 : 8 * R_min * (4 * c.C₂) < R_loc₀ := (lt_div_iff₀ (by linarith only [hC₂])).mp h8Rmin_lt
    have h2 : 128 * t ≤ 2 * c.C * t := by nlinarith only [hC64, ht_pos]
    have h3 : 2 * t < 8 * R_min := by linarith only [h2, ht_hi, ht_pos]
    have h4 : 2 * (4 * c.C₂ * t) < 8 * R_min * (4 * c.C₂) := by nlinarith only [h3, hC₂]
    linarith only [h1, h4, hR₀_hi]
  -- Step 7: Apply Node C2 (`thin_slab_below_stack_and_cone`) to prove conical descent first,
  -- then deduce the `R_loc` budget and build `cm_y : ThinSlabCMIVPair c d oh_of y t`.
  have hcone : (c.δ / 3) * ρ ≤ Y y₀ 2 - Y y 2 :=
    thin_slab_below_stack_and_cone c d oh_of hnest cm₀.pair hR₀_lo hR₀_hi hy₀_in hscale₀ g₀ hg₀
      hscale₀_C₀ hβ₀_R hRmin_lo hRmin_hi hκ_min pair_y hy_sm hρ_lo hρ_hi ht_hi hball_y_sm
  set R_loc_y : ℝ := thinSlabPropIII22RLoc c Y r y
  obtain ⟨hRy_lo, -⟩ := thinSlabPropIII22RLoc_bounds c d hyV
  have hR_budget : R_loc_y + 4 * c.C₂ * (ρ + s₀) ≤ R_loc₀ := by
    have hdiff : R_loc₀ - R_loc_y = (24 * c.C₂ / c.δ) * (Y y₀ 2 - Y y 2) := by
      dsimp only [R_loc₀, R_loc_y, thinSlabPropIII22RLoc]; ring
    have h1 : (24 * c.C₂ / c.δ) * ((c.δ / 3) * ρ) ≤ (24 * c.C₂ / c.δ) * (Y y₀ 2 - Y y 2) :=
      mul_le_mul_of_nonneg_left hcone (div_nonneg (by positivity) c.hδ_pos.le)
    have h2 : (24 * c.C₂ / c.δ) * ((c.δ / 3) * ρ) = 8 * c.C₂ * ρ := by
      field_simp [c.hδ_pos.ne']; ring
    have h3 : 4 * c.C₂ * (ρ + s₀) ≤ 8 * c.C₂ * ρ := by nlinarith only [hρ_gt_4s₀, hC₂, hs₀]
    linarith only [hdiff, h1, h2, h3]
  have cm_y : ThinSlabCMIVPair c d oh_of y t :=
    { pair := pair_y
      hscale := hscale_y
      hκ_local := fun hRy_pos hy_B hscale_y_C₀ hβ_y g_y q hq_sm hqd => by
        obtain ⟨hg_y⟩ := thin_slab_horizontal_regraph_with_sep c d pair_y.memV ht_pos
          (by linarith only [hRy_lo, hr]) (lt_of_lt_of_le hscale_y hRy_lo) g_y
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
              (pair_y.mono hR₁) hRy_pos hy_B hscale_y_C₀ hβ_y g_y hR_budget hy_sm h4t_sub hdich_nest hq_sm with hsm0 | h4₀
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

/-- Conical descent contradiction from a starting `ThinSlabCMIVPair` inside `B_{5 r / 4}(0)`. -/
theorem thin_slab_cmiv_descent_contradiction {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y₀ : M} {s₀ : ℝ}
    (startPair : ThinSlabBlowupPair Y V c.C c.C₁ y₀ s₀)
    (startScale : 4 * c.C₂ * s₀ < r / 8)
    (startCs : c.C * s₀ ≤ r / 16)
    (startNear : dist (coordinateToEuclidean (Y y₀)) 0 < 5 * r / 4) : False := by
  classical
  obtain ⟨oh_of, hnest⟩ := c.propII13 M Y V r c.β₀ d
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hR₁_le_C : c.R₁ ≤ c.C := by linarith only [c.hC_ge_2R₁, c.hR₁]
  have hR₁s₀_in : dist (coordinateToEuclidean (Y y₀)) 0 + c.R₁ * s₀ < 2 * r := by
    have h1 : c.R₁ * s₀ ≤ c.C * s₀ := mul_le_mul_of_nonneg_right hR₁_le_C startPair.s_pos.le
    linarith only [startNear, h1, startCs, d.r_pos]
  have startCM : ThinSlabCMIVPair c d oh_of y₀ s₀ :=
    { pair := startPair.toPairIII11 d (by linarith only [c.hR₁]) hR₁_le_C hR₁s₀_in
      hscale := startScale
      hκ_local := fun hR_pos hy_B hscale_C₀ hβ g q hq hqd =>
        startPair.controlled q ((connectedComponentIn_subset _ _ ((oh_of _ hR_pos hy_B hscale_C₀ hβ g).SigmaMinus_sub_comp hq)).1) hqd }
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  let State := { st : M × ℝ //
    ThinSlabCMIVPair c d oh_of st.1 st.2 ∧
    (c.δ / 3) * dist (X st.1) (X y₀) ≤ Y y₀ 2 - Y st.1 2 }
  have inside138 : ∀ st : State, dist (X st.1.1) 0 ≤ 13 * r / 8 := by
    intro st
    have h0 := d.slab y₀ (subset_closure startPair.memV)
    have hn := d.slab st.1.1 (subset_closure st.2.1.pair.memV)
    have hdrop : Y y₀ 2 - Y st.1.1 2 ≤ 2 * c.β₀ * r := by
      rw [abs_le] at h0 hn; linarith only [h0.2, hn.1]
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
    obtain ⟨y', s', cm', desc', sep'⟩ := thin_slab_prop_III22 c d oh_of hnest st.2.1 (inside138 st)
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
  let h : ℕ → ℝ := fun n => Y (p n).1 2 + c.β₀ * r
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
    have hslab := d.slab (p n).1 (p n).2
    rw [abs_le] at hslab
    dsimp [h]
    linarith only [hslab.1]
  · intro n
    have hdesc := advance_desc (seq n)
    change (c.δ / 3) * dist (X (seq (n + 1)).1.1) (X (seq n).1.1) ≤
      (Y (seq n).1.1 2 + c.β₀ * r) - (Y (seq (n + 1)).1.1 2 + c.β₀ * r)
    linarith only [hdesc]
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

/-- **Master vertical thin-slab estimate from the three CM IV Part III inputs
`(ThinSlabThmII22Data, ThinSlabPropII13Data, ThinSlabPStarData)`.** -/
theorem vertical_thin_slab_estimate_of_part3_inputs
    (hII22 : ThinSlabThmII22Data) (hII13 : ThinSlabPropII13Data) (hPStar : ThinSlabPStarData) :
    VerticalThinSlabEmbeddedMinimalDiskEstimate := by
  obtain ⟨c⟩ := thin_slab_part3_constants_exists hII22 hII13 hPStar
  have hC64 : 64 ≤ c.C := c.hC_ge_64
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  let K : ℝ := 32 * c.C₂ * c.C * c.C₁
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_ge : 16 * c.C * c.C₁ ≤ K := by
    dsimp [K]
    have h1 : 0 < c.C * c.C₁ := by positivity
    nlinarith only [hC₂, h1]
  refine ⟨c.β₀, c.hβ₀_pos, 2 * K, by positivity, ?_⟩
  intro M _ _ _ _ Y X emb reg min V r hr openV mapsTo frontierOnSphere transverse closedDisk slab
    p hp near
  have d : ThinSlabVerticalDisk M Y V r c.β₀ :=
    ⟨hr, c.hβ₀_pos, emb, reg, min, openV, mapsTo, frontierOnSphere, transverse, closedDisk, slab⟩
  have hscale : surfaceCurvatureScale Y p ≤ K / r := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z, s, startPair, -, znear, hCs_le, hs_le⟩ :=
      thin_slab_start_pair d hp near (by linarith only [hC64]) (by linarith only [hC₁]) hK_ge hnot
    have hstartScale : 4 * c.C₂ * s < r / 8 := by
      have h1 : 4 * c.C₂ * s ≤ 4 * c.C₂ * (8 * c.C₁ * r / K) :=
        mul_le_mul_of_nonneg_left hs_le (by positivity)
      have h2 : 4 * c.C₂ * (8 * c.C₁ * r / K) = r / c.C := by
        dsimp [K]
        field_simp [(by linarith only [hC₂] : c.C₂ ≠ 0), (by linarith only [hC64] : c.C ≠ 0),
          (by linarith only [hC₁] : c.C₁ ≠ 0)]
        ring
      have h3 : r / c.C < r / 8 := div_lt_div_of_pos_left hr (by norm_num) (by linarith only [hC64])
      linarith only [h1, h2, h3]
    exact thin_slab_cmiv_descent_contradiction c d startPair hstartScale hCs_le znear
  have hhs := thin_slab_hs_bound_of_curvature_scale reg min hscale
  intro e D N u v uu vv uv
  have hbound := hhs u v uu vv uv
  have hrew : 2 * (K / r) = (2 * K) / r := by ring
  simpa only [hrew] using hbound

/-- **Frame-free thin-slab minimal disk curvature estimate** from `(D1, D4/D5, E0)`. -/
theorem thin_slab_estimate_of_part3_inputs
    (hII22 : ThinSlabThmII22Data) (hII13 : ThinSlabPropII13Data) (hPStar : ThinSlabPStarData) :
    ThinSlabEmbeddedMinimalDiskEstimate :=
  thin_slab_estimate_of_vertical (vertical_thin_slab_estimate_of_part3_inputs hII22 hII13 hPStar)

/-- **Uniform physical end curvature bound** for every original weak-positional helicoid candidate,
directly from `(ThinSlabThmII22Data, ThinSlabPropII13Data, ThinSlabPStarData)`. -/
theorem positional_end_curvature_of_part3_inputs
    (hII22 : ThinSlabThmII22Data) (hII13 : ThinSlabPropII13Data) (hPStar : ThinSlabPStarData)
    (s : OriginalPositionallyAsymptoticHelicoid) :
    HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid :=
  positional_end_curvature_from_thin_slab_estimate
    (thin_slab_estimate_of_part3_inputs hII22 hII13 hPStar) s

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_prop_III22
#print axioms TwoAxisHelicoid.thin_slab_cmiv_descent_contradiction
#print axioms TwoAxisHelicoid.vertical_thin_slab_estimate_of_part3_inputs
#print axioms TwoAxisHelicoid.thin_slab_estimate_of_part3_inputs
#print axioms TwoAxisHelicoid.positional_end_curvature_of_part3_inputs
