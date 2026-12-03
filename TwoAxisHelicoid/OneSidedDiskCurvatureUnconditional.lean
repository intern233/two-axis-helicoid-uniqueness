import TwoAxisHelicoid.HSPropIII22
import TwoAxisHelicoid.OneSidedDiskCurvature
import TwoAxisHelicoid.LocalSheetGraph
import TwoAxisHelicoid.UniformTangentGraphTilt
import TwoAxisHelicoid.SheetGraphOverPlane
import TwoAxisHelicoid.TubeLiftContinuation
import TwoAxisHelicoid.MinimalGraphDivergenceDifference
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.ActualMinimalGraphCurvature
import TwoAxisHelicoid.ThinSlabDiskCurvature

/-!
# Unconditional Colding–Minicozzi IV Theorem 0.2 (`OneSidedEmbeddedMinimalDiskEstimate`)

Closes Part 2 of CM IV Theorem 0.2 from Part 1 (`HSStack.hs_vertical_near_plane_curvature_estimate`)
using only prebuilt repository machinery (`ThinSlabConformalDisk`, `LocalSheetGraph`,
`UniformTangentGraphTilt`, `SheetGraphOverPlane`, `TubeLiftContinuation`,
`MinimalGraphDivergenceDifference`, `CM1GraphCurvature`, `ActualMinimalGraphCurvature`,
`OneSidedDiskRigidFrame`) — zero `sorry`, zero `TraceData`, pure axioms
`[propext, Classical.choice, Quot.sound]`:

1. `hs_uniformTangentGraph_nearly_horizontal`: any curvature-scale tangent graph lying in `{x₃ ≥ 0}`
   whose center is at height `≤ r_g / 256` has normal within `1 / 16` of `±e₃`.
2. `hs_local_horiz_graph_of_uniformTangentGraph`: converts a nearly-horizontal `UniformTangentGraph`
   into a smooth local horizontal minimal graph section `σ : ball (Π q) (r_g / 8) → V₀` with slope
   `p² + q² ≤ 1 / 4`, `‖utsMgGrad‖ ≤ 1 / 3`, and `LocallyInjectiveAt π (σ w)`.
3. `vertical_one_sided_disk_estimate_unconditional`: Harnack chain + `convex_exhaustion_lift` over
   `closedBall 0 ((17/16) * r)` + clopen connected-component capture + `cm1_trapped_sheet_curvature_of_wall`
   (against the flat plane `u₁ = 0`) proves `‖N u‖² + ‖N v‖² ≤ r⁻¹²`.
4. `paper_unconditional_one_sided_disk_estimate : OneSidedEmbeddedMinimalDiskEstimate`:
   rigid-motion transport via `regular_minimal_surface_vertical_frame`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid TwoAxisHelicoid.HSStack
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => SurfaceEuclideanSpace

/-! ## 1. Elementary Euclidean Vertical-Plane Helpers -/

private theorem verticalUnit_norm_one : ‖(verticalUnit : 𝔼)‖ = 1 := by
  have hsq : ‖(verticalUnit : 𝔼)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [verticalUnit, dotProduct, Fin.sum_univ_three]
  nlinarith only [hsq, norm_nonneg (verticalUnit : 𝔼)]

private theorem inner_coordinateToEuclidean_verticalUnit (v : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean v, (verticalUnit : 𝔼)⟫ = v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coordinateToEuclidean, verticalUnit, dotProduct, Fin.sum_univ_three]

/-- Linear isometry identifying `ℂ` with `normalReferencePlane verticalUnit = e₃⊥`. -/
private def horizPlaneLift : ℂ →ₗᵢ[ℝ] normalReferencePlane (verticalUnit : 𝔼) where
  toLinearMap :=
    { toFun := fun z =>
        ⟨coordinateToEuclidean ![z.re, z.im, 0], by
          rw [normalReferencePlane, Submodule.mem_orthogonal_singleton_iff_inner_right,
            real_inner_comm, inner_coordinateToEuclidean_verticalUnit]; rfl⟩
      map_add' := fun z w => Subtype.ext <| by
        change coordinateToEuclidean ![z.re + w.re, z.im + w.im, 0] =
          coordinateToEuclidean ![z.re, z.im, 0] + coordinateToEuclidean ![w.re, w.im, 0]
        apply PiLp.ext; intro i; fin_cases i <;> simp [coordinateToEuclidean]
      map_smul' := fun c z => Subtype.ext <| by
        change coordinateToEuclidean ![(c • z).re, (c • z).im, 0] =
          c • coordinateToEuclidean ![z.re, z.im, 0]
        apply PiLp.ext; intro i; fin_cases i <;> simp [coordinateToEuclidean] }
  norm_map' := fun z => by
    change ‖coordinateToEuclidean ![z.re, z.im, 0]‖ = ‖z‖
    have hsq : ‖coordinateToEuclidean ![z.re, z.im, 0]‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial, Complex.sq_norm, Complex.normSq_apply]
      simp [dotProduct, Fin.sum_univ_three]
    nlinarith only [hsq, norm_nonneg (coordinateToEuclidean ![z.re, z.im, 0]), norm_nonneg z]

private theorem orthProj_verticalUnit_eq_horizPlaneLift (v : Fin 3 → ℝ) :
    (normalReferencePlane (verticalUnit : 𝔼)).orthogonalProjectionOnto (coordinateToEuclidean v) =
      horizPlaneLift (spatialGraphProjection 0 1 v) := by
  apply Subtype.ext
  have h1 := normalReferencePlane_projection verticalUnit_norm_one (coordinateToEuclidean v)
  rw [h1]
  change coordinateToEuclidean v - ⟪(verticalUnit : 𝔼), coordinateToEuclidean v⟫ • (verticalUnit : 𝔼) =
    coordinateToEuclidean ![(spatialGraphProjection 0 1 v).re, (spatialGraphProjection 0 1 v).im, 0]
  rw [real_inner_comm, inner_coordinateToEuclidean_verticalUnit]
  apply PiLp.ext; intro i
  fin_cases i <;> simp [spatialGraphProjection, coordinateToEuclidean, verticalUnit]

private theorem horizPlaneLift_eq_iff (v : Fin 3 → ℝ) (w : ℂ) :
    (normalReferencePlane (verticalUnit : 𝔼)).orthogonalProjectionOnto (coordinateToEuclidean v) =
      horizPlaneLift w ↔ spatialGraphProjection 0 1 v = w := by
  rw [orthProj_verticalUnit_eq_horizPlaneLift]
  exact horizPlaneLift.injective.eq_iff

private theorem norm_coordinateToEuclidean_le_horiz_add_vert (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean v‖ ≤ ‖spatialGraphProjection 0 1 v‖ + |v 2| := by
  have hsq : ‖coordinateToEuclidean v‖ ^ 2 = ‖spatialGraphProjection 0 1 v‖ ^ 2 + |v 2| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp [spatialGraphProjection, dotProduct, Fin.sum_univ_three]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 v), abs_nonneg (v 2)]

/-! ## 2. Half-Space Tangent-Plane Tilt Bound (`√(1 - N₂²) ≤ 1/32 → ‖e₃ - σ N‖ ≤ 1/16`) -/

private theorem hs_uniformTangentGraph_nearly_horizontal
    {P : Type*} [TopologicalSpace P] [ChartedSpace ℂ P]
    {Y : P → Fin 3 → ℝ} {N : P → 𝔼} {q : P} {B r_g : ℝ}
    (embedded : IsEmbedding Y)
    (regular : ∀ x, RegularImmersionChart Y (chartAt ℂ x))
    (perpendicular : ∀ x v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N x⟫ = 0)
    (hN_unit : ‖N q‖ = 1)
    (hB : 0 ≤ B) (hrg : 0 < r_g) (hsmall : 4 * B * r_g ≤ 1 / 64)
    (G : UniformTangentGraph Y N q B r_g)
    (hHS : ∀ u ∈ ball (0 : normalReferencePlane (N q)) r_g, 0 ≤ Y (G.parameter u) 2)
    (hq_h : Y q 2 ≤ r_g / 256) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖(verticalUnit : 𝔼) - σ • N q‖ ≤ 1 / 16 := by
  let e₃ : 𝔼 := verticalUnit
  have he₃ : ‖e₃‖ = 1 := verticalUnit_norm_one
  set c : ℝ := ⟪e₃, N q⟫
  let w_perp : 𝔼 := -(e₃ - c • N q)
  have hw_orth : ⟪w_perp, N q⟫ = 0 := by
    dsimp [w_perp, c]
    rw [inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_unit]
    ring
  have hw_mem : w_perp ∈ normalReferencePlane (N q) := by
    rw [normalReferencePlane, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hw_orth
  have hw_sq : ‖w_perp‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [w_perp, c]
    rw [norm_neg, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (N q) e₃, he₃, hN_unit]
    ring
  have hc_abs : |c| ≤ 1 := by
    have h1 : 1 - c ^ 2 ≥ 0 := by rw [← hw_sq]; exact sq_nonneg _
    exact abs_le_of_sq_le_sq (by linarith only [h1]) zero_le_one
  set S : ℝ := ‖w_perp‖
  have hS_le : S ≤ 1 / 32 := by
    by_contra hgt
    push Not at hgt
    have hS_pos : 0 < S := lt_trans (by norm_num) hgt
    let u : normalReferencePlane (N q) := ⟨(r_g / (2 * S)) • w_perp, Submodule.smul_mem _ _ hw_mem⟩
    have hu_norm : ‖u‖ = r_g / 2 := by
      change ‖(r_g / (2 * S)) • w_perp‖ = r_g / 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      change (r_g / (2 * S)) * S = r_g / 2
      field_simp [hS_pos.ne']
    have hu_ball : u ∈ ball (0 : normalReferencePlane (N q)) r_g := by
      rw [mem_ball_zero_iff, hu_norm]; linarith only [hrg]
    have hgr := G.graph u hu_ball
    have hY2 : Y (G.parameter u) 2 = ⟪coordinateToEuclidean (Y (G.parameter u)), e₃⟫ :=
      (inner_coordinateToEuclidean_verticalUnit _).symm
    have hYq2 : Y q 2 = ⟪coordinateToEuclidean (Y q), e₃⟫ :=
      (inner_coordinateToEuclidean_verticalUnit _).symm
    have hw_dot : ⟪w_perp, e₃⟫ = -S ^ 2 := by
      dsimp [w_perp, S]
      rw [hw_sq, inner_neg_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        real_inner_comm e₃ (N q), he₃]
      change -(1 ^ 2 - c * c) = -(1 - c ^ 2); ring
    have hu_dot : ⟪(u : 𝔼), e₃⟫ = -(r_g / 2) * S := by
      change ⟪(r_g / (2 * S)) • w_perp, e₃⟫ = -(r_g / 2) * S
      rw [real_inner_smul_left, hw_dot]; field_simp [hS_pos.ne']
    have hquad : |⟪coordinateToEuclidean (Y (G.parameter u)) - coordinateToEuclidean (Y q), N q⟫| ≤
        r_g / 128 := by
      have hh := G.height_bound embedded regular perpendicular hB hu_ball
      rw [hu_norm] at hh
      have h1 : 8 * B * (r_g / 2) ^ 2 = (1 / 2) * (4 * B * r_g) * r_g := by ring
      rw [h1] at hh
      nlinarith only [hh, hsmall, hrg]
    have hprod_le : |⟪coordinateToEuclidean (Y (G.parameter u)) - coordinateToEuclidean (Y q), N q⟫ * c| ≤
        r_g / 128 := by
      rw [abs_mul]
      exact (mul_le_mul hquad hc_abs (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    have hexpand : Y (G.parameter u) 2 =
        Y q 2 + (-(r_g / 2) * S) +
          ⟪coordinateToEuclidean (Y (G.parameter u)) - coordinateToEuclidean (Y q), N q⟫ * c := by
      conv_lhs => rw [hY2, hgr]
      rw [inner_add_left, inner_add_left, ← hYq2, hu_dot, real_inner_smul_left,
        real_inner_comm e₃ (N q)]
    have hnn := hHS u hu_ball
    have hpr := (abs_le.mp hprod_le).2
    nlinarith only [hnn, hexpand, hq_h, hgt, hpr, hrg]
  let σ : ℝ := if 0 ≤ c then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσc : σ * c = |c| := by
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have hdiff_sq : ‖e₃ - σ • N q‖ ^ 2 = 2 * (1 - |c|) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm e₃ (N q), he₃, hN_unit]
    change 1 ^ 2 - σ * c - (σ * c - σ * (σ * 1 ^ 2)) = 2 * (1 - |c|)
    rw [hσc]; nlinarith only [hσ2]
  have h1_sub : 1 - |c| ≤ S ^ 2 := by
    have h1 : 1 - c ^ 2 = (1 - |c|) * (1 + |c|) := by rw [← sq_abs c]; ring
    have h2 : 1 - |c| ≤ (1 - |c|) * (1 + |c|) := by nlinarith only [hc_abs, abs_nonneg c]
    have h3 : S ^ 2 = 1 - c ^ 2 := hw_sq
    linarith only [h1, h2, h3]
  refine ⟨σ, hσ, ?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hdiff_sq]
  have hS_sq : S ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS_le 2
  linarith only [h1_sub, hS_sq]

/-! ## 3. Local Small-Slope Horizontal Graph Section from `UniformTangentGraph` -/

private theorem hs_local_horiz_graph_of_uniformTangentGraph
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    (V₀ : TopologicalSpace.Opens M) (_hV₀ : (V₀ : Set M) = V)
    (S_atlas : ChartedSpace ℂ V₀)
    {N : V₀ → 𝔼}
    (hEmbV : IsEmbedding (fun v : V₀ => Y v.1))
    (hRegV : let _ := S_atlas; ∀ q : V₀, RegularImmersionChart (fun v : V₀ => Y v.1) (chartAt ℂ q))
    (_hMinV : let _ := S_atlas; ∀ q : V₀,
      coordinateMeanCurvature ((fun v : V₀ => Y v.1) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hN_unit : ∀ q : V₀, ‖N q‖ = 1)
    (hN_perp : let _ := S_atlas; ∀ (q : V₀) (v : ℂ),
      ⟪coordinateToEuclidean (fderiv ℝ ((fun v : V₀ => Y v.1) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {q : V₀} {B r_g : ℝ}
    (hB : 0 ≤ B) (hrg : 0 < r_g) (hsmall : 4 * B * r_g ≤ 1 / 64)
    (G : let _ := S_atlas; UniformTangentGraph (fun v : V₀ => Y v.1) N q B r_g)
    {σ_sign : ℝ} (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (hnear : ‖(verticalUnit : 𝔼) - σ_sign • N q‖ ≤ 1 / 16) :
    let π : V₀ → ℂ := fun v => spatialGraphProjection 0 1 (Y v.1)
    let r' : ℝ := r_g / 8
    ∃ σ : ℂ → V₀,
      σ (π q) = q ∧
      ContinuousOn σ (ball (π q) r') ∧
      (∀ w ∈ ball (π q) r', π (σ w) = w) ∧
      (∀ w ∈ ball (π q) r', LocallyInjectiveAt π (σ w)) ∧
      (∀ w ∈ ball (π q) r',
        let u : ℂ → ℝ := fun z => Y (σ z).1 2
        Y (σ w).1 = euclideanGraph u w ∧
        ContDiffAt ℝ ∞ u w ∧
        MinimalGraphEquation u w ∧
        fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ 1 / 4 ∧
        ‖utsMgGrad u w‖ ≤ 1 / 3) := by
  let _ : ChartedSpace ℂ V₀ := S_atlas
  let YV : V₀ → Fin 3 → ℝ := fun v => Y v.1
  let π : V₀ → ℂ := fun v => spatialGraphProjection 0 1 (Y v.1)
  let r' : ℝ := r_g / 8
  have hr' : 0 < r' := by dsimp [r']; positivity
  have hroom : 2 * r' < r_g / 2 := by dsimp [r']; linarith only [hrg]
  obtain ⟨s, hs0, hs⟩ := uniformTangentGraph_section_over_plane G (hN_unit q) hEmbV hRegV hN_perp
    hB verticalUnit_norm_one hσ (hnear.trans (by norm_num)) (hsmall.trans (by norm_num)) hr' hroom
  let shift : ℂ → normalReferencePlane (verticalUnit : 𝔼) := fun w => horizPlaneLift (w - π q)
  have hshift_smooth : ContDiff ℝ ∞ shift :=
    horizPlaneLift.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hshift_ball : ∀ w ∈ ball (π q) r', shift w ∈ ball (0 : normalReferencePlane (verticalUnit : 𝔼)) r' := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hnm : ‖shift w‖ = ‖w - π q‖ := horizPlaneLift.norm_map (w - π q)
    rw [hnm]
    simpa [mem_ball, dist_eq_norm] using hw
  let σ : ℂ → V₀ := fun w => G.complexParameter (hN_unit q) (s (shift w))
  have hσ_center : σ (π q) = q := by
    change G.complexParameter (hN_unit q) (s (horizPlaneLift (π q - π q))) = q
    rw [sub_self, map_zero, hs0]
    exact G.complexParameter_zero (hN_unit q)
  have hσ_proj : ∀ w ∈ ball (π q) r', π (σ w) = w := by
    intro w hw
    have hsp := (hs (shift w) (hshift_ball w hw)).2.1
    change (normalReferencePlane (verticalUnit : 𝔼)).orthogonalProjectionOnto
      (coordinateToEuclidean (YV (σ w)) - coordinateToEuclidean (YV (G.complexParameter (hN_unit q) 0))) =
      horizPlaneLift (w - π q) at hsp
    rw [G.complexParameter_zero (hN_unit q), ← map_sub, horizPlaneLift_eq_iff] at hsp
    have hsub : spatialGraphProjection 0 1 (YV (σ w) - YV q) = π (σ w) - π q := by
      apply Complex.ext <;> simp [π, YV, spatialGraphProjection]
    rw [hsub] at hsp
    exact sub_left_inj.mp hsp
  have hσ_Y_sm : ∀ w ∈ ball (π q) r', ContDiffAt ℝ ∞ (YV ∘ σ) w := by
    intro w hw
    have hs_ball := (hs (shift w) (hshift_ball w hw)).1
    have hs_sm := (hs (shift w) (hshift_ball w hw)).2.2.1
    have hball_r : s (shift w) ∈ ball (0 : ℂ) r_g := ball_subset_ball (by linarith only [hrg]) hs_ball
    change ContDiffAt ℝ ∞ ((YV ∘ G.complexParameter (hN_unit q)) ∘ (s ∘ shift)) w
    exact (G.complexCartesian_smooth (hN_unit q) hball_r).comp w (hs_sm.comp w hshift_smooth.contDiffAt)
  have hσ_cont : ContinuousOn σ (ball (π q) r') := fun w hw =>
    (hEmbV.isInducing.continuousAt_iff.mpr (hσ_Y_sm w hw).continuousAt).continuousWithinAt
  let u : ℂ → ℝ := fun z => Y (σ z).1 2
  have hu_graph : ∀ w ∈ ball (π q) r', Y (σ w).1 = euclideanGraph u w := by
    intro w hw
    have hp := hσ_proj w hw
    ext i; fin_cases i
    · have h0 := congrArg Complex.re hp; simpa [π, spatialGraphProjection, euclideanGraph] using h0
    · have h1 := congrArg Complex.im hp; simpa [π, spatialGraphProjection, euclideanGraph] using h1
    · rfl
  have hu_sm : ∀ w ∈ ball (π q) r', ContDiffAt ℝ ∞ u w := fun w hw =>
    (contDiffAt_pi.mp (hσ_Y_sm w hw)) 2
  have hu_min : ∀ w ∈ ball (π q) r', MinimalGraphEquation u w :=
    embedded_actual_graph_minimal_equation d.closedEmbedding.isEmbedding d.regular d.minimal
      isOpen_ball hu_sm hu_graph
  have hσ_locInj : ∀ w ∈ ball (π q) r', LocallyInjectiveAt π (σ w) := by
    intro w hw
    have hopenM : IsOpen ((fun z => (σ z).1) '' ball (π q) r') :=
      thin_slab_horizontal_sheet_isOpen d isOpen_ball
        (continuous_subtype_val.comp_continuousOn hσ_cont) hu_sm hu_graph
    have hpre : (Subtype.val : V₀ → M) ⁻¹' ((fun z => (σ z).1) '' ball (π q) r') =
        σ '' ball (π q) r' := by
      ext v; constructor
      · rintro ⟨z, hz, hEq⟩; exact ⟨z, hz, Subtype.ext hEq⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    have hopenV : IsOpen (σ '' ball (π q) r') := hpre ▸ hopenM.preimage continuous_subtype_val
    refine ⟨σ '' ball (π q) r', hopenV.mem_nhds ⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
    rw [hσ_proj z₁ hz₁, hσ_proj z₂ hz₂] at hEq
    rw [hEq]
  have hu_slope : ∀ w ∈ ball (π q) r', ∀ v : ℂ, |fderiv ℝ u w v| ≤ (5 / 32 : ℝ) * ‖v‖ := by
    intro w hw v
    have hsh := hshift_ball w hw
    have hs_ball := (hs (shift w) hsh).1
    have hs_sm := (hs (shift w) hsh).2.2.1
    have hpos_sm := (hs (shift w) hsh).2.2.2.1
    have hpos_spd := (hs (shift w) hsh).2.2.2.2
    have hcomp_sm : ContDiffAt ℝ ∞ (s ∘ shift) w := hs_sm.comp w hshift_smooth.contDiffAt
    have hdiff_h : DifferentiableAt ℝ (s ∘ shift) w := hcomp_sm.differentiableAt (by simp)
    have hball_r : (s ∘ shift) w ∈ ball (0 : ℂ) r_g :=
      ball_subset_ball (by linarith only [hrg]) hs_ball
    have hslope := G.slope_bound (hN_unit q) hEmbV hRegV hN_perp hdiff_h hball_r v
      (verticalUnit : 𝔼) σ_sign
    have hnn := G.normal_near (hN_unit q) hB hσ (V := (verticalUnit : 𝔼)) hball_r
    have hnorm_le : ‖(verticalUnit : 𝔼) - σ_sign • N (σ w)‖ ≤ 5 / 64 := by
      have h1 : ‖(verticalUnit : 𝔼) - σ_sign • N (G.complexParameter (hN_unit q) (s (shift w)))‖ ≤
          ‖(verticalUnit : 𝔼) - σ_sign • N q‖ + 4 * B * r_g := hnn
      exact h1.trans (by linarith only [hnear, hsmall])
    have hfd_shift : fderiv ℝ shift w v = horizPlaneLift v := by
      have h1 : HasFDerivAt shift (horizPlaneLift.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ ℂ)) w :=
        horizPlaneLift.toContinuousLinearMap.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const (π q))
      rw [h1.fderiv]; rfl
    have hspd_w : ‖fderiv ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w v‖ ≤ 2 * ‖v‖ := by
      have hch : fderiv ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w =
          (fderiv ℝ (G.complexPosition (hN_unit q) ∘ s) (shift w)).comp (fderiv ℝ shift w) :=
        fderiv_comp w (hpos_sm.differentiableAt (by simp)) (hshift_smooth.differentiable (by simp) w)
      rw [hch, ContinuousLinearMap.comp_apply, hfd_shift]
      calc ‖fderiv ℝ (G.complexPosition (hN_unit q) ∘ s) (shift w) (horizPlaneLift v)‖
          ≤ 2 * ‖horizPlaneLift v‖ := hpos_spd (horizPlaneLift v)
        _ = 2 * ‖v‖ := by rw [horizPlaneLift.norm_map]
    have hu_eq_inner : u = (innerSL ℝ (verticalUnit : 𝔼)) ∘ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) := by
      funext z
      change Y (σ z).1 2 = ⟪(verticalUnit : 𝔼), coordinateToEuclidean (Y (σ z).1)⟫
      rw [real_inner_comm, inner_coordinateToEuclidean_verticalUnit]
    have hfd_u : fderiv ℝ u w v =
        ⟪fderiv ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w v, (verticalUnit : 𝔼)⟫ := by
      rw [hu_eq_inner]
      have hdiffX : DifferentiableAt ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w :=
        (hpos_sm.comp w hshift_smooth.contDiffAt).differentiableAt (by simp)
      have h1 := ((innerSL ℝ (verticalUnit : 𝔼)).hasFDerivAt.comp w hdiffX.hasFDerivAt).fderiv
      rw [h1]; simp [real_inner_comm]
    rw [hfd_u]
    calc |⟪fderiv ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w v, (verticalUnit : 𝔼)⟫|
        ≤ ‖fderiv ℝ (G.complexPosition (hN_unit q) ∘ (s ∘ shift)) w v‖ *
            ‖(verticalUnit : 𝔼) - σ_sign • N (σ w)‖ := hslope
      _ ≤ (2 * ‖v‖) * (5 / 64) :=
            mul_le_mul hspd_w hnorm_le (norm_nonneg _) (by positivity)
      _ = (5 / 32 : ℝ) * ‖v‖ := by ring
  refine ⟨σ, hσ_center, hσ_cont, hσ_proj, hσ_locInj, fun w hw => ?_⟩
  have h1 : |fderiv ℝ u w 1| ≤ 5 / 32 := by simpa using hu_slope w hw 1
  have hI : |fderiv ℝ u w I| ≤ 5 / 32 := by simpa using hu_slope w hw I
  have hsq : fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ 50 / 1024 := by
    have ha : fderiv ℝ u w 1 ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb : fderiv ℝ u w I ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
    linarith only [ha, hb]
  have hgrad : ‖utsMgGrad u w‖ ≤ 1 / 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    change fderiv ℝ u w 1 * fderiv ℝ u w 1 + fderiv ℝ u w I * fderiv ℝ u w I ≤ (1 / 3) ^ 2
    linarith only [hsq]
  exact ⟨hu_graph w hw, hu_sm w hw, hu_min w hw, by linarith only [hsq], hgrad⟩

/-! ## 4. Unconditional Vertical One-Sided Minimal Disk Estimate (Part 2) -/

private theorem vertical_one_sided_disk_estimate_unconditional :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
      let X := coordinateToEuclidean ∘ Y
      IsClosedEmbedding Y → (∀ p, RegularImmersionChart Y (chartAt ℂ p)) →
      (∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0) →
      ∀ (V : Set M) (r : ℝ), 0 < r →
        IsOpen V → MapsTo X V (ball 0 (2 * r)) →
        (∀ q ∈ frontier V, X q ∈ sphere 0 (2 * r)) →
        (∀ q ∈ frontier V, ∃ a : M, q ∈ (chartAt ℂ a).source ∧
          ∃ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v), -X q⟫ ≠ 0) →
        (∃ H : closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ V) →
        (∀ q ∈ closure V, 0 < Y q 2) →
        ∀ p ∈ V ∩ X ⁻¹' ball 0 r,
          (connectedComponentIn (V ∩ X ⁻¹' ball 0 r) p ∩ X ⁻¹' ball 0 (ε * r)).Nonempty →
          let e := chartAt ℂ p
          let D := fderiv ℝ (Y ∘ e.symm) (e p)
          let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
          ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 → ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ r⁻¹ ^ 2 := by
  classical
  obtain ⟨β₁, K₁, hβ₁_pos, hβ₁_le, hK₁_ge1, hPart1⟩ := hs_vertical_near_plane_curvature_estimate
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  set R_curv_ratio : ℝ := min (1 / 20) (β₁ / 2)
  have hRcr_pos : 0 < R_curv_ratio := lt_min (by norm_num) (half_pos hβ₁_pos)
  have hRcr_20 : R_curv_ratio ≤ 1 / 20 := min_le_left _ _
  have hRcr_β : R_curv_ratio ≤ β₁ / 2 := min_le_right _ _
  set r_g_ratio : ℝ := min (R_curv_ratio / 4) (1 / (256 * K₁))
  have hrgr_pos : 0 < r_g_ratio := lt_min (by positivity) (by positivity)
  have hrgr_curv : 4 * r_g_ratio ≤ R_curv_ratio := by
    have h := min_le_left (R_curv_ratio / 4) (1 / (256 * K₁)); linarith only [h]
  have hrgr_angle : 4 * K₁ * r_g_ratio ≤ 1 / 64 := by
    have h := min_le_right (R_curv_ratio / 4) (1 / (256 * K₁))
    have h1 := (le_div_iff₀ (by positivity : 0 < 256 * K₁)).mp h
    linarith only [h1]
  set r_lift_ratio : ℝ := r_g_ratio / 8
  have hrlr_pos : 0 < r_lift_ratio := by positivity
  set h_max_ratio : ℝ := min (β₁ / 4) (r_g_ratio / 256)
  have hhmr_pos : 0 < h_max_ratio := lt_min (by positivity) (by positivity)
  have hhmr_β : h_max_ratio ≤ β₁ / 4 := min_le_left _ _
  have hhmr_rg : h_max_ratio ≤ r_g_ratio / 256 := min_le_right _ _
  set M_chain : ℕ := Nat.ceil ((9 / 4 : ℝ) / (r_lift_ratio / 8)) + 1
  have hM_pos : 0 < M_chain := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M_chain : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : (9 / 4 : ℝ) / (r_lift_ratio / 8) < (M_chain : ℝ) := by
    have hc := Nat.le_ceil ((9 / 4 : ℝ) / (r_lift_ratio / 8))
    dsimp [M_chain]; push_cast; linarith only [hc]
  set C_H1 : ℝ := max minimalGraphSeparationHarnackConstant 1
  have hCH1_ge1 : 1 ≤ C_H1 := le_max_right _ _
  have hCH_le : minimalGraphSeparationHarnackConstant ≤ C_H1 := le_max_left _ _
  have hCH1_pow_pos : 0 < C_H1 ^ M_chain := pow_pos (lt_of_lt_of_le zero_lt_one hCH1_ge1) _
  set ε : ℝ := min (1 / 16)
    (min ((h_max_ratio / 2) / C_H1 ^ M_chain) ((1 / (64 * 870400 : ℝ)) ^ 2 / (16 * C_H1 ^ M_chain)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_16 : ε ≤ 1 / 16 := min_le_left _ _
  have hε_hmax : C_H1 ^ M_chain * ε ≤ h_max_ratio / 2 := by
    have h1 : ε ≤ (h_max_ratio / 2) / C_H1 ^ M_chain := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hCH1_pow_pos).mp h1
    linarith only [h2, mul_comm ε (C_H1 ^ M_chain)]
  have hε_curv : 16 * (C_H1 ^ M_chain * ε) ≤ (1 / (64 * 870400 : ℝ)) ^ 2 := by
    have h1 : ε ≤ (1 / (64 * 870400 : ℝ)) ^ 2 / (16 * C_H1 ^ M_chain) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * C_H1 ^ M_chain)).mp h1
    linarith only [h2, show ε * (16 * C_H1 ^ M_chain) = 16 * (C_H1 ^ M_chain * ε) by ring]
  refine ⟨ε, hε_pos, ?_⟩
  intro M _ _ _ _ Y X emb reg hmin V r hr openV mapsTo frontierOnSphere transverse closedDisk
    hHS_strict p hp hcomp_hit
  -- Build `ThinSlabVerticalDisk M Y V r 2` directly from `MapsTo X V (ball 0 (2 * r))`!
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp emb.continuous
  have hcl_ball : closure V ⊆ X ⁻¹' closedBall 0 (2 * r) :=
    closure_minimal (fun q hq => ball_subset_closedBall (mapsTo hq)) (isClosed_closedBall.preimage hXcont)
  have hslab2 : ∀ q ∈ closure V, |Y q 2| ≤ 2 * r := fun q hq => by
    have hnorm : ‖X q‖ ≤ 2 * r := mem_closedBall_zero_iff.mp (hcl_ball hq)
    have hcomp : |Y q 2| ≤ ‖X q‖ := by
      simpa [X, Real.norm_eq_abs, coordinateToEuclidean] using PiLp.norm_apply_le (X q) (2 : Fin 3)
    exact hcomp.trans hnorm
  have d : ThinSlabVerticalDisk M Y V r 2 :=
    ⟨hr, by norm_num, emb, reg, hmin, openV, mapsTo, frontierOnSphere, transverse, closedDisk, hslab2⟩
  have hHS : ∀ q ∈ closure V, 0 ≤ Y q 2 := fun q hq => (hHS_strict q hq).le
  -- Conformal disk structure on `V₀ = ⟨V, openV⟩`!
  let V₀ : TopologicalSpace.Opens M := ⟨V, openV⟩
  let YV : V₀ → Fin 3 → ℝ := fun v => Y v.1
  let π : V₀ → ℂ := fun v => spatialGraphProjection 0 1 (Y v.1)
  obtain ⟨_, S_atlas, N_V, _, _, _, _, _, _, hEmbV, _, _, hRegV, hMinV, _, hN_cont, hN_unit, hN_perp,
      hCurv_eq, hProperV, _, _⟩ := thin_slab_conformal_disk_structure d
  let _ : ChartedSpace ℂ V₀ := S_atlas
  -- Scaled radii for this `r`.
  set R_curv : ℝ := R_curv_ratio * r
  set r_g : ℝ := r_g_ratio * r
  set r_lift : ℝ := r_lift_ratio * r
  set h_max : ℝ := h_max_ratio * r
  set s_step : ℝ := r_lift / 4
  set w₀ : ℝ := C_H1 ^ M_chain * ε * r
  have hr_g_pos : 0 < r_g := mul_pos hrgr_pos hr
  have hr_lift_pos : 0 < r_lift := mul_pos hrlr_pos hr
  have hs_step_pos : 0 < s_step := by positivity
  have hs_lt_rlift : s_step < r_lift := by dsimp [s_step]; linarith only [hr_lift_pos]
  have hw₀_le_hmax : w₀ ≤ h_max := by
    have h1 : C_H1 ^ M_chain * ε * r ≤ (h_max_ratio / 2) * r := mul_le_mul_of_nonneg_right hε_hmax hr.le
    dsimp [h_max]; nlinarith only [h1, hhmr_pos, hr]
  -- Define `Good` predicate on `V₀` and local section `σ_of` for every `Good` point!
  let Good : V₀ → Prop := fun x => ‖π x‖ ≤ (17 / 16) * r ∧ YV x 2 ≤ w₀
  have hsec_exists : ∀ x : V₀, Good x →
      ∃ σ : ℂ → V₀,
        σ (π x) = x ∧
        ContinuousOn σ (ball (π x) r_lift) ∧
        (∀ w ∈ ball (π x) r_lift, π (σ w) = w) ∧
        (∀ w ∈ ball (π x) r_lift, LocallyInjectiveAt π (σ w)) ∧
        (∀ w ∈ ball (π x) r_lift,
          let u : ℂ → ℝ := fun z => Y (σ z).1 2
          Y (σ w).1 = euclideanGraph u w ∧
          ContDiffAt ℝ ∞ u w ∧
          MinimalGraphEquation u w ∧
          fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ 1 / 4 ∧
          ‖utsMgGrad u w‖ ≤ 1 / 3) := by
    intro x hx
    have hx_h : Y x.1 2 ≤ h_max := hx.2.trans hw₀_le_hmax
    have hx_norm : dist (X x.1) 0 < (11 / 10) * r := by
      rw [dist_zero_right]
      have h1 := norm_coordinateToEuclidean_le_horiz_add_vert (Y x.1)
      have hpos : 0 ≤ Y x.1 2 := hHS x.1 (subset_closure x.2)
      rw [abs_of_nonneg hpos] at h1
      have hh : Y x.1 2 ≤ (1 / 80) * r := by
        have ha : h_max ≤ (β₁ / 4) * r := mul_le_mul_of_nonneg_right hhmr_β hr.le
        nlinarith only [hx_h, ha, hβ₁_le, hr]
      have hπ : ‖π x‖ ≤ (17 / 16) * r := hx.1
      change ‖coordinateToEuclidean (Y x.1)‖ < (11 / 10) * r
      linarith only [h1, hπ, hh, hr]
    have hcurv_ball : ∀ q' : V₀, dist (coordinateToEuclidean (YV q')) (coordinateToEuclidean (YV x)) ≤ R_curv →
        surfaceCurvatureScale YV q' ≤ K₁ / r := by
      intro q' hqd
      rw [hCurv_eq q']
      have hq'_dist : dist (X q'.1) 0 < (6 / 5) * r := by
        have htri := dist_triangle (X q'.1) (X x.1) 0
        have hR20 : R_curv ≤ (1 / 20) * r := mul_le_mul_of_nonneg_right hRcr_20 hr.le
        change dist (X q'.1) (X x.1) ≤ R_curv at hqd
        linarith only [htri, hqd, hR20, hx_norm, hr]
      have hq'_h : Y q'.1 2 ≤ β₁ * r := by
        have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q'.1) (Q := Y x.1)
        change dist (X q'.1) (X x.1) ^ 2 = _ at hsq
        have hv : Y q'.1 2 - Y x.1 2 ≤ dist (X q'.1) (X x.1) := by
          nlinarith only [hsq, sq_nonneg ‖spatialGraphProjection 0 1 (Y q'.1) - spatialGraphProjection 0 1 (Y x.1)‖,
            dist_nonneg (x := X q'.1) (y := X x.1)]
        have h1 : h_max ≤ (β₁ / 4) * r := mul_le_mul_of_nonneg_right hhmr_β hr.le
        have h2 : R_curv ≤ (β₁ / 2) * r := mul_le_mul_of_nonneg_right hRcr_β hr.le
        change dist (X q'.1) (X x.1) ≤ R_curv at hqd
        nlinarith only [hv, hqd, hx_h, h1, h2, hβ₁_pos, hr]
      exact hPart1 M Y V r d hHS q'.1 q'.2 hq'_dist hq'_h
    have hsmall : 4 * (K₁ / r) * r_g ≤ 1 / 64 := by
      have h1 : 4 * (K₁ / r) * r_g = 4 * K₁ * r_g_ratio := by dsimp [r_g]; field_simp [hr.ne']
      rw [h1]; exact hrgr_angle
    have hroom_curv : 4 * r_g ≤ R_curv := by
      dsimp [r_g, R_curv]; linarith only [mul_le_mul_of_nonneg_right hrgr_curv hr.le]
    have hprop_x : IsClosed (range YV ∩ closedBall (YV x) (r / 4)) :=
      hProperV x (by positivity) (by change dist (X x.1) 0 + 2 * (r / 4) < 2 * r; linarith only [hx_norm, hr])
    have hreach_x : 8 * r_g < r / 4 := by
      have h1 : 4 * r_g ≤ (1 / 20) * r := hroom_curv.trans (mul_le_mul_of_nonneg_right hRcr_20 hr.le)
      linarith only [h1, hr]
    obtain ⟨G⟩ := local_minimal_curvature_ball_uniform_tangent_graph hEmbV hRegV hMinV
      hN_cont hN_unit hN_perp x (div_nonneg hK₁_pos.le hr.le) hr_g_pos hroom_curv
      (hsmall.trans (by norm_num)) hcurv_ball hprop_x hreach_x
    have hq_rg : YV x 2 ≤ r_g / 256 := by
      have h1 : h_max ≤ (r_g_ratio / 256) * r := mul_le_mul_of_nonneg_right hhmr_rg hr.le
      have h2 : (r_g_ratio / 256) * r = r_g / 256 := by dsimp [r_g]; ring
      exact hx_h.trans (h1.trans_eq h2)
    obtain ⟨σ_sign, hσ_sign, hnear⟩ := hs_uniformTangentGraph_nearly_horizontal
      hEmbV hRegV hN_perp (hN_unit x) (div_nonneg hK₁_pos.le hr.le) hr_g_pos hsmall G
      (fun u _ => hHS (G.parameter u).1 (subset_closure (G.parameter u).2)) hq_rg
    have hrl_eq : r_lift = r_g / 8 := by dsimp [r_lift, r_lift_ratio, r_g]; ring
    rw [hrl_eq]
    exact hs_local_horiz_graph_of_uniformTangentGraph d V₀ rfl S_atlas hEmbV hRegV hMinV
      hN_unit hN_perp (div_nonneg hK₁_pos.le hr.le) hr_g_pos hsmall G hσ_sign hnear
  let σ : V₀ → ℂ → V₀ := fun x => if hx : Good x then (hsec_exists x hx).choose else fun _ => x
  have hσ_spec : ∀ x (hx : Good x),
      σ x (π x) = x ∧
      ContinuousOn (σ x) (ball (π x) r_lift) ∧
      (∀ w ∈ ball (π x) r_lift, π (σ x w) = w) ∧
      (∀ w ∈ ball (π x) r_lift, LocallyInjectiveAt π (σ x w)) ∧
      (∀ w ∈ ball (π x) r_lift,
        let u : ℂ → ℝ := fun z => Y (σ x z).1 2
        Y (σ x w).1 = euclideanGraph u w ∧
        ContDiffAt ℝ ∞ u w ∧
        MinimalGraphEquation u w ∧
        fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ 1 / 4 ∧
        ‖utsMgGrad u w‖ ≤ 1 / 3) := fun x hx => by
    simpa only [σ, hx, ↓reduceDIte] using (hsec_exists x hx).choose_spec
  -- Extract base point `q₀ ∈ connectedComponentIn (V ∩ X⁻¹(ball 0 r)) p ∩ X⁻¹(ball 0 (ε * r))`.
  obtain ⟨q₀, hq₀_comp, hq₀_ball⟩ := hcomp_hit
  have hq₀_V : q₀ ∈ V := (connectedComponentIn_subset _ _ hq₀_comp).1
  let x₀ : V₀ := ⟨q₀, hq₀_V⟩
  let k₀ : ℂ := π x₀
  have hq₀_norm : ‖X q₀‖ < ε * r := by simpa [mem_ball, dist_zero_right] using hq₀_ball
  have hk₀_norm : ‖k₀‖ < ε * r := by
    have h1 : ‖k₀‖ ≤ ‖X q₀‖ := by
      have hsq : ‖k₀‖ ^ 2 ≤ ‖X q₀‖ ^ 2 := by
        dsimp only [X, Function.comp_apply]
        rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
          coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
        simp [k₀, π, x₀, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
        nlinarith only [sq_nonneg (Y q₀ 2)]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    exact h1.trans_lt hq₀_norm
  have hq₀_h : Y q₀ 2 < ε * r := by
    have hcomp : |Y q₀ 2| ≤ ‖X q₀‖ := by
      simpa [X, Real.norm_eq_abs, coordinateToEuclidean] using PiLp.norm_apply_le (X q₀) (2 : Fin 3)
    exact (le_abs_self _).trans_lt (hcomp.trans_lt hq₀_norm)
  let K : Set ℂ := closedBall (0 : ℂ) ((17 / 16) * r)
  have hK_conv : Convex ℝ K := convex_closedBall 0 _
  have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
  have hk₀_K : k₀ ∈ K := by
    rw [mem_closedBall_zero_iff]
    have h1 : ε * r ≤ (1 / 16) * r := mul_le_mul_of_nonneg_right hε_16 hr.le
    linarith only [hk₀_norm, h1, hr]
  have hGood₀ : Good x₀ := by
    refine ⟨mem_closedBall_zero_iff.mp hk₀_K, ?_⟩
    have hpow1 : 1 ≤ C_H1 ^ M_chain := one_le_pow₀ hCH1_ge1
    have hεr : 0 < ε * r := mul_pos hε_pos hr
    have h1 : ε * r ≤ C_H1 ^ M_chain * ε * r := by
      have h2 : 1 * (ε * r) ≤ C_H1 ^ M_chain * (ε * r) := by nlinarith only [hpow1, hεr]
      linarith only [h2, show C_H1 ^ M_chain * (ε * r) = C_H1 ^ M_chain * ε * r by ring]
    exact hq₀_h.le.trans h1
  -- Run `convex_exhaustion_lift` over `K = closedBall 0 ((17/16) * r)`!
  obtain ⟨φ, hφ_cont, hφ_good, hφ_k₀⟩ := convex_exhaustion_lift (N := V₀) (E := ℂ) (π := π)
    hK_conv hK_bdd hk₀_K rfl hs_step_pos hs_lt_rlift Good hGood₀ σ
    (fun x hx => (hσ_spec x hx).1)
    (fun x hx => (hσ_spec x hx).2.1)
    (fun x hx => (hσ_spec x hx).2.2.1)
    (fun x hx => (hσ_spec x hx).2.2.2.1)
    (fun n ψ hψ_cont hψ_lift hψ_good hψ_k₀ hψ_germ u hu => by
      -- Upgrade step via Harnack chain of fixed length `M_chain` along `[k₀, u]`!
      set A : Set ℂ := K ∩ closedBall k₀ ((n : ℝ) * s_step)
      set U : Set ℂ := thickening r_lift A
      let v : ℂ → ℝ := fun z => Y (ψ z).1 2
      have hU_open : IsOpen U := isOpen_thickening
      have hv_props : ∀ w ∈ U,
          0 < v w ∧ ContDiffAt ℝ 2 v w ∧ MinimalGraphEquation v w ∧
          fderiv ℝ v w 1 ^ 2 + fderiv ℝ v w I ^ 2 ≤ 1 / 4 := by
        intro w hw
        obtain ⟨u_a, hu_a, hdist_wa, hgerm⟩ := hψ_germ w hw
        have hga : Good (ψ u_a) := hψ_good u_a hu_a
        have hw_ball : w ∈ ball (π (ψ u_a)) r_lift := by
          rw [hψ_lift u_a (self_subset_thickening hr_lift_pos A hu_a)]
          exact mem_ball.mpr hdist_wa
        have hsp := (hσ_spec (ψ u_a) hga).2.2.2.2 w hw_ball
        have hv_eq : v =ᶠ[𝓝 w] fun z => Y (σ (ψ u_a) z).1 2 := by
          filter_upwards [hgerm] with z hz; simp [v, hz]
        refine ⟨hHS_strict (ψ w).1 (subset_closure (ψ w).2),
          (hsp.2.1.of_le (by norm_num)).congr_of_eventuallyEq hv_eq, ?_, ?_⟩
        · have hcmc : coordinateMeanCurvature (euclideanGraph v) w =
              coordinateMeanCurvature (euclideanGraph (fun z => Y (σ (ψ u_a) z).1 2)) w := by
            apply coordinateMeanCurvature_congr
            filter_upwards [hv_eq] with z hz
            ext j; fin_cases j <;> simp [euclideanGraph, hz]
          rw [← euclideanGraph_zero_mean_curvature_iff ((hsp.2.1.of_le (by norm_num)).congr_of_eventuallyEq hv_eq),
            hcmc, euclideanGraph_zero_mean_curvature_iff (hsp.2.1.of_le (by norm_num))]
          exact hsp.2.2.1
        · rw [hv_eq.fderiv_eq]; exact hsp.2.2.2.1
      have hcover_half : K ∩ closedBall k₀ ((n : ℝ) * s_step + s_step) ⊆ thickening (r_lift / 2) A :=
        convex_ball_step_subset_thickening hK_conv hk₀_K (mul_nonneg (Nat.cast_nonneg n) hs_step_pos.le)
          (half_pos hr_lift_pos) (by dsimp [s_step]; linarith only [hr_lift_pos])
      let z_pt : ℕ → ℂ := fun j => k₀ + ((j : ℝ) / (M_chain : ℝ)) • (u - k₀)
      have hz_mem : ∀ j ≤ M_chain, z_pt j ∈ K ∩ closedBall k₀ ((n : ℝ) * s_step + s_step) := by
        intro j hj
        have ht0 : 0 ≤ (j : ℝ) / (M_chain : ℝ) := by positivity
        have ht1 : (j : ℝ) / (M_chain : ℝ) ≤ 1 := (div_le_one hM_real).mpr (by exact_mod_cast hj)
        have hconv_step : Convex ℝ (K ∩ closedBall k₀ ((n : ℝ) * s_step + s_step)) :=
          hK_conv.inter (convex_closedBall k₀ _)
        have hk₀_in : k₀ ∈ K ∩ closedBall k₀ ((n : ℝ) * s_step + s_step) :=
          ⟨hk₀_K, mem_closedBall_self (by positivity)⟩
        exact hconv_step.add_smul_sub_mem hk₀_in hu ⟨ht0, ht1⟩
      have hu_dist : ‖u - k₀‖ ≤ (9 / 4) * r := by
        have huK : ‖u‖ ≤ (17 / 16) * r := mem_closedBall_zero_iff.mp hu.1
        have htri := norm_sub_le u k₀
        have hk1 : ε * r ≤ (1 / 16) * r := mul_le_mul_of_nonneg_right hε_16 hr.le
        linarith only [htri, huK, hk₀_norm, hk1, hr]
      have hchain : ∀ j ≤ M_chain, v (z_pt j) ≤ C_H1 ^ j * v k₀ := by
        intro j
        induction j with
        | zero =>
          intro _; simp [z_pt]
        | succ k ih =>
          intro hk1
          have hk : k ≤ M_chain := Nat.le_of_succ_le hk1
          have hz_th : z_pt k ∈ thickening (r_lift / 2) A := hcover_half (hz_mem k hk)
          have hball_U : closedBall (z_pt k) (r_lift / 3) ⊆ U := by
            intro w hw
            obtain ⟨a, ha, hda⟩ := mem_thickening_iff.mp hz_th
            rw [mem_thickening_iff]
            refine ⟨a, ha, ?_⟩
            have htri := dist_triangle w (z_pt k) a
            have hdw : dist w (z_pt k) ≤ r_lift / 3 := mem_closedBall.mp hw
            linarith only [htri, hdw, hda, hr_lift_pos]
          have hstep_dist : dist (z_pt (k + 1)) (z_pt k) < (r_lift / 3) / 2 := by
            rw [dist_eq_norm]
            have hdiff : z_pt (k + 1) - z_pt k = ((1 : ℝ) / (M_chain : ℝ)) • (u - k₀) := by
              dsimp only [z_pt]; rw [add_sub_add_left_eq_sub]; simp only [Complex.real_smul]; push_cast; ring
            rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
            have hlt1 : ‖u - k₀‖ / (M_chain : ℝ) < r_lift / 8 := by
              rw [div_lt_iff₀ hM_real]
              have h1 := (div_lt_iff₀ (by positivity : 0 < r_lift_ratio / 8)).mp hM_gt
              have h2 : (9 / 4 : ℝ) * r < (M_chain : ℝ) * (r_lift / 8) := by
                have hm := mul_lt_mul_of_pos_right h1 hr
                have heq : (M_chain : ℝ) * (r_lift_ratio / 8) * r = (M_chain : ℝ) * (r_lift / 8) := by
                  dsimp [r_lift]; ring
                linarith only [hm, heq]
              linarith only [hu_dist, h2]
            have heq : (M_chain : ℝ)⁻¹ * ‖u - k₀‖ = ‖u - k₀‖ / (M_chain : ℝ) := by ring
            rw [heq]; linarith only [hlt1, hr_lift_pos]
          have hzero_min : ∀ z ∈ U, MinimalGraphEquation (fun _ : ℂ => (0 : ℝ)) z := fun z _ => by
            unfold MinimalGraphEquation graphSlope
            simp
          have hzero_grad : ∀ z ∈ U,
              fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z 1 ^ 2 + fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z I ^ 2 ≤ 1 / 4 :=
            fun z _ => by simp
          have hhar := minimal_graph_separation_harnack hU_open (by positivity : 0 < r_lift / 3)
            hball_U (fun _ _ => contDiffAt_const) (fun z hz => (hv_props z hz).2.1)
            hzero_min (fun z hz => (hv_props z hz).2.2.1) hzero_grad (fun z hz => (hv_props z hz).2.2.2)
            (fun z hz => (hv_props z (hball_U (ball_subset_closedBall hz))).1)
            (mem_ball.mpr hstep_dist) (mem_ball_self (by positivity))
          simp only [sub_zero] at hhar
          have hstep_le : v (z_pt (k + 1)) ≤ C_H1 * v (z_pt k) :=
            hhar.trans (mul_le_mul_of_nonneg_right hCH_le (hv_props (z_pt k) (hball_U (mem_closedBall_self (by positivity)))).1.le)
          have hind := ih hk
          have hmul := mul_le_mul_of_nonneg_left hind (by linarith only [hCH1_ge1] : 0 ≤ C_H1)
          rw [pow_succ']
          exact hstep_le.trans (by linarith only [hmul, show C_H1 * (C_H1 ^ k * v k₀) = C_H1 * C_H1 ^ k * v k₀ by ring])
      have hzu : z_pt M_chain = u := by
        dsimp [z_pt]; rw [div_self hM_real.ne']; simp
      have hvu_le : v u ≤ w₀ := by
        have h1 := hchain M_chain le_rfl
        rw [hzu] at h1
        have hvk0 : v k₀ ≤ ε * r := by
          change Y (ψ k₀).1 2 ≤ ε * r; rw [hψ_k₀]; exact hq₀_h.le
        have h2 := mul_le_mul_of_nonneg_left hvk0 hCH1_pow_pos.le
        have h3 : C_H1 ^ M_chain * (ε * r) = w₀ := by dsimp [w₀]; ring
        linarith only [h1, h2, h3]
      refine ⟨?_, hvu_le⟩
      rw [hψ_lift u (thickening_mono (by linarith only [hr_lift_pos] : r_lift / 2 ≤ r_lift) A (hcover_half hu))]
      exact mem_closedBall_zero_iff.mp hu.1)
  -- Local agreement `φ =ᶠ[𝓝 w] σ (φ w)` on `ball 0 ((17 / 16) * r)` via `lift_eqOn_of_isPreconnected`!
  let u_glob : ℂ → ℝ := fun w => Y (φ w).1 2
  have hφ_germ : ∀ w ∈ ball (0 : ℂ) ((17 / 16) * r), φ =ᶠ[𝓝 w] σ (φ w) := by
    intro w hw
    have hwK : w ∈ K := ball_subset_closedBall hw
    have hgw : Good (φ w) := (hφ_good w hwK).2
    have hπw : π (φ w) = w := (hφ_good w hwK).1
    set δ_w : ℝ := min r_lift ((17 / 16) * r - ‖w‖)
    have hδw_pos : 0 < δ_w := lt_min hr_lift_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw))
    have hBw_sub_K : ball w δ_w ⊆ K := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      have hdz : ‖z - w‖ < (17 / 16) * r - ‖w‖ :=
        (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - w‖ < δ_w).trans_le (min_le_right _ _)
      have htri := norm_add_le (z - w) w; rw [sub_add_cancel] at htri
      linarith only [htri, hdz]
    have hBw_sub_rl : ball w δ_w ⊆ ball (π (φ w)) r_lift := by
      rw [hπw]; exact ball_subset_ball (min_le_left _ _)
    have hσw_eq : σ (φ w) w = φ w := by
      conv_lhs => arg 2; rw [← hπw]
      exact (hσ_spec (φ w) hgw).1
    have heqOn := lift_eqOn_of_isPreconnected (convex_ball w δ_w).isPreconnected
      ((hσ_spec (φ w) hgw).2.1.mono hBw_sub_rl) (hφ_cont.mono hBw_sub_K)
      (fun z hz => by rw [(hσ_spec (φ w) hgw).2.2.1 z (hBw_sub_rl hz), (hφ_good z (hBw_sub_K hz)).1])
      (fun z hz => (hσ_spec (φ w) hgw).2.2.2.1 z (hBw_sub_rl hz))
      (mem_ball_self hδw_pos) hσw_eq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδw_pos)] with z hz
    exact (heqOn hz).symm
  have hu_glob_props : ∀ w ∈ ball (0 : ℂ) ((17 / 16) * r),
      Y (φ w).1 = euclideanGraph u_glob w ∧
      ContDiffAt ℝ ∞ u_glob w ∧
      MinimalGraphEquation u_glob w ∧
      ‖utsMgGrad u_glob w‖ ≤ 1 / 3 ∧
      0 < u_glob w ∧ u_glob w ≤ w₀ := by
    intro w hw
    have hwK : w ∈ K := ball_subset_closedBall hw
    have hgw : Good (φ w) := (hφ_good w hwK).2
    have hπw : π (φ w) = w := (hφ_good w hwK).1
    have hsp := (hσ_spec (φ w) hgw).2.2.2.2 w (by rw [hπw]; exact mem_ball_self hr_lift_pos)
    have hgm := hφ_germ w hw
    have hug_eq : u_glob =ᶠ[𝓝 w] fun z => Y (σ (φ w) z).1 2 := by
      filter_upwards [hgm] with z hz; simp [u_glob, hz]
    have hsm : ContDiffAt ℝ ∞ u_glob w := hsp.2.1.congr_of_eventuallyEq hug_eq
    have hgr : Y (φ w).1 = euclideanGraph u_glob w := by
      have h1 := hsp.1
      have h0 : φ w = σ (φ w) w := hgm.self_of_nhds
      rw [h0, h1]
      ext j; fin_cases j
      · rfl
      · rfl
      · exact congrArg (fun v : V₀ => Y v.1 2) h0.symm
    have hmin : MinimalGraphEquation u_glob w := by
      have hcmc : coordinateMeanCurvature (euclideanGraph u_glob) w =
          coordinateMeanCurvature (euclideanGraph (fun z => Y (σ (φ w) z).1 2)) w := by
        apply coordinateMeanCurvature_congr
        filter_upwards [hug_eq] with z hz
        ext j; fin_cases j <;> simp [euclideanGraph, hz]
      rw [← euclideanGraph_zero_mean_curvature_iff (hsm.of_le (by norm_num)),
        hcmc, euclideanGraph_zero_mean_curvature_iff (hsp.2.1.of_le (by norm_num))]
      exact hsp.2.2.1
    have hgrad : ‖utsMgGrad u_glob w‖ ≤ 1 / 3 := by
      have hfdeq : fderiv ℝ u_glob w = fderiv ℝ (fun z => Y (σ (φ w) z).1 2) w := hug_eq.fderiv_eq
      have hgeq : utsMgGrad u_glob w = utsMgGrad (fun z => Y (σ (φ w) z).1 2) w := by
        unfold utsMgGrad; rw [hfdeq]
      rw [hgeq]; exact hsp.2.2.2.2
    exact ⟨hgr, hsm, hmin, hgrad, hHS_strict (φ w).1 (subset_closure (φ w).2), hgw.2⟩
  -- Clopen capture of `connectedComponentIn (V ∩ X⁻¹(ball 0 r)) p` inside `φ '' ball 0 ((17/16)*r)`!
  let G_img : Set M := (fun w => (φ w).1) '' ball (0 : ℂ) ((17 / 16) * r)
  have hG_open : IsOpen G_img :=
    thin_slab_horizontal_sheet_isOpen d isOpen_ball
      (continuous_subtype_val.comp_continuousOn (hφ_cont.mono ball_subset_closedBall))
      (fun w hw => (hu_glob_props w hw).2.1)
      (fun w hw => (hu_glob_props w hw).1)
  have hG_cl_eq : G_img ∩ (V ∩ X ⁻¹' ball 0 r) = ((fun w => (φ w).1) '' K) ∩ (V ∩ X ⁻¹' ball 0 r) := by
    ext m; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hm⟩; exact ⟨⟨w, ball_subset_closedBall hw, rfl⟩, hm⟩
    · rintro ⟨⟨w, hwK, rfl⟩, hm⟩
      refine ⟨⟨w, ?_, rfl⟩, hm⟩
      rw [mem_ball_zero_iff]
      have hm_r : ‖X (φ w).1‖ < r := by simpa [mem_ball, dist_zero_right] using hm.2
      have hw_le : ‖w‖ ≤ ‖X (φ w).1‖ := by
        have hπw : π (φ w) = w := (hφ_good w hwK).1
        conv_lhs => rw [← hπw]
        have hsq : ‖π (φ w)‖ ^ 2 ≤ ‖X (φ w).1‖ ^ 2 := by
          dsimp only [X, Function.comp_apply]
          rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
            coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
          nlinarith only [sq_nonneg (Y (φ w).1 2)]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      linarith only [hw_le, hm_r, hr]
  have hK_img_closed : IsClosed ((fun w => (φ w).1) '' K) :=
    (isCompact_closedBall (0 : ℂ) ((17 / 16) * r)).image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn hφ_cont) |>.isClosed
  have hp_in_G : p ∈ G_img := by
    let C : Set M := connectedComponentIn (V ∩ X ⁻¹' ball 0 r) p
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_sub : C ⊆ V ∩ X ⁻¹' ball 0 r := connectedComponentIn_subset _ _
    have hq₀_in_G : q₀ ∈ G_img := by
      refine ⟨k₀, ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have h1 : ε * r ≤ (1 / 16) * r := mul_le_mul_of_nonneg_right hε_16 hr.le
        linarith only [hk₀_norm, h1, hr]
      · exact congrArg Subtype.val hφ_k₀
    by_contra hp_not_G
    have hcov : C ⊆ G_img ∪ ((fun w => (φ w).1) '' K)ᶜ := by
      intro m hmC
      by_cases hmK : m ∈ (fun w => (φ w).1) '' K
      · left; exact ((Set.ext_iff.mp hG_cl_eq m).mpr ⟨hmK, hC_sub hmC⟩).1
      · right; exact hmK
    have h1_ne : (C ∩ G_img).Nonempty := ⟨q₀, hq₀_comp, hq₀_in_G⟩
    have h2_ne : (C ∩ ((fun w => (φ w).1) '' K)ᶜ).Nonempty := by
      refine ⟨p, mem_connectedComponentIn hp, fun hpK => hp_not_G ?_⟩
      exact ((Set.ext_iff.mp hG_cl_eq p).mpr ⟨hpK, hp⟩).1
    obtain ⟨m, hmC, hmG, hmKc⟩ := hC_conn G_img ((fun w => (φ w).1) '' K)ᶜ hG_open hK_img_closed.isOpen_compl hcov h1_ne h2_ne
    exact hmKc ((Set.ext_iff.mp hG_cl_eq m).mp ⟨hmG, hC_sub hmC⟩).1
  -- Extract `w_p ∈ ball 0 r` with `(φ w_p).1 = p`, so `ball w_p (r / 16) ⊆ ball 0 ((17/16) * r)`!
  obtain ⟨w_p, hw_p_ball, hw_p_eq⟩ := hp_in_G
  have hwp_norm : ‖w_p‖ < r := by
    have hp_r : ‖X p‖ < r := by simpa [mem_ball, dist_zero_right] using hp.2
    have hπp : π (φ w_p) = w_p := (hφ_good w_p (ball_subset_closedBall hw_p_ball)).1
    have hsq : ‖w_p‖ ^ 2 ≤ ‖X p‖ ^ 2 := by
      rw [← hπp]
      have hXeq : X p = coordinateToEuclidean (Y (φ w_p).1) := by dsimp only [X, Function.comp_apply]; rw [← hw_p_eq]
      rw [hXeq, Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
        coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp [π, spatialGraphProjection, dotProduct, Fin.sum_univ_three]
      nlinarith only [sq_nonneg (Y (φ w_p).1 2)]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hp_r
  have hBp_sub : ball w_p (r / 16) ⊆ ball (0 : ℂ) ((17 / 16) * r) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hdz : ‖z - w_p‖ < r / 16 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := norm_add_le (z - w_p) w_p; rw [sub_add_cancel] at htri
    linarith only [htri, hdz, hwp_norm]
  -- Apply `cm1_trapped_sheet_curvature_of_wall` against the flat plane `u₁ := 0`!
  have hzero_curv : ∀ z ∈ ball w_p (r / 16), chartCurvatureScale (euclideanGraph (fun _ : ℂ => (0 : ℝ))) z ≤ 0 := by
    intro z _
    have h0 : chartGaussianCurvature (euclideanGraph (fun _ : ℂ => (0 : ℝ))) z = 0 := by
      unfold chartGaussianCurvature chartScalarSecondFundamentalForm
      have hfd2 : ∀ a b : ℂ, iteratedFDeriv ℝ 2 (euclideanGraph (fun _ : ℂ => (0 : ℝ))) z ![a, b] = 0 := by
        intro a b
        let L : ℂ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => Complex.reCLM
          | ⟨1, _⟩ => Complex.imCLM
          | ⟨2, _⟩ => (0 : ℂ →L[ℝ] ℝ)
        have hlin : euclideanGraph (fun _ : ℂ => (0 : ℝ)) = L := by
          ext w j; fin_cases j <;> simp [L, euclideanGraph]
        rw [hlin]
        have h1 : fderiv ℝ (L : ℂ → (Fin 3 → ℝ)) = fun _ => L := by
          funext x; exact L.fderiv
        simp [iteratedFDeriv_two_apply, h1]
      simp [hfd2]
    unfold chartCurvatureScale
    rw [h0, neg_zero, Real.sqrt_zero]
  have hw₀_le_5376 : w₀ ≤ 5376 * (r / 16) := by
    have h1 : w₀ ≤ (1 / (64 * 870400 : ℝ)) ^ 2 * (r / 16) := by
      have h2 := mul_le_mul_of_nonneg_right hε_curv hr.le
      dsimp [w₀]; linarith only [h2]
    have h2 : (1 / (64 * 870400 : ℝ)) ^ 2 ≤ 5376 := by norm_num
    nlinarith only [h1, h2, hr]
  have hcurv_wp := cm1_trapped_sheet_curvature_of_wall (u₁ := fun _ => (0 : ℝ)) (v := u_glob)
    (a := w_p) (R := r / 16) (K₁ := 0) (w₀ := w₀)
    (by positivity) le_rfl (by positivity) hw₀_le_5376
    (fun _ _ => contDiffAt_const)
    (fun z hz => (hu_glob_props z (hBp_sub hz)).2.1)
    (fun _ _ => by unfold MinimalGraphEquation graphSlope; simp)
    (fun z hz => (hu_glob_props z (hBp_sub hz)).2.2.1)
    (fun z _ => by
      have hfd0 : fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z = 0 := fderiv_const_apply (0 : ℝ)
      unfold utsMgGrad; rw [hfd0]
      have hz0 : (⟨(0 : ℂ →L[ℝ] ℝ) 1, (0 : ℂ →L[ℝ] ℝ) I⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
      rw [hz0, norm_zero]; norm_num)
    (fun z hz => (hu_glob_props z (hBp_sub hz)).2.2.2.1)
    hzero_curv
    (fun z hz => by
      have hpz := hu_glob_props z (hBp_sub hz)
      rw [sub_zero, abs_of_pos hpz.2.2.2.2.1]
      exact hpz.2.2.2.2.2)
  have hcurv_scale_eq : chartCurvatureScale (euclideanGraph u_glob) w_p = surfaceCurvatureScale Y p := by
    have h1 := embedded_actual_graph_curvature_scale d.closedEmbedding.isEmbedding d.regular d.minimal
      isOpen_ball (fun z hz => (hu_glob_props z hz).2.1)
      (fun z hz => (hu_glob_props z hz).1) hw_p_ball
    simpa [hw_p_eq] using h1
  have hcurv_le_half : surfaceCurvatureScale Y p ≤ (1 / 2) / r := by
    rw [← hcurv_scale_eq]
    have hrat : w₀ / (r / 16) ≤ (1 / (64 * 870400 : ℝ)) ^ 2 := by
      have h1 : w₀ / (r / 16) = 16 * (C_H1 ^ M_chain * ε) := by dsimp [w₀]; field_simp [hr.ne']
      rw [h1]; exact hε_curv
    have hrt : Real.sqrt (w₀ / (r / 16)) ≤ 1 / (64 * 870400 : ℝ) :=
      (Real.sqrt_le_sqrt hrat).trans_eq (Real.sqrt_sq (by norm_num))
    have h1 : 1792 * (0 : ℝ) + 870400 * Real.sqrt (w₀ / (r / 16)) / (r / 16) ≤ (1 / 4) / r := by
      have ha : 870400 * Real.sqrt (w₀ / (r / 16)) ≤ 1 / 64 := by linarith only [hrt]
      have hb : 870400 * Real.sqrt (w₀ / (r / 16)) / (r / 16) ≤ (1 / 64) / (r / 16) :=
        div_le_div_of_nonneg_right ha (by positivity)
      have hc : (1 / 64 : ℝ) / (r / 16) = (1 / 4) / r := by field_simp [hr.ne']; ring
      linarith only [hb, hc]
    have h42 : (1 / 4 : ℝ) / r ≤ (1 / 2) / r := div_le_div_of_nonneg_right (by norm_num) hr.le
    linarith only [hcurv_wp, h1, h42]
  -- Convert `surfaceCurvatureScale Y p ≤ (1/2) / r` to `‖N u‖² + ‖N v‖² ≤ r⁻¹²`!
  have hhs := thin_slab_hs_bound_of_curvature_scale reg hmin hcurv_le_half
  intro e D N u_v v_v uu vv uv
  have hbd := hhs u_v v_v uu vv uv
  have hrew : (2 * ((1 / 2) / r)) ^ 2 = r⁻¹ ^ 2 := by field_simp [hr.ne']
  simpa only [hrew] using hbd

/-! ## 5. General Frame-Free Unconditional `OneSidedEmbeddedMinimalDiskEstimate` -/

/-- **Unconditional Colding–Minicozzi IV Theorem 0.2** (`OneSidedEmbeddedMinimalDiskEstimate`),
with zero `TraceData` and pure axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem paper_unconditional_one_sided_disk_estimate :
    OneSidedEmbeddedMinimalDiskEstimate := by
  obtain ⟨ε, hε, vert⟩ := vertical_one_sided_disk_estimate_unconditional
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ Y X emb reg min V c n r rp unit op contained edge transverse disk above p hp hit
  obtain ⟨T, ortho, _, movedEmb, movedReg, movedMin, radius, height, radial, speed⟩ :=
    regular_minimal_surface_vertical_frame Y emb reg min c n unit
  let C := surfaceCartesianEquiv c
  let b := -T C
  let W := fun q : M => b + T (Y q)
  let Z := coordinateToEuclidean ∘ W
  have derivative (a : M) (z v : ℂ) :
      fderiv ℝ (W ∘ (chartAt ℂ a).symm) z v = T (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) z v) := by
    change fderiv ℝ (fun w => b + (T ∘ (Y ∘ (chartAt ℂ a).symm)) w) z v = _
    rw [fderiv_const_add, T.comp_fderiv]
    rfl
  have cut (q : M) (hq : q ∈ frontier V) :
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (W ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -Z q⟫ ≠ 0 := by
    obtain ⟨a, ha, v, hv⟩ := transverse q hq
    refine ⟨a, ha, v, ?_⟩
    rw [radial]
    exact hv
  have hset_eq : V ∩ Z ⁻¹' ball 0 r = V ∩ X ⁻¹' ball c r := by
    ext q; simp only [mem_inter_iff, mem_preimage, mem_ball]; rw [radius q]
  have hpZ : p ∈ V ∩ Z ⁻¹' ball 0 r := hset_eq.symm ▸ hp
  have hitZ : (connectedComponentIn (V ∩ Z ⁻¹' ball 0 r) p ∩ Z ⁻¹' ball 0 (ε * r)).Nonempty := by
    obtain ⟨q₀, hq₀c, hq₀b⟩ := hit
    refine ⟨q₀, ?_, ?_⟩
    · rw [hset_eq]; exact hq₀c
    · exact mem_ball.mpr ((radius q₀).trans_lt (mem_ball.mp hq₀b))
  have raw := vert M W movedEmb movedReg movedMin V r rp op
    (fun q hq => mem_ball.mpr ((radius q).trans_lt (contained hq)))
    (fun q hq => mem_sphere.mpr ((radius q).trans (edge q hq)))
    cut disk
    (fun q hq => by
      change 0 < (fun q => -T (surfaceCartesianEquiv c) + T (Y q)) q 2
      rw [height q]
      exact above q hq)
    p hpZ hitZ
  intro e D N u v uu vv uv
  have hs := raw u v (by simpa only [derivative, ortho] using uu)
    (by simpa only [derivative, ortho] using vv)
    (by simpa only [derivative, ortho] using uv)
  change ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) u‖ ^ 2 +
    ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) v‖ ^ 2 ≤
      r⁻¹ ^ 2 at hs
  rw [speed, speed] at hs
  exact hs

end TwoAxisHelicoid.Paper
