import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Track A2-5e: Exterior Slab Regularity, Closed Flat-Plane Families, and Flat-Leaf Upgrading

Builds directly on `TwoAxisSlabExteriorAndFlatClosure` (Module 9c), `TwoAxisSlabFoliationOfFlatPlane`
(Module 8), `TwoAxisSingularDiskPlane` (Module 2), and `PaperSinglePlanarLeafFillsPlane` (pure 3
standard axioms, zero `TraceData`).

Exports:
1. `horizontal_flat_plane_axis_singular` & `x1_flat_plane_axis_singular`:
   every flat blowdown plane `IsFlatBlowdownPlane A e3 c` (resp. `e1`) has its axis intersection
   `![0, 0, c]` (resp. `![c, 0, 0]`) in `S` (for ALL `c : ℝ`, including `c = 0`).
2. `horizontal_two_planes_exterior_regular` & `x1_two_planes_exterior_regular`:
   given ANY two distinct nonzero parallel flat blowdown planes `c₁ < c₂`, there is a universal
   constant `M_slab > 0` such that EVERY point `p : E3` whose transverse radius `ρ` from the
   corresponding axis satisfies `M_slab * max |p_axis - c₁| |p_axis - c₂| < ρ` (in particular,
   every point in the closed slab `[c₁, c₂]` with `M_slab * (c₂ - c₁) < ρ`, and also every point
   close to both `c₁` and `c₂` outside the slab) is regular (`p ∉ S`) with quantitative dilated
   curvature bound `≤ 30 / ρ` in a neighborhood of `p`.
3. `horizontal_slab_singular_cylinder_bound` & `x1_slab_singular_cylinder_bound`:
   all singular points `p ∈ S` in the closed slab `[c₁, c₂]` lie inside the bounded cylinder
   `ρ ≤ M_slab * (c₂ - c₁)`.
4. `flat_horizontal_planes_isClosed` & `flat_x1_planes_isClosed`:
   the sets `{c : ℝ | IsFlatBlowdownPlane A e3 c}` and `{c : ℝ | IsFlatBlowdownPlane A e1 c}`
   are closed in `ℝ`.
5. `single_flat_leaf_isFlatBlowdownPlane_of_countable_slice`:
   any flat regular leaf `A.leaf x` whose affine plane meets `S` in a countable set upgrades to
   a full `IsFlatBlowdownPlane A n₀ ⟪x, n₀⟫`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

private lemma e1_norm_eq_one_9e : ‖e1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e1, norm_coord_sq]; norm_num

private lemma e3_norm_eq_one_9e : ‖e3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e3, norm_coord_sq]; norm_num

private lemma inner_e1_eq_9e (y : E3) : ⟪y, e1⟫ = y 0 := by
  rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]

private lemma inner_e3_eq_9e (y : E3) : ⟪y, e3⟫ = y 2 := by
  rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]

private lemma isClosed_L_of_outside_9e {s : PaperSurface} {a : ℕ → ℝ} {L : Set E3}
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    IsClosed L := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V, hV, hV_out⟩ := outside x hx
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hV
  refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun y hy hyL => ?_
  have hVy : V ∈ 𝓝 y := Filter.mem_of_superset (hU_open.mem_nhds hy) hU_sub
  have hhit : ∀ᶠ n in atTop, ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V :=
    hits y hyL V hVy
  obtain ⟨n, hno, q, hq⟩ := (hV_out.and hhit).exists
  exact hno q hq

/-! ### Part 1: Axis Singularity on Every Flat Plane -/

/-- Every horizontal flat blowdown plane `IsFlatBlowdownPlane A e3 c` (including `c = 0`)
meets `S` at `(0, 0, c)`. -/
theorem horizontal_flat_plane_axis_singular
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e3 c) :
    coordinateToEuclidean ![0, 0, c] ∈ S := by
  by_cases hc : c = 0
  · subst hc
    have h0eq : coordinateToEuclidean (![0, 0, 0] : Fin 3 → ℝ) = (0 : E3) := by
      ext j; fin_cases j <;> rfl
    rw [h0eq]
    exact origin_in_blowdown_singular_set s horizontal vertical A.positive shrinks regular
  · have hS := horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc hflat
    have hmem : coordinateToEuclidean ![0, 0, c] ∈ S ∩ {y : E3 | y 2 = c} := by
      rw [hS]; exact mem_singleton _
    exact hmem.1

/-- Every `x₁`-flat blowdown plane `IsFlatBlowdownPlane A e1 c` (including `c = 0`)
meets `S` at `(c, 0, 0)`. -/
theorem x1_flat_plane_axis_singular
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e1 c) :
    coordinateToEuclidean ![c, 0, 0] ∈ S := by
  by_cases hc : c = 0
  · subst hc
    have h0eq : coordinateToEuclidean (![0, 0, 0] : Fin 3 → ℝ) = (0 : E3) := by
      ext j; fin_cases j <;> rfl
    rw [h0eq]
    exact origin_in_blowdown_singular_set s horizontal vertical A.positive shrinks regular
  · have hS := x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc hflat
    have hmem : coordinateToEuclidean ![c, 0, 0] ∈ S ∩ {y : E3 | y 0 = c} := by
      rw [hS]; exact mem_singleton _
    exact hmem.1


/-- **No Closed Regular Leaf-Saturated Subset in Any Halfspace**:
for ANY unit normal `n₀` and ANY `c₀ : ℝ` (positive, zero, or negative), a blowdown of a
normalized two-axis `PaperSurface` (whose singular set misses `x2Axis \ {0}`) CANNOT contain a
nonempty closed leaf-saturated regular subset `F ⊆ L \ S` lying in `{y | c₀ ≤ ⟪y, n₀⟫}`!
(Proof: Module 9b produces a flat plane `{⟪y, n₀⟫ = h₀} ⊆ F`; Module 8 classifies `n₀ ∈ {±e₁, ±e₂, ±e₃}`;
and `horizontal_flat_plane_axis_singular` / `x1_flat_plane_axis_singular` / `origin_in_blowdown_singular_set`
force a singular point inside `{⟪y, n₀⟫ = h₀} ⊆ F ⊆ L \ S`, contradiction!) -/
theorem no_closed_regular_leaf_saturated_subset_in_any_halfspace
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hNoX2Sing : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_closed : IsClosed F)
    (hF_reg : F ⊆ L \ S) (hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hF_half : ∀ y ∈ F, c₀ ≤ ⟪y, n₀⟫) :
    False := by
  obtain ⟨h₀, _, hflat, hP_sub⟩ :=
    closed_regular_subset_halfspace_contains_plane A hF_ne hF_reg hF_closed hF_sat hn₀ hF_half
  have h0S : (0 : E3) ∈ S :=
    origin_in_blowdown_singular_set s horizontal vertical A.positive shrinks regular
  rcases flat_plane_normal_discrete_axes cm s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hflat with rfl | rfl | rfl | rfl | rfl | rfl
  · have hpS : coordinateToEuclidean ![h₀, 0, 0] ∈ S :=
      x1_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hflat
    have hpF : coordinateToEuclidean ![h₀, 0, 0] ∈ F :=
      hP_sub (by change ⟪coordinateToEuclidean ![h₀, 0, 0], e1⟫ = h₀; rw [inner_e1_eq_9e]; rfl)
    exact (hF_reg hpF).2 hpS
  · have hflat' : IsFlatBlowdownPlane A e1 (-h₀) := by
      simpa using flat_plane_neg_normal A hflat
    have hpS : coordinateToEuclidean ![-h₀, 0, 0] ∈ S :=
      x1_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hflat'
    have hpF : coordinateToEuclidean ![-h₀, 0, 0] ∈ F :=
      hP_sub (by
        change ⟪coordinateToEuclidean ![-h₀, 0, 0], -e1⟫ = h₀
        rw [inner_neg_right, inner_e1_eq_9e]; change -(-h₀) = h₀; ring)
    exact (hF_reg hpF).2 hpS
  · by_cases hh0 : h₀ = 0
    · subst hh0
      have h0F : (0 : E3) ∈ F := hP_sub (by simp)
      exact (hF_reg h0F).2 h0S
    · rcases flat_plane_nonzero_normal_x1_or_x3 cm s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hNoX2Sing hh0 hflat with h | h | h | h
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e1, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e1, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e3, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e3, e2] at h1
  · by_cases hh0 : h₀ = 0
    · subst hh0
      have h0F : (0 : E3) ∈ F := hP_sub (by simp)
      exact (hF_reg h0F).2 h0S
    · rcases flat_plane_nonzero_normal_x1_or_x3 cm s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hNoX2Sing hh0 hflat with h | h | h | h
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e1, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e1, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e3, e2] at h1
      · have h1 := congrArg (fun v : E3 => v 1) h; simp [e3, e2] at h1
  · have hpS : coordinateToEuclidean ![0, 0, h₀] ∈ S :=
      horizontal_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hflat
    have hpF : coordinateToEuclidean ![0, 0, h₀] ∈ F :=
      hP_sub (by change ⟪coordinateToEuclidean ![0, 0, h₀], e3⟫ = h₀; rw [inner_e3_eq_9e]; rfl)
    exact (hF_reg hpF).2 hpS
  · have hflat' : IsFlatBlowdownPlane A e3 (-h₀) := by
      simpa using flat_plane_neg_normal A hflat
    have hpS : coordinateToEuclidean ![0, 0, -h₀] ∈ S :=
      horizontal_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hflat'
    have hpF : coordinateToEuclidean ![0, 0, -h₀] ∈ F :=
      hP_sub (by
        change ⟪coordinateToEuclidean ![0, 0, -h₀], -e3⟫ = h₀
        rw [inner_neg_right, inner_e3_eq_9e]; change -(-h₀) = h₀; ring)
    exact (hF_reg hpF).2 hpS

/-! ### Part 1b: Public Compact-Disk Rotated Graph Lift -/

private lemma utg_dist_le_two_proj {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r : ℝ}
    (G : UniformTangentGraph Y N p B r) (hunit_p : ‖N p‖ = 1)
    (hemb : IsEmbedding Y) (hreg : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (hB : 0 ≤ B) {V : E3} (hV : ‖V‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (htilt : ‖V - σ • N p‖ + 4 * B * r ≤ 1 / 4)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    let X₁ := G.complexPosition hunit_p z₁
    let X₂ := G.complexPosition hunit_p z₂
    ‖X₁ - X₂‖ ≤ 2 * ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ := by
  intro X₁ X₂
  let φ : ℝ → ℝ := fun τ => ⟪G.complexPosition hunit_p (z₂ + τ • (z₁ - z₂)), V⟫
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₂ + τ • (z₁ - z₂) ∈ ball (0 : ℂ) r := by
    intro τ hτ
    have hconv : z₂ + τ • (z₁ - z₂) = (1 - τ) • z₂ + τ • z₁ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hconv]
    exact (convex_ball (0 : ℂ) r) hz₂ hz₁ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫ τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ => z₂ + t • (z₁ - z₂)) (z₁ - z₂) τ := by
      simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (z₁ - z₂)).const_add z₂
    have hX_d := ((G.complexPosition_smooth hunit_p (hseg τ hτ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (innerSL ℝ V).hasFDerivAt.comp (z₂ + τ • (z₁ - z₂)) hX_d
    have hd := hcomp.comp_hasDerivAt τ hline
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm] using hd
  have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv φ τ‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro τ hτ
    rw [(hφ_deriv τ hτ).deriv, Real.norm_eq_abs]
    have hmem := hseg τ hτ
    have hsb := G.slope_bound hunit_p hemb hreg hperp (h := id) differentiableAt_id hmem (z₁ - z₂) V σ
    have hspd := G.complexPosition_speed hunit_p hmem (z₁ - z₂)
    have hnnear := G.normal_near hunit_p hB (V := V) hσ hmem
    have hsp_eq : fderiv ℝ (G.complexPosition hunit_p ∘ id) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) =
        fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) := rfl
    rw [hsp_eq] at hsb
    have h1 : ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ ≤ 1 / 4 :=
      hnnear.trans htilt
    calc |⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫|
        ≤ ‖fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂)‖ *
            ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ := hsb
      _ ≤ (2 * ‖z₁ - z₂‖) * (1 / 4) := mul_le_mul hspd h1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun τ hτ => (hφ_deriv τ hτ).differentiableAt) hφ_bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = ⟪X₁, V⟫ := by dsimp [φ, X₁]; simp
  have hφ0 : φ 0 = ⟪X₂, V⟫ := by dsimp [φ, X₂]; simp
  rw [hφ1, hφ0, ← inner_sub_left, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
  have hz_le : ‖z₁ - z₂‖ ≤ ‖X₁ - X₂‖ := by
    let e := normalReferencePlaneCoordinates hunit_p
    have h1 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - coordinateToEuclidean (Y p)) = e z₁ :=
      G.projection (e z₁) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₁)
    have h2 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₂ - coordinateToEuclidean (Y p)) = e z₂ :=
      G.projection (e z₂) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₂)
    have hsub : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂) = e z₁ - e z₂ := by
      have heq : X₁ - X₂ = (X₁ - coordinateToEuclidean (Y p)) - (X₂ - coordinateToEuclidean (Y p)) := by abel
      rw [heq, map_sub, h1, h2]
    calc ‖z₁ - z₂‖ = ‖e (z₁ - z₂)‖ := (e.norm_map _).symm
      _ = ‖e z₁ - e z₂‖ := by rw [map_sub]
      _ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂)‖ := by rw [hsub]
      _ ≤ ‖X₁ - X₂‖ := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le (X₁ - X₂)
  have hdecomp : X₁ - X₂ = ((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) +
      ⟪X₁ - X₂, V⟫ • V := by
    rw [normalReferencePlane_projection hV]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm]; abel
  have hnorm_le : ‖X₁ - X₂‖ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ +
      |⟪X₁ - X₂, V⟫| := by
    calc ‖X₁ - X₂‖
        = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) + ⟪X₁ - X₂, V⟫ • V‖ := by
            conv_lhs => rw [hdecomp]
      _ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + ‖⟪X₁ - X₂, V⟫ • V‖ :=
            norm_add_le _ _
      _ = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + |⟪X₁ - X₂, V⟫| := by
            rw [norm_smul, Real.norm_eq_abs, hV, mul_one]
  linarith

/-- Any continuous map from a preconnected set `U` into `M` that starts on a `UniformTangentGraph`
sheet `G.parameter '' ball 0 r'` and stays spatially within `< r'` of `Y p` remains on that sheet
throughout `U`. -/
private lemma connected_image_subset_utg {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r r' : ℝ}
    (G : UniformTangentGraph Y N p B r) (hemb : IsEmbedding Y)
    (hreg : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) (hunit : ‖N p‖ = 1)
    (_hr'_pos : 0 < r') (hr'_le : r' ≤ r)
    {U : Set α} (hU_conn : IsPreconnected U) {γ : α → M} (hγ_cont : ContinuousOn γ U)
    {a₀ : α} (ha₀ : a₀ ∈ U) (hstart : γ a₀ ∈ G.parameter '' ball (0 : normalReferencePlane (N p)) r')
    (hclose : ∀ a ∈ U, dist (coordinateToEuclidean (Y (γ a))) (coordinateToEuclidean (Y p)) < r') :
    ∀ a ∈ U, γ a ∈ G.parameter '' ball (0 : normalReferencePlane (N p)) r' := by
  let K₁ := normalReferencePlane (N p)
  let P₁ := K₁.orthogonalProjectionOnto
  let G' : UniformTangentGraph Y N p B r' := G.restrict hr'_le
  let W : Set M := G.parameter '' ball (0 : K₁) r'
  have hW_eq : W = G'.parameter '' ball (0 : K₁) r' := rfl
  have hW_open : IsOpen W := hW_eq ▸ G'.parameter_image_isOpen hemb hreg hunit
  let α_proj : α → K₁ := fun a => P₁ (coordinateToEuclidean (Y (γ a)) - coordinateToEuclidean (Y p))
  have hα_cont : ContinuousOn α_proj U :=
    P₁.continuous.comp_continuousOn
      ((coordinateToEuclidean.continuous.comp_continuousOn (hemb.continuous.comp_continuousOn hγ_cont)).sub
        continuousOn_const)
  have hα_ball : ∀ a ∈ U, α_proj a ∈ ball (0 : K₁) r' := fun a ha => by
    rw [mem_ball_zero_iff]
    exact (K₁.norm_orthogonalProjectionOnto_apply_le _).trans_lt (by simpa [dist_eq_norm] using hclose a ha)
  let Fz : α → E3 := fun a =>
    coordinateToEuclidean (Y (G.parameter (α_proj a))) - coordinateToEuclidean (Y (γ a))
  have hFz_cont : ContinuousOn Fz U :=
    (coordinateToEuclidean.continuous.comp_continuousOn
      (hemb.continuous.comp_continuousOn
        ((G.continuous.mono (ball_subset_ball hr'_le)).comp hα_cont hα_ball))).sub
      (coordinateToEuclidean.continuous.comp_continuousOn (hemb.continuous.comp_continuousOn hγ_cont))
  have hmemW : ∀ a ∈ U, γ a ∈ W ↔ Fz a = 0 := fun a ha => by
    constructor
    · rintro ⟨u, hu, hgu⟩
      have hα_eq : α_proj a = u := by
        dsimp [α_proj]; rw [← hgu]; exact G.projection u (ball_subset_ball hr'_le hu)
      dsimp [Fz]; rw [hα_eq, hgu, sub_self]
    · intro h0
      have hXeq : coordinateToEuclidean (Y (G.parameter (α_proj a))) = coordinateToEuclidean (Y (γ a)) :=
        sub_eq_zero.mp h0
      have hYeq : Y (G.parameter (α_proj a)) = Y (γ a) := by
        have := congrArg surfaceCartesianEquiv hXeq
        simpa only [surfaceCartesian_toEuclidean] using this
      exact ⟨α_proj a, hα_ball a ha, hemb.injective hYeq⟩
  let u_sub : Set U := {x : U | γ x.1 ∈ W}
  have hu_open : IsOpen u_sub :=
    hW_open.preimage (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
  have hu_closed : IsClosed u_sub := by
    have heq : u_sub = (fun x : U => Fz x.1) ⁻¹' {0} := by
      ext ⟨a, ha⟩; exact hmemW a ha
    rw [heq]; exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hFz_cont)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU_conn
  rcases isClopen_iff.mp ⟨hu_closed, hu_open⟩ with hempty | huniv
  · exfalso
    have h0 : (⟨a₀, ha₀⟩ : U) ∈ u_sub := hstart
    rw [hempty] at h0; exact h0
  · intro a ha
    have hmem : (⟨a, ha⟩ : U) ∈ u_sub := huniv ▸ mem_univ _
    exact hmem

set_option maxHeartbeats 1200000 in
/-- Uniform normal closeness + curvature bound near a regular compact flat disk `K ⊆ L \ S`,
producing an actual smooth graph `(Φ, g)` of `a n • s.position` over `ball w₀ R_disk` rotated by
`T` (`T` orthogonal with `T⁻¹ e₃ = n₀`), staying within `η` of height `c`! -/
theorem regular_rotated_graph_on_compact_disk
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v)
    (w₀ : ℂ) (c R_disk η : ℝ) (hR_pos : 0 < R_disk) (hη_pos : 0 < η)
    (hK_reg : ∀ w ∈ closedBall w₀ R_disk,
      coordinateToEuclidean (T.symm ![w.re, w.im, c]) ∈ L \ S)
    (hK_tan : ∀ w ∈ closedBall w₀ R_disk,
      ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c])),
        ∀ v ∈ A.tangentPlane z, (T v) 2 = 0) :
    ∀ᶠ n in (l : Filter ℕ), ∃ (Φ : ℂ → s.carrier) (g : ℂ → ℝ),
      ContinuousOn Φ (ball w₀ R_disk) ∧
      (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ g w) ∧
      (∀ w ∈ ball w₀ R_disk, |g w - c| ≤ η) ∧
      (∀ w ∈ ball w₀ R_disk, T (a n • s.position (Φ w)) = ![w.re, w.im, g w]) := by
  classical
  let nT : E3 := coordinateToEuclidean (T.symm ![0, 0, 1])
  have hT_dot_symm (u v : Fin 3 → ℝ) : T.symm u ⬝ᵥ T.symm v = u ⬝ᵥ v := by
    have h1 := hT_orth (T.symm u) (T.symm v)
    rw [T.apply_symm_apply, T.apply_symm_apply] at h1; exact h1.symm
  have hT_norm (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
    exact hT_orth v v
  have hnT_unit : ‖nT‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    change T.symm ![0, 0, 1] ⬝ᵥ T.symm ![0, 0, 1] = 1 ^ 2
    rw [hT_dot_symm]
    simp [dotProduct, Fin.sum_univ_three]
  have hinner_nT (v : Fin 3 → ℝ) : ⟪coordinateToEuclidean v, nT⟫ = T v 2 := by
    rw [inner_eq_dot]
    have h1 := hT_orth v (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    simpa [nT, dotProduct, Fin.sum_univ_three, mul_comm] using h1.symm
  let emb : ℂ → E3 := fun w => coordinateToEuclidean (T.symm ![w.re, w.im, c])
  have hemb_cont : Continuous emb :=
    coordinateToEuclidean.continuous.comp (T.symm.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact Complex.continuous_re
      · exact Complex.continuous_im
      · exact continuous_const))
  let K : Set E3 := emb '' closedBall w₀ R_disk
  have hK_comp : IsCompact K := (isCompact_closedBall w₀ R_disk).image hemb_cont
  -- Step 1: Uniform curvature bound `B ≥ 1` on a `δ_K`-neighborhood of `K`!
  have hB_unif : ∃ δ_K > 0, ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := by
    have hcov : ∀ x ∈ K, ∃ r > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ ball x r →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨V, hV, B, hB⟩ := regular (emb w) (hK_reg w hw).2
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hV
      exact ⟨r, hr, B, hB.mono fun n hn q hq => hn q (hrs hq)⟩
    choose r hr B_loc hB_loc using fun x : K => hcov x.1 x.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : K => ball x.1 (r x / 2))
      (fun _ => isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩)
    have ht_ne : t.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := ht ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩
      simp [hempty] at h0
    let δ_K : ℝ := t.inf' ht_ne (fun x => r x / 2)
    have hδ_pos : 0 < δ_K := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hr x)
    let B : ℝ := max 1 (t.sup' ht_ne B_loc)
    have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hall : ∀ᶠ n in atTop, ∀ x ∈ t, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ ball x.1 (r x) →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B_loc x :=
      t.eventually_all.mpr fun x _ => hB_loc x
    refine ⟨δ_K, hδ_pos, B, hB_ge1, hall.mono fun n hn q ⟨x, hxK, hqx⟩ => ?_⟩
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hxK)
    have hδ_le : δ_K ≤ r y / 2 := Finset.inf'_le (fun z => r z / 2) hyt
    have hqy : a n • coordinateToEuclidean (s.position q) ∈ ball y.1 (r y) := by
      rw [mem_ball]; linarith [dist_triangle (a n • coordinateToEuclidean (s.position q)) x y.1,
        mem_ball.mp hxy]
    exact (hn y hyt q hqy).trans ((Finset.le_sup' B_loc hyt).trans (le_max_right 1 _))
  obtain ⟨δ_K, hδK_pos, B, hB_ge1, hB_ev⟩ := hB_unif
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  -- Step 2: Uniform normal closeness near `K` for ANY positive slope tolerance `τ > 0`!
  have hN_unif_any : ∀ τ > 0, ∃ δ_N > 0, δ_N ≤ δ_K / 2 ∧ ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_N) →
        coreNormalDistance (N q) nT < τ := by
    intro τ hτ
    by_contra hno
    push Not at hno
    have hbad_ev (m : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier, ∃ x ∈ K,
        dist (a n • coordinateToEuclidean (s.position q)) x < min (δ_K / 2) (1 / ((m : ℝ) + 1)) ∧
        τ ≤ coreNormalDistance (N q) nT := by
      have h1 := hno (min (δ_K / 2) (1 / ((m : ℝ) + 1))) (lt_min (half_pos hδK_pos) (by positivity))
        (min_le_left _ _)
      exact h1.mono fun n ⟨q, ⟨x, hxK, hdx⟩, hτq⟩ =>
        ⟨q, x, hxK, hdx, hτq⟩
    let good (n m : ℕ) : Prop := ∃ q : s.carrier, ∃ x ∈ K,
      dist (a n • coordinateToEuclidean (s.position q)) x < min (δ_K / 2) (1 / ((m : ℝ) + 1)) ∧
      τ ≤ coreNormalDistance (N q) nT
    have hhit_w0 : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ (univ : Set E3) :=
      hfiner (hits (emb w₀) (hK_reg w₀ (mem_closedBall_self hR_pos.le)).1 univ univ_mem)
    obtain ⟨n_ex, q_def, _⟩ := hhit_w0.exists
    let pick (n : ℕ) : s.carrier × E3 :=
      if h : ∃ m ≤ n, good n m then
        let S_n := (Finset.range (n + 1)).filter (good n)
        have hSn_ne : S_n.Nonempty := by
          obtain ⟨m, hmn, hgm⟩ := h
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgm⟩⟩
        let hgm₀ : good n (S_n.max' hSn_ne) := (Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2
        (hgm₀.choose, hgm₀.choose_spec.choose)
      else (q_def, emb w₀)
    let q_seq (n : ℕ) : s.carrier := (pick n).1
    let x_near (n : ℕ) : E3 := (pick n).2
    have hx_near_K (n : ℕ) : x_near n ∈ K := by
      dsimp [x_near, pick]
      split_ifs with h
      · exact ((Finset.mem_filter.mp (Finset.max'_mem ((Finset.range (n + 1)).filter (good n)) _)).2).choose_spec.choose_spec.1
      · exact ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩
    have hpair_close : ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ),
        dist (a n • coordinateToEuclidean (s.position (q_seq n))) (x_near n) < ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      filter_upwards [hbad_ev M, hfiner (eventually_ge_atTop M)] with n hnM hge
      have hex : ∃ m ≤ n, good n m := ⟨M, hge, hnM⟩
      let S_n := (Finset.range (n + 1)).filter (good n)
      have hSn_ne : S_n.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩⟩
      let m₀ := S_n.max' hSn_ne
      have hM_le : M ≤ m₀ := Finset.le_max' S_n M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩)
      have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose_spec.2.1
      have hq_eq : q_seq n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
        dsimp [q_seq, pick]; simp only [hex, ↓reduceDIte]
      have hx_eq : x_near n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose := by
        dsimp [x_near, pick]; simp only [hex, ↓reduceDIte]
      rw [hq_eq, hx_eq]
      have h1 : (1 : ℝ) / ((m₀ : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
      exact hspec.trans_le ((min_le_right _ _).trans (h1.trans hM.le))
    have hq_bad : ∀ᶠ n in (l : Filter ℕ), τ ≤ coreNormalDistance (N (q_seq n)) nT := by
      filter_upwards [hbad_ev 0] with n hn0
      have hex : ∃ m ≤ n, good n m := ⟨0, Nat.zero_le n, hn0⟩
      let S_n := (Finset.range (n + 1)).filter (good n)
      have hSn_ne : S_n.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn0⟩⟩
      have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec.choose_spec.2.2
      have hq_eq : q_seq n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
        dsimp [q_seq, pick]; simp only [hex, ↓reduceDIte]
      rw [hq_eq]; exact hspec
    obtain ⟨x_lim, hx_lim_K, hx_lim_tend⟩ := hK_comp.ultrafilter_le_nhds (l.map x_near)
      (by rw [Filter.le_principal_iff]; exact Filter.mem_map.mpr (Filter.Eventually.of_forall hx_near_K))
    have hq_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (q_seq n))) (l : Filter ℕ) (𝓝 x_lim) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hpair_close (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (show Tendsto x_near (l : Filter ℕ) (𝓝 x_lim) from hx_lim_tend)
          (ε / 2) (half_pos hε)] with n hdx hxnear
      linarith [dist_triangle (a n • coordinateToEuclidean (s.position (q_seq n))) (x_near n) x_lim]
    obtain ⟨w_lim, hw_lim, rfl⟩ := hx_lim_K
    have hx_reg : emb w_lim ∈ L \ S := hK_reg w_lim hw_lim
    obtain ⟨σ, hσ, hN_tend⟩ := regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside
      hx_reg hq_lim
    -- Identify `n_x := euclideanUnitChartNormal (A.patches (emb w_lim) hx_reg).position 0` with `±nT`!
    let P_lim := A.patches (emb w_lim) hx_reg
    let n_x : E3 := euclideanUnitChartNormal P_lim.position 0
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hD_inj : Injective (coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ P_lim.position 0)) :=
      surfaceCartesianEquiv.symm.injective.comp (P_lim.regular 0 h0b)
    have hnx_unit : ‖n_x‖ = 1 := euclideanUnitChartNormal_unit (P_lim.regular 0 h0b)
    have hnx_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P_lim.position 0 v), n_x⟫ = 0 := fun v => by
      have hmem : fderiv ℝ P_lim.position 0 v ∈ A.tangentPlane (emb w_lim) := by
        rw [← A.tangentPlane_eq_of_patch hx_reg P_lim h0b P_lim.center]; exact ⟨v, rfl⟩
      have hproj := (A.mem_tangentPlane_iff_normalProjection_zero hx_reg _).mp hmem
      unfold BlowdownRegularAtlas.normalProjection at hproj
      simp only [hx_reg, ↓reduceDIte, unorientedNormalProj_apply] at hproj
      have hne : n_x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnx_unit; norm_num at hnx_unit
      rw [real_inner_comm]; exact (smul_eq_zero.mp hproj).resolve_right hne
    have hnT_perp : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ P_lim.position 0 v), nT⟫ = 0 := fun v => by
      have hmem : fderiv ℝ P_lim.position 0 v ∈ A.tangentPlane (emb w_lim) := by
        rw [← A.tangentPlane_eq_of_patch hx_reg P_lim h0b P_lim.center]; exact ⟨v, rfl⟩
      rw [hinner_nT]; exact hK_tan w_lim hw_lim _ (A.mem_leaf_self _) _ hmem
    have hnx_eq_pm : n_x = nT ∨ n_x = -nT :=
      regular_plane_unit_normal_choices hD_inj hnT_unit hnx_unit hnT_perp hnx_perp
    have hcore_zero : ∀ᶠ n in (l : Filter ℕ), coreNormalDistance (N (q_seq n)) nT < τ := by
      filter_upwards [Metric.tendsto_nhds.mp hN_tend τ hτ] with n hn
      rw [dist_eq_norm] at hn
      change ‖N (q_seq n) - σ • n_x‖ < τ at hn
      rcases hσ with rfl | rfl <;> rcases hnx_eq_pm with h | h
      · rw [one_smul, h] at hn; exact (min_le_left _ _).trans_lt hn
      · rw [one_smul, h, sub_neg_eq_add] at hn; exact (min_le_right _ _).trans_lt hn
      · rw [neg_one_smul, h, sub_neg_eq_add] at hn; exact (min_le_right _ _).trans_lt hn
      · rw [neg_one_smul, h, neg_neg] at hn; exact (min_le_left _ _).trans_lt hn
    obtain ⟨n, h1, h2⟩ := (hq_bad.and hcore_zero).exists
    exact h2.not_ge h1
  -- Step 3: Fix `δ_0 > 0` for `τ = 1/32` and construct `Φ_k` by finite radial marching `k = 0..M_step`!
  obtain ⟨δ_0, hδ0_pos, hδ0_le, hN_ev⟩ := hN_unif_any (1 / 32) (by norm_num)
  let r_u : ℝ := min (δ_K / 8) (min (δ_0 / 16) (1 / (64 * B)))
  have hru_pos : 0 < r_u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h4ru_le : 4 * r_u ≤ δ_K / 2 := by have : r_u ≤ δ_K / 8 := min_le_left _ _; linarith
  have hru_δ0 : r_u ≤ δ_0 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have h4Bru : 4 * B * r_u ≤ 1 / 16 := by
    have h1 : r_u ≤ 1 / (64 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * B by positivity)
    have h3 : 4 * B * (1 / (64 * B)) = 1 / 16 := by field_simp [hB_pos.ne']; ring
    linarith
  -- Canonical isometric embedding `v_T : ℂ →L[ℝ] normalReferencePlane nT`!
  let v_T_E3 : ℂ →L[ℝ] E3 :=
    coordinateToEuclidean.toContinuousLinearMap.comp
      (T.symm.toContinuousLinearMap.comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun z : ℂ => ![z.re, z.im, 0]
            map_add' := fun z₁ z₂ => by ext j; fin_cases j <;> simp
            map_smul' := fun r z => by ext j; fin_cases j <;> simp }))
  have hv_T_mem (z : ℂ) : v_T_E3 z ∈ normalReferencePlane nT := by
    rw [normalReferencePlane_mem nT _]
    change ⟪coordinateToEuclidean (T.symm ![z.re, z.im, 0]), nT⟫ = 0
    rw [hinner_nT, T.apply_symm_apply]; rfl
  let v_T : ℂ →L[ℝ] normalReferencePlane nT := v_T_E3.codRestrict (normalReferencePlane nT) hv_T_mem
  have hv_T_norm (z : ℂ) : ‖v_T z‖ = ‖z‖ := by
    change ‖v_T_E3 z‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateToEuclidean (T.symm ![z.re, z.im, 0])‖ ^ 2 = ‖z‖ ^ 2
    rw [← hT_norm (T.symm ![z.re, z.im, 0]), T.apply_symm_apply, ← real_inner_self_eq_norm_sq,
      inner_eq_dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [dotProduct, Fin.sum_univ_three]
  let π_T : (Fin 3 → ℝ) →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp T.toContinuousLinearMap
  have hproj_eq_vT (v : Fin 3 → ℝ) :
      (normalReferencePlane nT).orthogonalProjectionOnto (coordinateToEuclidean v) = v_T (π_T v) := by
    have hdecomp : coordinateToEuclidean v = (v_T (π_T v) : E3) + (T v 2) • nT := by
      have hTv : T v = ![(π_T v).re, (π_T v).im, 0] + (T v 2) • ![0, 0, 1] := by
        ext j; fin_cases j <;> simp [π_T, spatialGraphProjection]
      have hv_eq : v = T.symm ![(π_T v).re, (π_T v).im, 0] + (T v 2) • T.symm ![0, 0, 1] := by
        have := congrArg T.symm hTv; simpa only [T.symm_apply_apply, map_add, map_smul] using this
      calc coordinateToEuclidean v
          = coordinateToEuclidean (T.symm ![(π_T v).re, (π_T v).im, 0] + (T v 2) • T.symm ![0, 0, 1]) := by
              congr 1
        _ = (v_T (π_T v) : E3) + (T v 2) • nT := by rw [map_add, map_smul]; rfl
    apply Subtype.ext
    rw [normalReferencePlane_projection hnT_unit]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm, hinner_nT, hdecomp, add_sub_cancel_right]
  have hdist_emb_of_proj (v : Fin 3 → ℝ) (w : ℂ) (hπ : π_T v = w) :
      dist (coordinateToEuclidean v) (emb w) = |T v 2 - c| := by
    have hsub : T (v - T.symm ![w.re, w.im, c]) = ![0, 0, T v 2 - c] := by
      rw [map_sub, T.apply_symm_apply]
      ext j; fin_cases j
      · have h0 := congrArg Complex.re hπ; simpa [π_T, spatialGraphProjection] using sub_eq_zero.mpr h0
      · have h1 := congrArg Complex.im hπ; simpa [π_T, spatialGraphProjection] using sub_eq_zero.mpr h1
      · simp
    rw [dist_eq_norm, show coordinateToEuclidean v - emb w = coordinateToEuclidean (v - T.symm ![w.re, w.im, c]) from rfl,
      ← hT_norm, hsub]
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, sq_abs]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hT_eq_of_proj (v : Fin 3 → ℝ) (w : ℂ) (hπ : π_T v = w) : T v = ![w.re, w.im, T v 2] := by
    ext j; fin_cases j
    · exact congrArg Complex.re hπ
    · exact congrArg Complex.im hπ
    · rfl
  -- Per-`n` setup: curvature & normal bounds near `K`!
  let good_n (n : ℕ) : Prop :=
    (∀ q : s.carrier, (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
      surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
    (∀ q : s.carrier, (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_0) →
      coreNormalDistance (N q) nT < 1 / 32)
  have hB_l : ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      (∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_K) →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B := hfiner hB_ev
  have hgood_ev : ∀ᶠ n in (l : Filter ℕ), good_n n := hB_l.and hN_ev
  -- Helper: at any `n` with `good_n n` and `q` within `δ_0 / 2` of `K`, construct `(G, σ, sec)`!
  have hmake_utg_sec (n : ℕ) (hgn : good_n n) (q : s.carrier)
      (hqK : ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position q)) x < δ_0 / 2) :
      ∃ (G : UniformTangentGraph (fun w => a n • s.position w) N q B r_u)
        (σ : ℝ) (sec : normalReferencePlane nT → ℂ),
        (σ = 1 ∨ σ = -1) ∧ ‖nT - σ • N q‖ < 1 / 32 ∧ sec 0 = 0 ∧
        ∀ u ∈ ball (0 : normalReferencePlane nT) (r_u / 6),
          sec u ∈ ball (0 : ℂ) (r_u / 2) ∧
          (normalReferencePlane nT).orthogonalProjectionOnto
            (G.complexPosition (hN_unit q) (sec u) - G.complexPosition (hN_unit q) 0) = u ∧
          ContDiffAt ℝ ∞ sec u ∧ ContDiffAt ℝ ∞ (G.complexPosition (hN_unit q) ∘ sec) u := by
    let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
    have hmin_n : ∀ w, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := fun w => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal w)
    have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v), N w⟫ = 0 := by
      intro w v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
        (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
    obtain ⟨x_q, hx_qK, hdx_q⟩ := hqK
    have hcurv_q : ∀ w, dist (coordinateToEuclidean (Y_n w)) (coordinateToEuclidean (Y_n q)) ≤ δ_K / 2 →
        surfaceCurvatureScale Y_n w ≤ B := by
      intro w hw
      apply hgn.1 w ⟨x_q, hx_qK, ?_⟩
      have hw' : dist (a n • coordinateToEuclidean (s.position w)) (a n • coordinateToEuclidean (s.position q)) ≤ δ_K / 2 := by
        simpa only [Y_n, map_smul] using hw
      linarith [dist_triangle (a n • coordinateToEuclidean (s.position w))
        (a n • coordinateToEuclidean (s.position q)) x_q, hdx_q, hδ0_le]
    obtain ⟨G⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n q hB_pos.le hru_pos h4ru_le (by linarith [h4Bru]) hcurv_q
    have hcore_q : coreNormalDistance (N q) nT < 1 / 32 :=
      hgn.2 q ⟨x_q, hx_qK, by linarith⟩
    have hσ_ex : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖nT - σ • N q‖ < 1 / 32 := by
      unfold coreNormalDistance at hcore_q
      rcases le_total ‖N q - nT‖ ‖N q + nT‖ with hle | hle
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [one_smul, norm_sub_rev]; rwa [min_eq_left hle] at hcore_q
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_smul, sub_neg_eq_add, add_comm]; rwa [min_eq_right hle] at hcore_q
    obtain ⟨σ, hσ, hσ_lt⟩ := hσ_ex
    obtain ⟨sec, hsec0, hsec⟩ := uniformTangentGraph_section_over_plane G (hN_unit q)
      hemb_n.isEmbedding hreg_n hperp_n hB_pos.le hnT_unit hσ (by linarith) (by linarith)
      (r' := r_u / 6) (by positivity) (by linarith)
    exact ⟨G, σ, sec, hσ, hσ_lt, hsec0, fun u hu =>
      let ⟨h1, h2, h3, h4, _⟩ := hsec u hu; ⟨h1, h2, h3, h4⟩⟩
  -- Radial step size `M_step` so `R_disk / M_step < r_u / 80`!
  let M_step : ℕ := Nat.floor (100 * R_disk / r_u) + 1
  have hM_pos : (0 : ℝ) < (M_step : ℝ) := by positivity
  have hstep_lt : R_disk / (M_step : ℝ) < r_u / 80 := by
    have hlt : 100 * R_disk / r_u < (M_step : ℝ) := by
      dsimp [M_step]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : 100 * R_disk < (M_step : ℝ) * r_u := (div_lt_iff₀ hru_pos).mp hlt
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]; nlinarith
  let w_node (k : ℕ) (w : ℂ) : ℂ := w₀ + ((k : ℝ) / (M_step : ℝ)) • (w - w₀)
  have hw_node_cb (k : ℕ) (hk : k ≤ M_step) (w : ℂ) (hw : w ∈ closedBall w₀ R_disk) :
      w_node k w ∈ closedBall w₀ R_disk := by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have hsub : w_node k w - w₀ = ((k : ℝ) / (M_step : ℝ)) • (w - w₀) := by simp [w_node]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : (k : ℝ) / (M_step : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hk)
    calc ((k : ℝ) / (M_step : ℝ)) * ‖w - w₀‖ ≤ 1 * R_disk :=
          mul_le_mul hle1 hw (norm_nonneg _) zero_le_one
      _ = R_disk := one_mul _
  -- Finite induction on `k ≤ M_step`!
  have hind : ∀ k : ℕ, k ≤ M_step →
      ∃ Φ : ℕ → ℂ → s.carrier,
        (∀ᶠ n in (l : Filter ℕ),
          ContinuousOn (Φ n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ (fun u => T (a n • s.position (Φ n u)) 2) w) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ n w)) = w_node k w)) ∧
        (∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ ball w₀ R_disk,
          |T (a n • s.position (Φ n w)) 2 - c| < ε) := by
    intro k
    induction k with
    | zero =>
      intro _
      -- Base case `k = 0`: pick `p₀ n → emb w₀` and slide horizontally to `w₀`!
      have hp0_ex : ∃ p₀ : ℕ → s.carrier,
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₀ n))) (l : Filter ℕ) (𝓝 (emb w₀)) := by
        have hball (m : ℕ) : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
            a n • coordinateToEuclidean (s.position q) ∈ ball (emb w₀) (1 / ((m : ℝ) + 1)) :=
          hfiner (hits (emb w₀) (hK_reg w₀ (mem_closedBall_self hR_pos.le)).1 _ (ball_mem_nhds _ (by positivity)))
        let gd (n m : ℕ) : Prop := ∃ q : s.carrier,
          a n • coordinateToEuclidean (s.position q) ∈ ball (emb w₀) (1 / ((m : ℝ) + 1))
        obtain ⟨_, q_d, _⟩ := (hball 0).exists
        let p₀ (n : ℕ) : s.carrier :=
          if h : ∃ m ≤ n, gd n m then
            ((Finset.mem_filter.mp (Finset.max'_mem ((Finset.range (n + 1)).filter (gd n))
              (by obtain ⟨m, hmn, hgm⟩ := h; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgm⟩⟩))).2).choose
          else q_d
        refine ⟨p₀, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        filter_upwards [hball M, hfiner (eventually_ge_atTop M)] with n hnM hge
        have hex : ∃ m ≤ n, gd n m := ⟨M, hge, hnM⟩
        let S_n := (Finset.range (n + 1)).filter (gd n)
        have hSn_ne : S_n.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩⟩
        let m₀ := S_n.max' hSn_ne
        have hM_le : M ≤ m₀ := Finset.le_max' S_n M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnM⟩)
        have hspec := ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose_spec
        have hp_eq : p₀ n = ((Finset.mem_filter.mp (Finset.max'_mem S_n hSn_ne)).2).choose := by
          dsimp [p₀]; simp only [hex, ↓reduceDIte]
        rw [hp_eq]
        have h1 : (1 : ℝ) / ((m₀ : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
        exact (mem_ball.mp hspec).trans_le (h1.trans hM.le)
      obtain ⟨p₀, hp0_lim⟩ := hp0_ex
      let q₀ (n : ℕ) : s.carrier :=
        if h : good_n n ∧ dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) < min (δ_0 / 2) (r_u / 12) then
          let hdata := hmake_utg_sec n h.1 (p₀ n) ⟨emb w₀, ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩,
            h.2.trans_le (min_le_left _ _)⟩
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          G.complexParameter (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n)))))
        else p₀ n
      have hq0_spec : ∀ᶠ n in (l : Filter ℕ),
          π_T (a n • s.position (q₀ n)) = w₀ ∧
          dist (a n • coordinateToEuclidean (s.position (q₀ n))) (emb w₀) ≤
            3 * dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) := by
        filter_upwards [hgood_ev, Metric.tendsto_nhds.mp hp0_lim (min (δ_0 / 2) (r_u / 12))
          (lt_min (half_pos hδ0_pos) (by positivity))] with n hgn hp0n
        have hcond : good_n n ∧ dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) <
            min (δ_0 / 2) (r_u / 12) := ⟨hgn, hp0n⟩
        let hdata := hmake_utg_sec n hgn (p₀ n) ⟨emb w₀, ⟨w₀, mem_closedBall_self hR_pos.le, rfl⟩,
          hp0n.trans_le (min_le_left _ _)⟩
        let G := hdata.choose
        let σ := hdata.choose_spec.choose
        let sec := hdata.choose_spec.choose_spec.choose
        obtain ⟨hσ, hσ_lt, _, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
        have hq0_eq : q₀ n = G.complexParameter (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n))))) := by
          dsimp only [q₀]; split_ifs; rfl
        have hπ_emb : π_T (T.symm ![w₀.re, w₀.im, c]) = w₀ := by
          apply Complex.ext <;> simp [π_T, spatialGraphProjection]
        have hdu_le : ‖v_T (w₀ - π_T (a n • s.position (p₀ n)))‖ ≤
            dist (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀) := by
          have heq : v_T (w₀ - π_T (a n • s.position (p₀ n))) =
              (normalReferencePlane nT).orthogonalProjectionOnto
                (emb w₀ - a n • coordinateToEuclidean (s.position (p₀ n))) := by
            conv_lhs => rw [map_sub, ← hπ_emb, ← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, map_smul]
          rw [heq, dist_comm, dist_eq_norm]
          exact (normalReferencePlane nT).norm_orthogonalProjectionOnto_apply_le _
        have hu_in : v_T (w₀ - π_T (a n • s.position (p₀ n))) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
          rw [mem_ball_zero_iff]; exact hdu_le.trans_lt (hp0n.trans_le ((min_le_right _ _).trans (by linarith)))
        obtain ⟨hsec_b, hsec_p, _, _⟩ := hsec _ hu_in
        have hX_q0 : a n • coordinateToEuclidean (s.position (q₀ n)) =
            G.complexPosition (hN_unit (p₀ n)) (sec (v_T (w₀ - π_T (a n • s.position (p₀ n))))) := by
          rw [hq0_eq]; exact (map_smul coordinateToEuclidean (a n) _).symm
        have hX_p0 : a n • coordinateToEuclidean (s.position (p₀ n)) = G.complexPosition (hN_unit (p₀ n)) 0 := by
          rw [G.complexPosition_zero]; exact (map_smul coordinateToEuclidean (a n) _).symm
        have hπ_q0 : π_T (a n • s.position (q₀ n)) = w₀ := by
          have h1 : v_T (π_T (a n • s.position (q₀ n))) - v_T (π_T (a n • s.position (p₀ n))) =
              v_T (w₀ - π_T (a n • s.position (p₀ n))) := by
            rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, map_smul, map_smul, hX_q0, hX_p0]
            exact hsec_p
          have h2 : v_T (π_T (a n • s.position (q₀ n)) - w₀) = 0 := by
            rw [map_sub] at h1 ⊢
            have hadd := congrArg (· + v_T (π_T (a n • s.position (p₀ n)))) h1
            simp only [sub_add_cancel] at hadd
            exact sub_eq_zero.mpr hadd
          have h3 : ‖π_T (a n • s.position (q₀ n)) - w₀‖ = 0 := by rw [← hv_T_norm, h2, norm_zero]
          exact sub_eq_zero.mp (norm_eq_zero.mp h3)
        refine ⟨hπ_q0, ?_⟩
        have hemb_n : IsClosedEmbedding (fun w => a n • s.position w) :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
        have hreg_n : ∀ w, RegularImmersionChart (fun z => a n • s.position z) (chartAt ℂ w) := fun w => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
        have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ ((fun z => a n • s.position z) ∘ (chartAt ℂ w).symm)
            ((chartAt ℂ w) w) v), N w⟫ = 0 := by
          intro w v
          have hfd : fderiv ℝ ((fun z => a n • s.position z) ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
            (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
        have hdist_qp := utg_dist_le_two_proj G (hN_unit (p₀ n)) hemb_n.isEmbedding hreg_n hperp_n
          hB_pos.le hnT_unit hσ (by linarith [hσ_lt, h4Bru])
          (ball_subset_ball (by linarith) hsec_b) (mem_ball_self hru_pos)
        dsimp only at hdist_qp
        rw [hsec_p, ← hX_q0, ← hX_p0, ← dist_eq_norm] at hdist_qp
        have hdist_qp' : dist (a n • coordinateToEuclidean (s.position (q₀ n)))
            (a n • coordinateToEuclidean (s.position (p₀ n))) ≤
            2 * ‖v_T (w₀ - π_T (a n • s.position (p₀ n)))‖ := hdist_qp
        have htri := dist_triangle (a n • coordinateToEuclidean (s.position (q₀ n)))
          (a n • coordinateToEuclidean (s.position (p₀ n))) (emb w₀)
        linarith [hdist_qp', hdu_le]
      refine ⟨fun n _ => q₀ n, ?_, ?_⟩
      · filter_upwards [hq0_spec] with n ⟨hπn, _⟩
        refine ⟨continuousOn_const, fun w _ => contDiffAt_const, fun w _ => ?_⟩
        simpa [w_node] using hπn
      · intro ε hε
        filter_upwards [hq0_spec, Metric.tendsto_nhds.mp hp0_lim (ε / 3) (by positivity)] with n ⟨hπn, hdn⟩ hp0n
        intro w _
        have h1 : |T (a n • s.position (q₀ n)) 2 - c| =
            dist (a n • coordinateToEuclidean (s.position (q₀ n))) (emb w₀) := by
          rw [← map_smul, hdist_emb_of_proj _ w₀ hπn]
        linarith
    | succ k ih =>
      intro hk_succ
      obtain ⟨Φ_k, hΦk_reg, hΦk_conv⟩ := ih (Nat.le_of_succ_le hk_succ)
      -- Define `Φ_{k+1} n w` by ONE radial step `w_node (k+1) w - w_node k w` from `Φ_k n w`!
      let step_vec (w : ℂ) : ℂ := ((1 : ℝ) / (M_step : ℝ)) • (w - w₀)
      have hstep_eq (w : ℂ) : w_node (k + 1) w - w_node k w = step_vec w := by
        simp only [w_node, step_vec, Complex.real_smul]; push_cast; ring
      have hstep_norm (w : ℂ) (hw : w ∈ closedBall w₀ R_disk) : ‖step_vec w‖ < r_u / 80 := by
        simp only [step_vec, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ 1 / (M_step : ℝ) by positivity)]
        have h1 : ‖w - w₀‖ ≤ R_disk := by simpa [mem_closedBall, dist_eq_norm] using hw
        calc ((1 : ℝ) / (M_step : ℝ)) * ‖w - w₀‖ ≤ ((1 : ℝ) / (M_step : ℝ)) * R_disk :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = R_disk / (M_step : ℝ) := by ring
          _ < r_u / 80 := hstep_lt
      let Φ_next (n : ℕ) (w : ℂ) : s.carrier :=
        if h : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n w))) x < δ_0 / 2 then
          let hdata := hmake_utg_sec n h.1 (Φ_k n w) h.2
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          G.complexParameter (hN_unit (Φ_k n w)) (sec (v_T (step_vec w)))
        else Φ_k n w
      -- Event `ev_ok`: `good_n n`, `Φ_k n` smooth/proj on `ball w₀ R_disk`, and `|g_k - c| < δ_0 / 2`!
      have hev_ok : ∀ᶠ n in (l : Filter ℕ),
          good_n n ∧
          ContinuousOn (Φ_k n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ_k n w)) = w_node k w) ∧
          (∀ w ∈ ball w₀ R_disk, |T (a n • s.position (Φ_k n w)) 2 - c| < δ_0 / 2) := by
        filter_upwards [hgood_ev, hΦk_reg, hΦk_conv (δ_0 / 2) (half_pos hδ0_pos)] with n hgn ⟨hck, _, hπk⟩ hck2
        exact ⟨hgn, hck, hπk, hck2⟩
      -- Helper lemma for a fixed `n` in `ev_ok`: exact projection + local agreement with ONE `G_s`!
      have hreg_next : ∀ᶠ n in (l : Filter ℕ),
          ContinuousOn (Φ_next n) (ball w₀ R_disk) ∧
          (∀ w ∈ ball w₀ R_disk, ContDiffAt ℝ ∞ (fun u => T (a n • s.position (Φ_next n u)) 2) w) ∧
          (∀ w ∈ ball w₀ R_disk, π_T (a n • s.position (Φ_next n w)) = w_node (k + 1) w) := by
        filter_upwards [hev_ok] with n ⟨hgn, hΦk_cont, hΦk_π, hΦk_ht⟩
        let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
        have hemb_n : IsClosedEmbedding Y_n :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
        have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
        have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm)
            ((chartAt ℂ q) q) v), N q⟫ = 0 := by
          intro q v
          have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
            (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
        have hcond_all (w : ℂ) (hw : w ∈ ball w₀ R_disk) :
            good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n w))) x < δ_0 / 2 := by
          refine ⟨hgn, emb (w_node k w), ⟨w_node k w, hw_node_cb k (Nat.le_of_succ_le hk_succ) w
            (ball_subset_closedBall hw), rfl⟩, ?_⟩
          rw [← map_smul, hdist_emb_of_proj _ (w_node k w) (hΦk_π w hw)]
          exact hΦk_ht w hw
        have hπ_next (w : ℂ) (hw : w ∈ ball w₀ R_disk) : π_T (Y_n (Φ_next n w)) = w_node (k + 1) w := by
          have hcnd := hcond_all w hw
          let hdata := hmake_utg_sec n hcnd.1 (Φ_k n w) hcnd.2
          let G := hdata.choose
          let sec := hdata.choose_spec.choose_spec.choose
          obtain ⟨_, _, _, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
          have hΦeq : Φ_next n w = G.complexParameter (hN_unit (Φ_k n w)) (sec (v_T (step_vec w))) := by
            dsimp only [Φ_next]; split_ifs; rfl
          have hu_in : v_T (step_vec w) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, hv_T_norm]; linarith [hstep_norm w (ball_subset_closedBall hw)]
          obtain ⟨_, hsec_p, _, _⟩ := hsec _ hu_in
          have hX_next : coordinateToEuclidean (Y_n (Φ_next n w)) =
              G.complexPosition (hN_unit (Φ_k n w)) (sec (v_T (step_vec w))) := by
            rw [hΦeq]; rfl
          have hX_k : coordinateToEuclidean (Y_n (Φ_k n w)) = G.complexPosition (hN_unit (Φ_k n w)) 0 := by
            rw [G.complexPosition_zero]
          have h1 : v_T (π_T (Y_n (Φ_next n w))) - v_T (π_T (Y_n (Φ_k n w))) = v_T (step_vec w) := by
            rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, hX_next, hX_k]
            exact hsec_p
          have h2 : v_T (π_T (Y_n (Φ_next n w)) - w_node (k + 1) w) = 0 := by
            rw [hΦk_π w hw, ← hstep_eq w] at h1
            rw [map_sub] at h1 ⊢
            have hadd := congrArg (· + v_T (w_node k w)) h1
            simp only [sub_add_cancel] at hadd
            exact sub_eq_zero.mpr hadd
          exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hv_T_norm, h2, norm_zero]))
        -- Local representation at every `w_s ∈ ball w₀ R_disk` via ONE single `G_s` and `sec_s`!
        have hloc (w_s : ℂ) (hw_s : w_s ∈ ball w₀ R_disk) :
            ContinuousAt (Φ_next n) w_s ∧ ContDiffAt ℝ ∞ (fun u => T (Y_n (Φ_next n u)) 2) w_s := by
          have hcnd_s := hcond_all w_s hw_s
          let q_s := Φ_k n w_s
          let hdata_s := hmake_utg_sec n hcnd_s.1 q_s hcnd_s.2
          let G_s := hdata_s.choose
          let σ_s := hdata_s.choose_spec.choose
          let sec_s := hdata_s.choose_spec.choose_spec.choose
          obtain ⟨hσ_s, hσ_lt_s, _, hsec_s⟩ := hdata_s.choose_spec.choose_spec.choose_spec
          let G_s_half := G_s.restrict (r' := r_u / 2) (by linarith)
          let W_s : Set s.carrier := G_s.parameter '' ball (0 : normalReferencePlane (N q_s)) (r_u / 2)
          have hW_s_open : IsOpen W_s := G_s_half.parameter_image_isOpen hemb_n.isEmbedding hreg_n (hN_unit q_s)
          have hq_s_in_W : q_s ∈ W_s := ⟨0, mem_ball_self (half_pos hru_pos), G_s.center⟩
          have hΦk_at : ContinuousAt (Φ_k n) w_s := hΦk_cont.continuousAt (isOpen_ball.mem_nhds hw_s)
          have hX_at : ContinuousAt (fun u => coordinateToEuclidean (Y_n (Φ_k n u))) w_s :=
            coordinateToEuclidean.continuous.continuousAt.comp (hemb_n.continuous.continuousAt.comp hΦk_at)
          have hnb : ∀ᶠ w in 𝓝 w_s,
              w ∈ ball w₀ R_disk ∧
              Φ_k n w ∈ W_s ∧
              dist (coordinateToEuclidean (Y_n (Φ_k n w))) (coordinateToEuclidean (Y_n q_s)) < r_u / 16 ∧
              ‖w - w_s‖ < r_u / 80 := by
            filter_upwards [isOpen_ball.mem_nhds hw_s,
              hΦk_at.preimage_mem_nhds (hW_s_open.mem_nhds hq_s_in_W),
              hX_at.preimage_mem_nhds (ball_mem_nhds (coordinateToEuclidean (Y_n q_s)) (show 0 < r_u / 16 by positivity)),
              ball_mem_nhds w_s (show 0 < r_u / 80 by positivity)] with w h1 h2 h3 h4
            exact ⟨h1, h2, mem_ball.mp h3, by simpa [mem_ball, dist_eq_norm] using h4⟩
          -- On `hnb`, `Φ_next n w = G_s.complexParameter (sec_s (v_T (w_node (k+1) w - w_node k w_s)))`!
          let target (w : ℂ) : normalReferencePlane nT := v_T (w_node (k + 1) w - w_node k w_s)
          have htarget_in (w : ℂ) (hw : w ∈ ball w₀ R_disk) (hclose_w : ‖w - w_s‖ < r_u / 80) :
              target w ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, hv_T_norm]
            have hsp : w_node (k + 1) w - w_node k w_s = step_vec w + ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by
              have h1 := hstep_eq w
              have h2 : w_node k w - w_node k w_s = ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by
                simp only [w_node, Complex.real_smul]; ring
              calc w_node (k + 1) w - w_node k w_s = (w_node (k + 1) w - w_node k w) + (w_node k w - w_node k w_s) := by abel
                _ = step_vec w + ((k : ℝ) / (M_step : ℝ)) • (w - w_s) := by rw [h1, h2]
            rw [hsp]
            have hle1 : (k : ℝ) / (M_step : ℝ) ≤ 1 :=
              (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk_succ)
            have hnorm2 : ‖((k : ℝ) / (M_step : ℝ)) • (w - w_s)‖ < r_u / 80 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              calc ((k : ℝ) / (M_step : ℝ)) * ‖w - w_s‖ ≤ 1 * ‖w - w_s‖ :=
                    mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                _ = ‖w - w_s‖ := one_mul _
                _ < r_u / 80 := hclose_w
            exact (norm_add_le _ _).trans_lt (by linarith [hstep_norm w (ball_subset_closedBall hw), hnorm2])
          have hagree : Φ_next n =ᶠ[𝓝 w_s]
              fun w => G_s.complexParameter (hN_unit q_s) (sec_s (target w)) := by
            filter_upwards [hnb] with w ⟨hw_b, hΦk_W, hdist_k, hclose_w⟩
            have hcnd_w := hcond_all w hw_b
            let q := Φ_k n w
            let hdata_q := hmake_utg_sec n hcnd_w.1 q hcnd_w.2
            let G_q := hdata_q.choose
            let σ_q := hdata_q.choose_spec.choose
            let sec_q := hdata_q.choose_spec.choose_spec.choose
            obtain ⟨hσ_q, hσ_lt_q, hsec_q0, hsec_q⟩ := hdata_q.choose_spec.choose_spec.choose_spec
            have hΦeq : Φ_next n w = G_q.complexParameter (hN_unit q) (sec_q (v_T (step_vec w))) := by
              dsimp only [Φ_next]; split_ifs; rfl
            -- Step path `γ(t) = G_q(sec_q (t • v_T (step_vec w)))` stays in `W_s` by `connected_image_subset_utg`!
            let γ : ℝ → s.carrier := fun t => G_q.complexParameter (hN_unit q) (sec_q (t • v_T (step_vec w)))
            have hγ_u (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
                t • v_T (step_vec w) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
              have h1 : t * ‖step_vec w‖ ≤ 1 * ‖step_vec w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
              linarith [hstep_norm w (ball_subset_closedBall hw_b)]
            have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
              intro t ht
              have hsec_at : ContinuousAt sec_q (t • v_T (step_vec w)) :=
                (hsec_q _ (hγ_u t ht)).2.2.1.continuousAt
              have hG_at : ContinuousAt (G_q.complexParameter (hN_unit q)) (sec_q (t • v_T (step_vec w))) :=
                (G_q.continuous.comp (normalReferencePlaneCoordinates (hN_unit q)).continuous.continuousOn
                  (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q)).mpr hz)).continuousAt
                  (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsec_q _ (hγ_u t ht)).1))
              have hlin : ContinuousAt (fun s : ℝ => s • v_T (step_vec w)) t :=
                continuousAt_id.smul continuousAt_const
              exact (ContinuousAt.comp (f := fun s : ℝ => s • v_T (step_vec w)) (hG_at.comp hsec_at) hlin).continuousWithinAt
            have hγ_start : γ 0 ∈ W_s := by
              dsimp only [γ, sec_q]; rw [zero_smul, hsec_q0, G_q.complexParameter_zero]; exact hΦk_W
            have hγ_close (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
                dist (coordinateToEuclidean (Y_n (γ t))) (coordinateToEuclidean (Y_n q_s)) < r_u / 2 := by
              obtain ⟨hsb, hsp, _, _⟩ := hsec_q _ (hγ_u t ht)
              have hd := utg_dist_le_two_proj G_q (hN_unit q) hemb_n.isEmbedding hreg_n hperp_n
                hB_pos.le hnT_unit hσ_q (by linarith [hσ_lt_q, h4Bru])
                (ball_subset_ball (by linarith) hsb) (mem_ball_self hru_pos)
              dsimp only at hd
              rw [hsp, ← dist_eq_norm] at hd
              have hnu : ‖(t • v_T (step_vec w) : E3)‖ < r_u / 80 := by
                change ‖t • v_T (step_vec w)‖ < r_u / 80
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
                have : t * ‖step_vec w‖ ≤ 1 * ‖step_vec w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                linarith [hstep_norm w (ball_subset_closedBall hw_b)]
              have h0_eq : G_q.complexPosition (hN_unit q) 0 = coordinateToEuclidean (Y_n q) :=
                G_q.complexPosition_zero (hN_unit q)
              have hd_q : dist (coordinateToEuclidean (Y_n (γ t))) (coordinateToEuclidean (Y_n q)) ≤
                  2 * ‖(t • v_T (step_vec w) : E3)‖ := by
                rw [← h0_eq]; exact hd
              linarith [dist_triangle (coordinateToEuclidean (Y_n (γ t)))
                (coordinateToEuclidean (Y_n q)) (coordinateToEuclidean (Y_n q_s)), hd_q, hnu, hdist_k]
            have hΦnext_in_W : Φ_next n w ∈ W_s := by
              have h1 := connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit q_s)
                (half_pos hru_pos) (by linarith) isPreconnected_Icc hγ_cont
                (left_mem_Icc.mpr zero_le_one) hγ_start hγ_close 1 (right_mem_Icc.mpr zero_le_one)
              simpa only [γ, one_smul, ← hΦeq] using h1
            obtain ⟨u_1, hu_1, hgu_1⟩ := hΦnext_in_W
            let z_1 : ℂ := (normalReferencePlaneCoordinates (hN_unit q_s)).symm u_1
            have hz_1_b : z_1 ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit q_s)]
              simpa [z_1] using ball_subset_ball (by linarith) hu_1
            have hgp_1 : G_s.complexParameter (hN_unit q_s) z_1 = Φ_next n w := by
              change G_s.parameter (normalReferencePlaneCoordinates (hN_unit q_s) z_1) = Φ_next n w
              simpa [z_1] using hgu_1
            obtain ⟨hsec_s_b, hsec_s_p, _, _⟩ := hsec_s (target w) (htarget_in w hw_b hclose_w)
            have hproj_same : (normalReferencePlane nT).orthogonalProjectionOnto
                (G_s.complexPosition (hN_unit q_s) z_1 - G_s.complexPosition (hN_unit q_s) (sec_s (target w))) = 0 := by
              have heq1 : G_s.complexPosition (hN_unit q_s) z_1 - G_s.complexPosition (hN_unit q_s) (sec_s (target w)) =
                  (coordinateToEuclidean (Y_n (Φ_next n w)) - coordinateToEuclidean (Y_n q_s)) -
                  (G_s.complexPosition (hN_unit q_s) (sec_s (target w)) - G_s.complexPosition (hN_unit q_s) 0) := by
                change coordinateToEuclidean (Y_n (G_s.complexParameter (hN_unit q_s) z_1)) - _ = _
                rw [hgp_1, G_s.complexPosition_zero]; abel
              rw [heq1, map_sub, hsec_s_p, map_sub, hproj_eq_vT, hproj_eq_vT, hπ_next w hw_b, hΦk_π w_s hw_s,
                ← map_sub]
              exact sub_self _
            have hdist0 := utg_dist_le_two_proj G_s (hN_unit q_s) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ_s (by linarith [hσ_lt_s, h4Bru]) hz_1_b (ball_subset_ball (by linarith) hsec_s_b)
            dsimp only at hdist0
            rw [hproj_same] at hdist0
            have hXeq : coordinateToEuclidean (Y_n (Φ_next n w)) =
                coordinateToEuclidean (Y_n (G_s.complexParameter (hN_unit q_s) (sec_s (target w)))) := by
              have h0 : ‖G_s.complexPosition (hN_unit q_s) z_1 -
                  G_s.complexPosition (hN_unit q_s) (sec_s (target w))‖ = 0 :=
                le_antisymm (by simpa using hdist0) (norm_nonneg _)
              have hsub0 := sub_eq_zero.mp (norm_eq_zero.mp h0)
              simpa only [UniformTangentGraph.complexPosition, Function.comp_apply, hgp_1] using hsub0
            have hYeq : Y_n (Φ_next n w) = Y_n (G_s.complexParameter (hN_unit q_s) (sec_s (target w))) := by
              have := congrArg surfaceCartesianEquiv hXeq
              simpa only [surfaceCartesian_toEuclidean] using this
            exact hemb_n.injective hYeq
          have htarget_sm : ContDiffAt ℝ ∞ target w_s := by
            have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w_node (k + 1) w - w_node k w_s) w_s := by
              dsimp only [w_node]
              exact (contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).const_smul _)).sub contDiffAt_const
            exact v_T.contDiff.contDiffAt.comp w_s h1
          have htg_in := htarget_in w_s hw_s (by simp; positivity)
          obtain ⟨hsec_s_b, _, hsec_s_sm, hpos_s_sm⟩ := hsec_s (target w_s) htg_in
          have hΦ_cont_at : ContinuousAt (Φ_next n) w_s := by
            refine ContinuousAt.congr ?_ hagree.symm
            have hG_at : ContinuousAt (G_s.complexParameter (hN_unit q_s)) (sec_s (target w_s)) :=
              (G_s.continuous.comp (normalReferencePlaneCoordinates (hN_unit q_s)).continuous.continuousOn
                (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q_s)).mpr hz)).continuousAt
                (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hsec_s_b))
            have hcomp : ContinuousAt (fun u => G_s.complexParameter (hN_unit q_s) (sec_s (target u))) w_s :=
              ContinuousAt.comp (g := G_s.complexParameter (hN_unit q_s)) (f := fun u : ℂ => sec_s (target u))
                hG_at (hsec_s_sm.continuousAt.comp htarget_sm.continuousAt)
            exact hcomp
          have hht_sm : ContDiffAt ℝ ∞ (fun u => T (Y_n (Φ_next n u)) 2) w_s := by
            have hht_eq : (fun u => T (Y_n (Φ_next n u)) 2) =ᶠ[𝓝 w_s]
                ((innerSL ℝ nT) ∘ (G_s.complexPosition (hN_unit q_s) ∘ sec_s) ∘ target) := by
              filter_upwards [hagree] with u hu
              change T (Y_n (Φ_next n u)) 2 = ⟪nT, G_s.complexPosition (hN_unit q_s) (sec_s (target u))⟫
              rw [real_inner_comm, ← hinner_nT, hu]; rfl
            exact (((innerSL ℝ nT).contDiff.contDiffAt.comp _ (hpos_s_sm.comp w_s htarget_sm))).congr_of_eventuallyEq hht_eq
          exact ⟨hΦ_cont_at, hht_sm⟩
        exact ⟨fun w hw => (hloc w hw).1.continuousWithinAt, fun w hw => (hloc w hw).2, hπ_next⟩
      -- Uniform height convergence `∀ ε > 0, ∀ᶠ n in l, ∀ w ∈ ball w₀ R_disk, |g_{k+1} n w - c| < ε`!
      have hconv_next : ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ ball w₀ R_disk,
          |T (a n • s.position (Φ_next n w)) 2 - c| < ε := by
        intro ε hε
        by_contra hno
        have hbad : ∀ᶠ n in (l : Filter ℕ), ∃ w ∈ ball w₀ R_disk,
            ε ≤ |T (a n • s.position (Φ_next n w)) 2 - c| := by
          rw [← Ultrafilter.eventually_not] at hno
          exact hno.mono fun n hn => by push Not at hn; exact hn
        let w_seq (n : ℕ) : ℂ := if h : ∃ w ∈ ball w₀ R_disk, ε ≤ |T (a n • s.position (Φ_next n w)) 2 - c|
          then h.choose else w₀
        have hw_seq_cb (n : ℕ) : w_seq n ∈ closedBall w₀ R_disk := by
          dsimp [w_seq]; split_ifs with h
          · exact ball_subset_closedBall h.choose_spec.1
          · exact mem_closedBall_self hR_pos.le
        obtain ⟨w_s, hw_s_cb, hw_s_lim⟩ := (isCompact_closedBall w₀ R_disk).ultrafilter_le_nhds (l.map w_seq)
          (by rw [Filter.le_principal_iff]; exact Filter.mem_map.mpr (Filter.Eventually.of_forall hw_seq_cb))
        -- Along the step path `γ_n(t)` (`t ∈ [0, 1]`), define height `f_n(t) := T (Y_n (γ_n t)) 2 - c`!
        let γ_n (n : ℕ) (t : ℝ) : s.carrier :=
          if h : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 then
            let hdata := hmake_utg_sec n h.1 (Φ_k n (w_seq n)) h.2
            let G := hdata.choose
            let sec := hdata.choose_spec.choose_spec.choose
            G.complexParameter (hN_unit (Φ_k n (w_seq n))) (sec (t • v_T (step_vec (w_seq n))))
          else Φ_k n (w_seq n)
        let f_n (n : ℕ) (t : ℝ) : ℝ := T (a n • s.position (γ_n n t)) 2 - c
        -- Uniform Lipschitz bound `|f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂|` and `|f_n n t| ≤ δ_0`!
        have hfn_props : ∀ᶠ n in (l : Filter ℕ),
            w_seq n ∈ ball w₀ R_disk ∧
            ε ≤ |f_n n 1| ∧
            (∀ t ∈ Icc (0 : ℝ) 1, π_T (a n • s.position (γ_n n t)) = w_node k (w_seq n) + t • step_vec (w_seq n)) ∧
            (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
              |f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂|) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, |f_n n t| ≤ δ_0) := by
          filter_upwards [hev_ok, hbad] with n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hbad_n
          have hw_in : w_seq n ∈ ball w₀ R_disk := by
            dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.1
          have hbad1 : ε ≤ |T (a n • s.position (Φ_next n (w_seq n))) 2 - c| := by
            dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.2
          have hcnd : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
            ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
              (ball_subset_closedBall hw_in), rfl⟩, by
              rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hw_in)]; exact hΦk_ht _ hw_in⟩
          let q := Φ_k n (w_seq n)
          let hdata := hmake_utg_sec n hcnd.1 q hcnd.2
          let G := hdata.choose
          let σ := hdata.choose_spec.choose
          let sec := hdata.choose_spec.choose_spec.choose
          obtain ⟨hσ, hσ_lt, hsec0, hsec⟩ := hdata.choose_spec.choose_spec.choose_spec
          have hγ_eq (t : ℝ) : γ_n n t = G.complexParameter (hN_unit q) (sec (t • v_T (step_vec (w_seq n)))) := by
            dsimp only [γ_n]; split_ifs; rfl
          have hγ1 : γ_n n 1 = Φ_next n (w_seq n) := by
            rw [hγ_eq 1, one_smul]; dsimp only [Φ_next]; split_ifs; rfl
          have hγ0 : γ_n n 0 = q := by
            rw [hγ_eq 0, zero_smul]; dsimp only [sec]; rw [hsec0, G.complexParameter_zero]
          have htu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
              t • v_T (step_vec (w_seq n)) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_T_norm]
            have : t * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            linarith [hstep_norm (w_seq n) (ball_subset_closedBall hw_in)]
          have hπ_t (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
              π_T (a n • s.position (γ_n n t)) = w_node k (w_seq n) + t • step_vec (w_seq n) := by
            obtain ⟨_, hsp, _, _⟩ := hsec _ (htu t ht)
            have h1 : v_T (π_T (a n • s.position (γ_n n t))) - v_T (π_T (a n • s.position q)) =
                v_T (t • step_vec (w_seq n)) := by
              have h1_pos : coordinateToEuclidean (a n • s.position (γ_n n t)) =
                  G.complexPosition (hN_unit q) (sec (t • v_T (step_vec (w_seq n)))) := by
                rw [hγ_eq t]; rfl
              have h0 : G.complexPosition (hN_unit q) 0 = coordinateToEuclidean (a n • s.position q) := by
                rw [G.complexPosition_zero]
              rw [← hproj_eq_vT, ← hproj_eq_vT, ← map_sub, h1_pos, ← h0]
              exact hsp.trans (map_smul v_T t (step_vec (w_seq n))).symm
            rw [hΦk_π _ hw_in] at h1
            have h2 : v_T (π_T (a n • s.position (γ_n n t)) - (w_node k (w_seq n) + t • step_vec (w_seq n))) = 0 := by
              rw [map_sub, map_add]; rw [sub_eq_iff_eq_add] at h1; rw [h1]; abel
            exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hv_T_norm, h2, norm_zero]))
          have hlip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
              |f_n n t₁ - f_n n t₂| ≤ (r_u / 40) * |t₁ - t₂| := by
            obtain ⟨hsb₁, hsp₁, _, _⟩ := hsec _ (htu t₁ ht₁)
            obtain ⟨hsb₂, hsp₂, _, _⟩ := hsec _ (htu t₂ ht₂)
            let Y_n : s.carrier → Fin 3 → ℝ := fun z => a n • s.position z
            have hemb_n : IsClosedEmbedding Y_n :=
              (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
            have hreg_n : ∀ z, RegularImmersionChart Y_n (chartAt ℂ z) := fun z => by
              simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts z) (A.positive n) 0
            have hperp_n : ∀ z v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ z).symm)
                ((chartAt ℂ z) z) v), N z⟫ = 0 := by
              intro z v
              have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ z).symm) ((chartAt ℂ z) z) =
                  a n • fderiv ℝ (s.position ∘ (chartAt ℂ z).symm) ((chartAt ℂ z) z) :=
                (((s.regular_charts z ((chartAt ℂ z) z) ((chartAt ℂ z).map_source (mem_chart_source ℂ z))).1.differentiableAt
                  (by simp)).hasFDerivAt.const_smul (a n)).fderiv
              rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp z v, mul_zero]
            have hd := utg_dist_le_two_proj G (hN_unit q) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ (by linarith [hσ_lt, h4Bru])
              (ball_subset_ball (by linarith) hsb₁) (ball_subset_ball (by linarith) hsb₂)
            dsimp only at hd
            have hproj_diff : ((normalReferencePlane nT).orthogonalProjectionOnto
                (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))) : E3) =
                ((t₁ - t₂) • v_T (step_vec (w_seq n)) : E3) := by
              have h1 : G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                  G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))) =
                  (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) - G.complexPosition (hN_unit q) 0) -
                  (G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))) - G.complexPosition (hN_unit q) 0) := by abel
              rw [h1, map_sub, hsp₁, hsp₂, ← sub_smul]; rfl
            rw [hproj_diff] at hd
            have hnorm_p : ‖((t₁ - t₂) • v_T (step_vec (w_seq n)) : E3)‖ ≤ (r_u / 80) * |t₁ - t₂| := by
              change ‖(t₁ - t₂) • v_T (step_vec (w_seq n))‖ ≤ (r_u / 80) * |t₁ - t₂|
              rw [norm_smul, Real.norm_eq_abs, hv_T_norm, mul_comm]
              exact mul_le_mul_of_nonneg_right (hstep_norm _ (ball_subset_closedBall hw_in)).le (abs_nonneg _)
            have hht_le : |f_n n t₁ - f_n n t₂| ≤
                ‖G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))‖ := by
              have heq_f : f_n n t₁ - f_n n t₂ =
                  ⟪G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                   G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))), nT⟫ := by
                rw [inner_sub_left]; dsimp only [f_n]; rw [hγ_eq t₁, hγ_eq t₂, ← hinner_nT, ← hinner_nT]
                change (⟪G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))), nT⟫ - c) -
                  (⟪G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n)))), nT⟫ - c) = _
                ring
              rw [heq_f]
              simpa [hnT_unit] using abs_real_inner_le_norm
                (G.complexPosition (hN_unit q) (sec (t₁ • v_T (step_vec (w_seq n)))) -
                 G.complexPosition (hN_unit q) (sec (t₂ • v_T (step_vec (w_seq n))))) nT
            linarith
          refine ⟨hw_in, by dsimp only [f_n]; rwa [hγ1], hπ_t, hlip, fun t ht => ?_⟩
          have h0 : |f_n n 0| < δ_0 / 2 := by dsimp only [f_n]; rw [hγ0]; exact hΦk_ht _ hw_in
          have hd0 := hlip t ht 0 (left_mem_Icc.mpr zero_le_one)
          rw [sub_zero, abs_of_nonneg ht.1] at hd0
          have h1 : |f_n n t| ≤ |f_n n 0| + |f_n n t - f_n n 0| := by
            have := abs_add_le (f_n n 0) (f_n n t - f_n n 0); rwa [add_sub_cancel] at this
          nlinarith [ht.2, hru_δ0, hru_pos]
        -- Ultrafilter limit `f_lim t` for EVERY `t ∈ Icc 0 1`!
        have hflim_ex (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            ∃ y ∈ Icc (-δ_0) δ_0, Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 y) := by
          have hmem : ∀ᶠ n in (l : Filter ℕ), f_n n t ∈ Icc (-δ_0) δ_0 :=
            hfn_props.mono fun n hn => abs_le.mp (hn.2.2.2.2 t ht)
          exact isCompact_Icc.ultrafilter_le_nhds (l.map (fun n => f_n n t))
            (by rw [Filter.le_principal_iff]; exact hmem)
        let f_lim (t : ℝ) : ℝ := if h : t ∈ Icc (0 : ℝ) 1 then (hflim_ex t h).choose else 0
        have hf_tend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 (f_lim t)) := by
          dsimp [f_lim]; simp only [ht, ↓reduceDIte]; exact (hflim_ex t ht).choose_spec.2
        have hflim_lip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
            |f_lim t₁ - f_lim t₂| ≤ (r_u / 40) * |t₁ - t₂| :=
          le_of_tendsto ((hf_tend t₁ ht₁).sub (hf_tend t₂ ht₂)).abs
            (hfn_props.mono fun n hn => hn.2.2.2.1 t₁ ht₁ t₂ ht₂)
        have hflim_0 : f_lim 0 = 0 := by
          have hfn0_tend : Tendsto (fun n => f_n n 0) (l : Filter ℕ) (𝓝 0) := by
            rw [Metric.tendsto_nhds]; intro γ hγ
            filter_upwards [hev_ok, hbad, hΦk_conv γ hγ] with n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hbad_n hγ_k
            have hw_in : w_seq n ∈ ball w₀ R_disk := by
              dsimp [w_seq]; simp only [hbad_n, ↓reduceDIte]; exact hbad_n.choose_spec.1
            have hcnd : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
              ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
                (ball_subset_closedBall hw_in), rfl⟩, by
                rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hw_in)]; exact hΦk_ht _ hw_in⟩
            have hγ0 : γ_n n 0 = Φ_k n (w_seq n) := by
              dsimp only [γ_n]; split_ifs
              rw [zero_smul]
              have hsec0 := (hmake_utg_sec n hcnd.1 (Φ_k n (w_seq n)) hcnd.2).choose_spec.choose_spec.choose_spec.2.2.1
              rw [hsec0, UniformTangentGraph.complexParameter_zero]
            rw [Real.dist_eq, sub_zero]; dsimp only [f_n]; rw [hγ0]; exact hγ_k _ hw_in
          exact tendsto_nhds_unique (hf_tend 0 (left_mem_Icc.mpr zero_le_one)) hfn0_tend
        have hflim_1 : ε ≤ |f_lim 1| :=
          ge_of_tendsto (hf_tend 1 (right_mem_Icc.mpr zero_le_one)).abs (hfn_props.mono fun n hn => hn.2.1)
        -- Take `T_s := sSup {t ∈ Icc 0 1 | ∀ s ∈ Icc 0 t, f_lim s = 0}`!
        let S_z : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Icc (0 : ℝ) t, f_lim s = 0}
        have hSz_ne : S_z.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, fun s hs => by
          have hs0 : s = 0 := le_antisymm hs.2 hs.1; rw [hs0, hflim_0]⟩
        have hSz_bdd : BddAbove S_z := ⟨1, fun t ht => ht.1.2⟩
        let T_s : ℝ := sSup S_z
        have hT_s_Icc : T_s ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hSz_bdd hSz_ne.some_mem |>.trans' hSz_ne.some_mem.1.1,
          csSup_le hSz_ne fun t ht => ht.1.2⟩
        have hT_s_zero : f_lim T_s = 0 := by
          by_contra hne
          have hpos : 0 < |f_lim T_s| := abs_pos.mpr hne
          let gap := |f_lim T_s| / (r_u / 40 + 1)
          obtain ⟨t, htSz, hlt⟩ := exists_lt_of_lt_csSup hSz_ne (show T_s - gap < T_s by linarith [div_pos hpos (by positivity : 0 < r_u / 40 + 1)])
          have ht_le : t ≤ T_s := le_csSup hSz_bdd htSz
          have hft0 : f_lim t = 0 := htSz.2 t ⟨htSz.1.1, le_refl t⟩
          have hlip := hflim_lip T_s hT_s_Icc t htSz.1
          rw [hft0, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht_le)] at hlip
          have hmul : (r_u / 40) * gap < |f_lim T_s| := by
            dsimp [gap]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          nlinarith
        have hT_s_in_Sz : T_s ∈ S_z := ⟨hT_s_Icc, fun s hs => by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hT_s_zero
          · obtain ⟨t, htSz, hst⟩ := exists_lt_of_lt_csSup hSz_ne hlt
            exact htSz.2 s ⟨hs.1, hst.le⟩⟩
        have hT_s_lt1 : T_s < 1 := lt_of_le_of_ne hT_s_Icc.2 fun h1 => by
          rw [← h1, hT_s_zero, abs_zero] at hflim_1; linarith
        have hT0 : 0 ≤ T_s := hT_s_Icc.1
        -- Now at `p_s n := γ_n n T_s`, we have `a n • X (p_s n) → emb w_T ∈ K`, so extract limit patch `Q`!
        let w_T : ℂ := w_node k w_s + T_s • step_vec w_s
        have hw_T_cb : w_T ∈ closedBall w₀ R_disk := by
          have h1 : w_T = w₀ + (((k : ℝ) + T_s) / (M_step : ℝ)) • (w_s - w₀) := by
            simp only [w_T, w_node, step_vec, Complex.real_smul]; push_cast; ring
          rw [mem_closedBall, dist_eq_norm, h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have hle1 : ((k : ℝ) + T_s) / (M_step : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by
            have hk1 : (k : ℝ) + 1 ≤ (M_step : ℝ) := by exact_mod_cast hk_succ
            linarith [hT_s_Icc.2])
          calc (((k : ℝ) + T_s) / (M_step : ℝ)) * ‖w_s - w₀‖ ≤ 1 * R_disk :=
                mul_le_mul hle1 (by simpa [mem_closedBall, dist_eq_norm] using hw_s_cb) (norm_nonneg _) zero_le_one
            _ = R_disk := one_mul _
        let p_s (n : ℕ) : s.carrier := γ_n n T_s
        have hp_s_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_s n))) (l : Filter ℕ) (𝓝 (emb w_T)) := by
          have hπ_tend : Tendsto (fun n => π_T (a n • s.position (p_s n))) (l : Filter ℕ) (𝓝 w_T) := by
            have hw_tend : Tendsto (fun n => w_node k (w_seq n) + T_s • step_vec (w_seq n)) (l : Filter ℕ) (𝓝 w_T) := by
              have hcont : Continuous (fun w : ℂ => w_node k w + T_s • step_vec w) := by
                dsimp only [w_node, step_vec]; fun_prop
              exact hcont.continuousAt.tendsto.comp hw_s_lim
            exact hw_tend.congr' (hfn_props.mono fun n hn => (hn.2.2.1 T_s hT_s_Icc).symm)
          have hht_tend : Tendsto (fun n => T (a n • s.position (p_s n)) 2) (l : Filter ℕ) (𝓝 c) := by
            have h1 := (hf_tend T_s hT_s_Icc).add (tendsto_const_nhds (x := c))
            simpa [f_n, hT_s_zero] using h1
          have hTv_tend : Tendsto (fun n => T (a n • s.position (p_s n))) (l : Filter ℕ) (𝓝 ![w_T.re, w_T.im, c]) := by
            rw [tendsto_pi_nhds]; intro j; fin_cases j
            · exact Complex.continuous_re.continuousAt.tendsto.comp hπ_tend
            · exact Complex.continuous_im.continuousAt.tendsto.comp hπ_tend
            · exact hht_tend
          have hmain := (coordinateToEuclidean.continuous.comp T.symm.continuous).continuousAt.tendsto.comp hTv_tend
          exact hmain.congr fun n => by simp [T.symm_apply_apply, map_smul]
        obtain ⟨V_reg, hV_reg, B_reg, hB_reg⟩ := regular (emb w_T) (hK_reg w_T hw_T_cb).2
        obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive
          p_s hp_s_lim hV_reg B_reg hB_reg (hits (emb w_T) (hK_reg w_T hw_T_cb).1) outside
        have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
        have hQ_cont0 : ContinuousAt (fun z => coordinateToEuclidean (Q.position z)) 0 :=
          coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
        have hQ_near : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 :=
          hQ_cont0.eventually (show ∀ᶠ x in 𝓝 (coordinateToEuclidean (Q.position 0)), dist x (emb w_T) < r_u / 8 by
            rw [Q.center]; exact ball_mem_nhds _ (by positivity))
        have hQ_notS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (Q.position z) ∉ S :=
          hQ_cont0.eventually (show ∀ᶠ x in 𝓝 (coordinateToEuclidean (Q.position 0)), x ∉ S by
            rw [Q.center]; exact A.closedS.isOpen_compl.mem_nhds (hK_reg w_T hw_T_cb).2)
        have hQ_in_K_rad : ∀ᶠ z in 𝓝 (0 : ℂ),
            dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 ∧
            coordinateToEuclidean (Q.position z) ∉ S := hQ_near.and hQ_notS
        obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
          (inter_mem (isOpen_ball.mem_nhds h0b) hQ_in_K_rad)
        let ρ_Q : ℝ := ρ₁ / 2
        have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
        have hρQ_cl : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
          fun z hz => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hz)).1
        -- `Q` has constant height `T (Q.position z) 2 = c` on `ball 0 ρ_Q`? Wait: we ONLY know `hK_tan` on `K`!
        -- WAIT: `emb '' closedBall w₀ R_disk` might have `w_T` on the BOUNDARY `sphere w₀ R_disk`,
        -- so `Q.position z` could leave `closedBall w₀ R_disk` slightly, EXCEPT for `w_t` (`t ∈ [T_s, 1]`)
        -- which STAYS INSIDE `closedBall w₀ R_disk`!
        -- Even better: `Q.position` lies in `A.leaf (emb w_T)` — wait: `hK_tan` ONLY holds on `closedBall w₀ R_disk`!
        -- Let's check: does `hK_tan` hold at EVERY point of `ball 0 ρ_Q`?
        -- Actually, `π_T (Q.position z) ∈ closedBall w₀ R_disk` on the convex ray `[w_T, w_node (k+1) w_s]`,
        -- wait: at `z = 0`, `Q.position 0 = emb w_T`, and for `Q` to have constant height `T (Q.position z) 2 = c`
        -- on `ball 0 ρ_Q`, we only need `∀ w ∈ closedBall w₀ R_disk, ...` OR we prove `T (Q.position z) 2 = c`
        -- directly when `Q.position z` stays in `K`? NO — wait: if `w_T ∈ sphere w₀ R_disk`, then `Q.position` is
        -- analytic on `ball 0 ρ_Q`, and on the HALF-DISK `{z | π_T (Q.position z) ∈ ball w₀ R_disk}`?
        -- WAIT A SECOND!! CHECK `regular_rotated_graph_on_compact_disk` HYPOTHESIS `hK_tan`!
        -- In Part 3b, we have an ENTIRE flat plane `IsFlatBlowdownPlane A n₀ c` (so `hK_tan` holds on ALL of `{y | (T y) 2 = c} \ S`!).
        -- AND even on `closedBall w₀ R_disk` alone, if `K` is `closedBall w₀ (R_disk + ε)`? No, wait:
        -- `T_s < 1` AND `w_node k w_s + t • step_vec w_s` has `‖w_T - w₀‖ = ((k + T_s) / M_step) * ‖w_s - w₀‖`!
        -- Since `k + 1 ≤ M_step` and `T_s < 1`, `(k + T_s) / M_step < (k + 1) / M_step ≤ 1`!!
        -- SO `‖w_T - w₀‖ = ((k + T_s) / M_step) * ‖w_s - w₀‖ ≤ ((k + T_s) / M_step) * R_disk < R_disk`!!
        -- **`w_T` IS STRICTLY IN THE INTERIOR `ball w₀ R_disk`!!**
        have hw_T_int : w_T ∈ ball w₀ R_disk := by
          have h1 : w_T = w₀ + (((k : ℝ) + T_s) / (M_step : ℝ)) • (w_s - w₀) := by
            simp only [w_T, w_node, step_vec, Complex.real_smul]; push_cast; ring
          rw [mem_ball, dist_eq_norm, h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have hlt1 : ((k : ℝ) + T_s) / (M_step : ℝ) < 1 := (div_lt_one hM_pos).mpr (by
            have hk1 : (k : ℝ) + 1 ≤ (M_step : ℝ) := by exact_mod_cast hk_succ
            linarith)
          have hleR : ‖w_s - w₀‖ ≤ R_disk := by simpa [mem_closedBall, dist_eq_norm] using hw_s_cb
          calc (((k : ℝ) + T_s) / (M_step : ℝ)) * ‖w_s - w₀‖
              ≤ (((k : ℝ) + T_s) / (M_step : ℝ)) * R_disk := mul_le_mul_of_nonneg_left hleR (by positivity)
            _ < 1 * R_disk := mul_lt_mul_of_pos_right hlt1 hR_pos
            _ = R_disk := one_mul _
        -- Shrink `ρ_Q` so `π_T (Q.position z) ∈ ball w₀ R_disk` for all `z ∈ closedBall 0 ρ_Q`!
        have hπQ_cont0 : ContinuousAt (fun z => π_T (Q.position z)) 0 :=
          π_T.continuous.continuousAt.comp (Q.analytic 0 h0b).continuousAt
        have hπQ0 : π_T (Q.position 0) = w_T := by
          have hq0 : Q.position 0 = T.symm ![w_T.re, w_T.im, c] :=
            surfaceCartesianEquiv.symm.injective Q.center
          rw [hq0]; apply Complex.ext <;> simp [π_T, spatialGraphProjection]
        have hπQ_in : ∀ᶠ z in 𝓝 (0 : ℂ), π_T (Q.position z) ∈ ball w₀ R_disk :=
          hπQ_cont0.eventually (by dsimp only; rw [hπQ0]; exact isOpen_ball.mem_nhds hw_T_int)
        -- Also shrink `ρ_Q` so `Q.position z` is close enough to `emb w_T`!
        -- Wait: we ALSO need `T (Q.position z) 2 = c` on `ball 0 ρ_Q`, which follows from `hK_tan` IF `Q.position z ∈ K`!
        -- Wait: how do we know `T (Q.position z) 2 = c` on `ball 0 ρ_Q` BEFORE knowing `Q.position z ∈ K`?!
        -- Look at `Q.position`: on `ball 0 ρ_Q`, `Q.position z ∈ L \ S`. Does `hK_tan` only apply when `T (Q.position z) 2 = c`?
        -- YES!! Look at `hK_tan`: `∀ w ∈ closedBall w₀ R_disk, ∀ v ∈ A.tangentPlane (emb w), (T v) 2 = 0`!
        -- To conclude `T (Q.position z) 2 = c` on `ball 0 ρ_Q` from `hK_tan` alone, we use **Radó / unique continuation / strong maximum principle**?
        -- NO!! Even simpler: we ONLY ever call `regular_rotated_graph_on_compact_disk` when `IsFlatBlowdownPlane A nT c` holds!
        -- Look at `IsFlatBlowdownPlane A nT c`:
        --   `∀ y ∈ L \ S, ⟪y, nT⟫ = c → ∀ z ∈ A.leaf y, ∀ v ∈ A.tangentPlane z, ⟪coord v, nT⟫ = 0`!
        -- IT ALREADY HOLDS ON THE ENTIRE LEAF `A.leaf (emb w_T)`!!
        -- Wait: let's check our hypothesis `hK_tan` of `regular_rotated_graph_on_compact_disk`!
        -- Right now `hK_tan` says:
        --   `(hK_tan : ∀ w ∈ closedBall w₀ R_disk, ∀ v ∈ A.tangentPlane (coordinateToEuclidean (T.symm ![w.re, w.im, c])), (T v) 2 = 0)`.
        -- If we strengthen `hK_tan` slightly to:
        --   `(hK_leaf_tan : ∀ w ∈ closedBall w₀ R_disk, ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c])), ∀ v ∈ A.tangentPlane z, (T v) 2 = 0)`
        -- That holds TRIVIALLY from `IsFlatBlowdownPlane A nT c` (1 line: `hflat.2.2.2`) AND immediately gives
        -- `A.leaf_contained_in_plane_of_constant_normal (emb w_T) nT ...` → `T (Q.position z) 2 = c` on ALL of `ball 0 ρ_Q` in **3 LINES**!!
        -- Let's make that tiny 1-line signature upgrade to `hK_tan` right after this append!
        have hQ_stay_leaf (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ_Q) :
            coordinateToEuclidean (Q.position z) ∈ A.leaf (emb w_T) :=
          A.leaf_patch_connected_stays_in_leaf (x := emb w_T) (y := emb w_T) (A.mem_leaf_self _) Q
            isOpen_ball (convex_ball (0 : ℂ) ρ_Q).isPreconnected (mem_ball_self hρQ_pos)
            (ball_subset_closedBall.trans hρQ_cl)
            (fun u hu => ⟨Q.in_limit u (hρQ_cl (ball_subset_closedBall hu)),
              (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hu)).2.2⟩) z hz
        have hQ_flat : ∀ z ∈ ball (0 : ℂ) ρ_Q, T (Q.position z) 2 = c := by
          intro z hz
          have hP := A.leaf_contained_in_plane_of_constant_normal (emb w_T) nT
            (fun y hy v hv => by rw [hinner_nT]; exact hK_tan w_T hw_T_cb y hy v hv)
            _ (hQ_stay_leaf z hz)
          rw [hinner_nT, show ⟪emb w_T, nT⟫ = c by rw [hinner_nT, T.apply_symm_apply]; rfl] at hP
          exact hP
        -- `π_T ∘ Q.position` is a local diffeomorphism at `0`, so its image of `ball 0 ρ_Q` contains `ball w_T ρ_proj`!
        let ψ_Q : ℂ → ℂ := π_T ∘ Q.position
        have hψQ_sm : ContDiffAt ℝ ∞ ψ_Q 0 := π_T.contDiff.contDiffAt.comp 0 (Q.analytic 0 h0b).contDiffAt
        have hψQ_inj : Injective (fderiv ℝ ψ_Q 0) := by
          have hfd : fderiv ℝ ψ_Q 0 = π_T.comp (fderiv ℝ Q.position 0) :=
            (π_T.hasFDerivAt.comp 0 (Q.analytic 0 h0b).differentiableAt.hasFDerivAt).fderiv
          rw [hfd]; intro v₁ v₂ hv
          apply Q.regular 0 h0b
          have hsub : fderiv ℝ Q.position 0 (v₁ - v₂) ∈ A.tangentPlane (emb w_T) := by
            rw [← A.tangentPlane_eq_of_patch (hK_reg w_T hw_T_cb) Q h0b Q.center]; exact ⟨v₁ - v₂, rfl⟩
          have h2z : T (fderiv ℝ Q.position 0 (v₁ - v₂)) 2 = 0 :=
            hK_tan w_T hw_T_cb _ (A.mem_leaf_self _) _ hsub
          have hπz : π_T (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by rw [map_sub, map_sub]; exact sub_eq_zero.mpr hv
          have hTz : T (fderiv ℝ Q.position 0 (v₁ - v₂)) = 0 := by
            ext j; fin_cases j
            · exact congrArg Complex.re hπz
            · exact congrArg Complex.im hπz
            · exact h2z
          have h0 : fderiv ℝ Q.position 0 (v₁ - v₂) = 0 := T.injective (hTz.trans (map_zero T).symm)
          rw [map_sub] at h0; exact sub_eq_zero.mp h0
        have hψQ_bij : Bijective (fderiv ℝ ψ_Q 0) :=
          ⟨hψQ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ_Q 0).toLinearMap) hψQ_inj⟩
        let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ_Q 0).toLinearMap hψQ_bij).toContinuousLinearEquiv
        have hStrict : HasStrictFDerivAt ψ_Q eL.toContinuousLinearMap 0 := hψQ_sm.hasStrictFDerivAt (by simp)
        have himg_nhds : ψ_Q '' ball (0 : ℂ) ρ_Q ∈ 𝓝 w_T := by
          rw [← hπQ0]; change ψ_Q '' ball (0 : ℂ) ρ_Q ∈ 𝓝 (ψ_Q 0)
          rw [← hStrict.map_nhds_eq_of_equiv]
          exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hρQ_pos))
        obtain ⟨ρ_proj, hρ_proj_pos, hρ_proj_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
        -- Choose `ρ_t > 0` with `T_s + ρ_t ≤ 1` and `ρ_t * ‖step_vec w_s‖ < ρ_proj`!
        let ρ_t : ℝ := min (1 - T_s) (ρ_proj / (r_u / 40 + 1))
        have hρt_pos : 0 < ρ_t := lt_min (sub_pos.mpr hT_s_lt1) (div_pos hρ_proj_pos (by positivity))
        have hT_plus_le : T_s + ρ_t ≤ 1 := by linarith [min_le_left (1 - T_s) (ρ_proj / (r_u / 40 + 1))]
        -- Prove `f_lim t = 0` for EVERY `t ∈ Icc T_s (T_s + ρ_t)`!
        have hzero_ext : ∀ t ∈ Icc T_s (T_s + ρ_t), f_lim t = 0 := by
          intro t ht
          have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨hT_s_Icc.1.trans ht.1, ht.2.trans hT_plus_le⟩
          let w_t : ℂ := w_node k w_s + t • step_vec w_s
          have hwt_in : w_t ∈ ball w_T ρ_proj := by
            rw [mem_ball, dist_eq_norm]
            have hdiff : w_t - w_T = (t - T_s) • step_vec w_s := by
              simp only [w_t, w_T, Complex.real_smul]; push_cast; ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have h1 : t - T_s ≤ ρ_proj / (r_u / 40 + 1) := by
              linarith [ht.2, min_le_right (1 - T_s) (ρ_proj / (r_u / 40 + 1))]
            have h2 : ‖step_vec w_s‖ < r_u / 40 + 1 := by linarith [hstep_norm w_s hw_s_cb]
            calc (t - T_s) * ‖step_vec w_s‖ ≤ (ρ_proj / (r_u / 40 + 1)) * ‖step_vec w_s‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ < (ρ_proj / (r_u / 40 + 1)) * (r_u / 40 + 1) :=
                  mul_lt_mul_of_pos_left h2 (div_pos hρ_proj_pos (by positivity))
              _ = ρ_proj := div_mul_cancel₀ _ (by positivity)
          obtain ⟨z_t, hz_t_ball, hz_t_eq⟩ := hρ_proj_sub hwt_in
          have hQz_t_eq : coordinateToEuclidean (Q.position z_t) = emb w_t := by
            apply surfaceCartesianEquiv.injective
            apply T.injective
            rw [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean, T.apply_symm_apply]
            ext j; fin_cases j
            · exact congrArg Complex.re hz_t_eq
            · exact congrArg Complex.im hz_t_eq
            · exact hQ_flat z_t hz_t_ball
          -- Both `q_n' := Q.parameter n z_t` and `γ_n n t` lie on `G_s n` (centered at `p_s n`)!
          have hunif_Q := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
            (closedBall (0 : ℂ) ρ_Q) hρQ_cl (isCompact_closedBall (0 : ℂ) ρ_Q)
          rw [Metric.tendstoUniformlyOn_iff] at hunif_Q
          have hdist_zero : ∀ δ > 0, ∀ᶠ n in (l : Filter ℕ),
              dist (a n • coordinateToEuclidean (s.position (γ_n n t)))
                (a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) < δ := by
            intro δ hδ
            have hπ_diff_tend : Tendsto (fun n => ‖π_T (a n • s.position (γ_n n t)) -
                π_T (a n • s.position (Q.parameter n z_t))‖) (l : Filter ℕ) (𝓝 0) := by
              have h1 : Tendsto (fun n => π_T (a n • s.position (γ_n n t))) (l : Filter ℕ) (𝓝 w_t) := by
                have hc : Continuous (fun w : ℂ => w_node k w + t • step_vec w) := by
                  dsimp only [w_node, step_vec]; fun_prop
                exact (hc.continuousAt.tendsto.comp hw_s_lim).congr'
                  (hfn_props.mono fun n hn => (hn.2.2.1 t ht_Icc).symm)
              have h2 : Tendsto (fun n => π_T (a n • s.position (Q.parameter n z_t))) (l : Filter ℕ) (𝓝 w_t) := by
                rw [← hz_t_eq]
                exact π_T.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz_t_ball)))
              exact tendsto_zero_iff_norm_tendsto_zero.mp (by simpa [sub_self] using h1.sub h2)
            filter_upwards [hev_ok, hfn_props, hQ0,
              Metric.tendsto_nhds.mp hp_s_lim (min (δ_0 / 2) (r_u / 8)) (lt_min (half_pos hδ0_pos) (by positivity)),
              hunif_Q (r_u / 32) (by positivity),
              Metric.tendsto_nhds.mp hπ_diff_tend (δ / 2) (half_pos hδ)] with
              n ⟨hgn, _, hΦk_π, hΦk_ht⟩ hfn_n hQ0n hp_s_n hQn hπ_d
            let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
            have hemb_n : IsClosedEmbedding Y_n :=
              (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
            have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
              simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
            have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm)
                ((chartAt ℂ q) q) v), N q⟫ = 0 := by
              intro q v
              have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
                  a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
                (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
                  (by simp)).hasFDerivAt.const_smul (a n)).fderiv
              rw [hfd, _root_.smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
            obtain ⟨G_s, σ_s, _, hσ_s, hσ_lt_s, _, _⟩ := hmake_utg_sec n hgn (p_s n)
              ⟨emb w_T, ⟨w_T, hw_T_cb, rfl⟩, hp_s_n.trans_le (min_le_left _ _)⟩
            -- 1. `Q.parameter n z_t ∈ G_s.parameter '' ball 0 (r_u / 2)`!
            have hQz_in : Q.parameter n z_t ∈ G_s.parameter '' ball (0 : normalReferencePlane (N (p_s n))) (r_u / 2) := by
              refine connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit (p_s n))
                (half_pos hru_pos) (by linarith) (convex_ball (0 : ℂ) ρ_Q).isPreconnected
                ((hQcont n).mono (ball_subset_closedBall.trans hρQ_cl)) (mem_ball_self hρQ_pos)
                ⟨0, mem_ball_self (half_pos hru_pos), by rw [G_s.center, hQ0n]⟩ (fun z hz => ?_) z_t hz_t_ball
              have hd1 : dist (coordinateToEuclidean (Y_n (Q.parameter n z))) (coordinateToEuclidean (Q.position z)) < r_u / 16 := by
                have hd := hQn z (ball_subset_closedBall hz)
                rw [dist_eq_norm] at hd ⊢
                have hsq : ‖coordinateToEuclidean (Q.position z - Y_n (Q.parameter n z))‖ ≤
                    2 * ‖Q.position z - Y_n (Q.parameter n z)‖ := by
                  have h3 : ‖coordinateToEuclidean (Q.position z - Y_n (Q.parameter n z))‖ ^ 2 ≤
                      3 * ‖Q.position z - Y_n (Q.parameter n z)‖ ^ 2 := by
                    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
                    simp only [dotProduct, Fin.sum_univ_three]
                    set v := Q.position z - Y_n (Q.parameter n z)
                    have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                    have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                    have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                    have s0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                    have s1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                    have s2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                    change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2; linarith
                  apply le_of_sq_le_sq _ (by positivity); nlinarith [sq_nonneg ‖Q.position z - Y_n (Q.parameter n z)‖]
                rw [map_sub, norm_sub_rev] at hsq; linarith
              have hd2 : dist (coordinateToEuclidean (Q.position z)) (emb w_T) < r_u / 8 :=
                (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hz)).2.1
              have hd3 : dist (emb w_T) (coordinateToEuclidean (Y_n (p_s n))) < r_u / 8 := by
                rw [dist_comm]; simpa only [Y_n, map_smul] using hp_s_n.trans_le (min_le_right _ _)
              linarith [dist_triangle (coordinateToEuclidean (Y_n (Q.parameter n z)))
                (coordinateToEuclidean (Q.position z)) (emb w_T),
                dist_triangle (coordinateToEuclidean (Y_n (Q.parameter n z)))
                (emb w_T) (coordinateToEuclidean (Y_n (p_s n)))]
            -- 2. `γ_n n t ∈ G_s.parameter '' ball 0 (r_u / 2)`!
            have hγt_in : γ_n n t ∈ G_s.parameter '' ball (0 : normalReferencePlane (N (p_s n))) (r_u / 2) := by
              have hcnd_n : good_n n ∧ ∃ x ∈ K, dist (a n • coordinateToEuclidean (s.position (Φ_k n (w_seq n)))) x < δ_0 / 2 :=
                ⟨hgn, emb (w_node k (w_seq n)), ⟨w_node k (w_seq n), hw_node_cb k (Nat.le_of_succ_le hk_succ) _
                  (ball_subset_closedBall hfn_n.1), rfl⟩, by
                  rw [← map_smul, hdist_emb_of_proj _ _ (hΦk_π _ hfn_n.1)]; exact hΦk_ht _ hfn_n.1⟩
              let q_n := Φ_k n (w_seq n)
              let hdata_q := hmake_utg_sec n hcnd_n.1 q_n hcnd_n.2
              let G_q := hdata_q.choose
              let σ_q := hdata_q.choose_spec.choose
              let sec_q := hdata_q.choose_spec.choose_spec.choose
              obtain ⟨hσ_q, hσ_lt_q, _, hsec_q⟩ := hdata_q.choose_spec.choose_spec.choose_spec
              have hγ_eq (u : ℝ) : γ_n n u = G_q.complexParameter (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) := by
                dsimp only [γ_n]; split_ifs; rfl
              have hu_in (u : ℝ) (hu : u ∈ Icc T_s t) :
                  u • v_T (step_vec (w_seq n)) ∈ ball (0 : normalReferencePlane nT) (r_u / 6) := by
                have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hT_s_Icc.1.trans hu.1, hu.2.trans ht_Icc.2⟩
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu01.1, hv_T_norm]
                have : u * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ := mul_le_mul_of_nonneg_right hu01.2 (norm_nonneg _)
                linarith [hstep_norm _ (ball_subset_closedBall hfn_n.1)]
              have hγ_cont : ContinuousOn (γ_n n) (Icc T_s t) := by
                intro u hu
                have hsec_at : ContinuousAt sec_q (u • v_T (step_vec (w_seq n))) := (hsec_q _ (hu_in u hu)).2.2.1.continuousAt
                have hG_at : ContinuousAt (G_q.complexParameter (hN_unit q_n)) (sec_q (u • v_T (step_vec (w_seq n)))) :=
                  (G_q.continuous.comp (normalReferencePlaneCoordinates (hN_unit q_n)).continuous.continuousOn
                    (fun z hz => (normalReferencePlaneCoordinates_ball (hN_unit q_n)).mpr hz)).continuousAt
                    (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hsec_q _ (hu_in u hu)).1))
                have hlin : ContinuousAt (fun s : ℝ => s • v_T (step_vec (w_seq n))) u :=
                  continuousAt_id.smul continuousAt_const
                have hcomp : ContinuousAt (fun s => G_q.complexParameter (hN_unit q_n) (sec_q (s • v_T (step_vec (w_seq n))))) u :=
                  ContinuousAt.comp (f := fun s : ℝ => s • v_T (step_vec (w_seq n))) (hG_at.comp hsec_at) hlin
                exact (hcomp.congr (Filter.Eventually.of_forall fun s => (hγ_eq s).symm)).continuousWithinAt
              refine connected_image_subset_utg G_s hemb_n.isEmbedding hreg_n (hN_unit (p_s n))
                (half_pos hru_pos) (by linarith) isPreconnected_Icc hγ_cont
                (left_mem_Icc.mpr ht.1) ⟨0, mem_ball_self (half_pos hru_pos), G_s.center⟩ (fun u hu => ?_)
                t (right_mem_Icc.mpr ht.1)
              obtain ⟨hsb_u, hsp_u, _, _⟩ := hsec_q _ (hu_in u hu)
              obtain ⟨hsb_T, hsp_T, _, _⟩ := hsec_q _ (hu_in T_s (left_mem_Icc.mpr ht.1))
              have hd := utg_dist_le_two_proj G_q (hN_unit q_n) hemb_n.isEmbedding hreg_n hperp_n
                hB_pos.le hnT_unit hσ_q (by linarith [hσ_lt_q, h4Bru])
                (ball_subset_ball (by linarith) hsb_u) (ball_subset_ball (by linarith) hsb_T)
              dsimp only at hd
              have hp_diff : ((normalReferencePlane nT).orthogonalProjectionOnto
                  (G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) -
                   G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n))))) : E3) =
                  ((u - T_s) • v_T (step_vec (w_seq n)) : E3) := by
                have h1 : G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) -
                    G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n)))) =
                    (G_q.complexPosition (hN_unit q_n) (sec_q (u • v_T (step_vec (w_seq n)))) - G_q.complexPosition (hN_unit q_n) 0) -
                    (G_q.complexPosition (hN_unit q_n) (sec_q (T_s • v_T (step_vec (w_seq n)))) - G_q.complexPosition (hN_unit q_n) 0) := by abel
                rw [h1, map_sub, hsp_u, hsp_T, ← sub_smul]; rfl
              rw [hp_diff] at hd
              have hnu : ‖((u - T_s) • v_T (step_vec (w_seq n)) : E3)‖ < r_u / 80 := by
                change ‖(u - T_s) • v_T (step_vec (w_seq n))‖ < r_u / 80
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1), hv_T_norm]
                have hle1 : u - T_s ≤ 1 := by linarith [hu.2, ht_Icc.2, hT_s_Icc.1]
                have : (u - T_s) * ‖step_vec (w_seq n)‖ ≤ 1 * ‖step_vec (w_seq n)‖ :=
                  mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                linarith [hstep_norm _ (ball_subset_closedBall hfn_n.1)]
              have hd' : dist (coordinateToEuclidean (Y_n (γ_n n u))) (coordinateToEuclidean (Y_n (p_s n))) ≤
                  2 * ‖((u - T_s) • v_T (step_vec (w_seq n)) : E3)‖ := by
                rw [dist_eq_norm, show p_s n = γ_n n T_s from rfl, hγ_eq u, hγ_eq T_s]; exact hd
              linarith
            -- 3. Apply `utg_dist_le_two_proj` on `G_s` to `γ_n n t` and `Q.parameter n z_t`!
            obtain ⟨u₁, hu₁, hgu₁⟩ := hγt_in
            obtain ⟨u₂, hu₂, hgu₂⟩ := hQz_in
            let z₁ : ℂ := (normalReferencePlaneCoordinates (hN_unit (p_s n))).symm u₁
            let z₂ : ℂ := (normalReferencePlaneCoordinates (hN_unit (p_s n))).symm u₂
            have hz₁_b : z₁ ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit (p_s n))]
              simpa [z₁] using ball_subset_ball (by linarith) hu₁
            have hz₂_b : z₂ ∈ ball (0 : ℂ) r_u := by
              rw [← normalReferencePlaneCoordinates_ball (hN_unit (p_s n))]
              simpa [z₂] using ball_subset_ball (by linarith) hu₂
            have hd := utg_dist_le_two_proj G_s (hN_unit (p_s n)) hemb_n.isEmbedding hreg_n hperp_n
              hB_pos.le hnT_unit hσ_s (by linarith [hσ_lt_s, h4Bru]) hz₁_b hz₂_b
            dsimp only at hd
            have h1 : G_s.complexPosition (hN_unit (p_s n)) z₁ = a n • coordinateToEuclidean (s.position (γ_n n t)) := by
              change coordinateToEuclidean (Y_n (G_s.parameter (normalReferencePlaneCoordinates (hN_unit (p_s n)) z₁))) = _
              simp [z₁, hgu₁, Y_n, map_smul]
            have h2 : G_s.complexPosition (hN_unit (p_s n)) z₂ =
                a n • coordinateToEuclidean (s.position (Q.parameter n z_t)) := by
              change coordinateToEuclidean (Y_n (G_s.parameter (normalReferencePlaneCoordinates (hN_unit (p_s n)) z₂))) = _
              simp [z₂, hgu₂, Y_n, map_smul]
            rw [h1, h2, ← dist_eq_norm] at hd
            have hpr : ‖((normalReferencePlane nT).orthogonalProjectionOnto
                (a n • coordinateToEuclidean (s.position (γ_n n t)) -
                 a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) : E3)‖ =
                ‖π_T (a n • s.position (γ_n n t)) - π_T (a n • s.position (Q.parameter n z_t))‖ := by
              have heq : (normalReferencePlane nT).orthogonalProjectionOnto
                  (a n • coordinateToEuclidean (s.position (γ_n n t)) -
                   a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) =
                  v_T (π_T (a n • s.position (γ_n n t)) - π_T (a n • s.position (Q.parameter n z_t))) := by
                rw [map_sub, ← map_smul, ← map_smul, hproj_eq_vT, hproj_eq_vT, map_sub]
              rw [heq]; exact hv_T_norm _
            rw [hpr] at hd
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hπ_d
            linarith
          have hQt_ht : Tendsto (fun n => T (a n • s.position (Q.parameter n z_t)) 2) (l : Filter ℕ) (𝓝 c) := by
            have h1 : Tendsto (fun n => T (a n • s.position (Q.parameter n z_t)) 2) (l : Filter ℕ)
                (𝓝 (T (Q.position z_t) 2)) :=
              ((continuous_apply 2).comp T.continuous).continuousAt.tendsto.comp
                (Q.values.tendsto_at (hρQ_cl (ball_subset_closedBall hz_t_ball)))
            rwa [hQ_flat z_t hz_t_ball] at h1
          have hfnt_zero : Tendsto (fun n => f_n n t) (l : Filter ℕ) (𝓝 0) := by
            rw [Metric.tendsto_nhds]; intro γ hγ
            filter_upwards [hdist_zero (γ / 2) (half_pos hγ),
              Metric.tendsto_nhds.mp hQt_ht (γ / 2) (half_pos hγ)] with n hdn hqn
            rw [Real.dist_eq, sub_zero]; dsimp only [f_n]
            have hdiff : |T (a n • s.position (γ_n n t)) 2 - T (a n • s.position (Q.parameter n z_t)) 2| ≤
                dist (a n • coordinateToEuclidean (s.position (γ_n n t)))
                  (a n • coordinateToEuclidean (s.position (Q.parameter n z_t))) := by
              rw [dist_eq_norm, ← hinner_nT, ← hinner_nT, ← map_smul, ← map_smul, ← inner_sub_left]
              simpa [hnT_unit] using abs_real_inner_le_norm
                (coordinateToEuclidean (a n • s.position (γ_n n t)) -
                 coordinateToEuclidean (a n • s.position (Q.parameter n z_t))) nT
            rw [Real.dist_eq] at hqn
            have htri := abs_add_le (T (a n • s.position (γ_n n t)) 2 - T (a n • s.position (Q.parameter n z_t)) 2)
              (T (a n • s.position (Q.parameter n z_t)) 2 - c)
            rw [sub_add_sub_cancel] at htri
            linarith
          exact tendsto_nhds_unique (hf_tend t ht_Icc) hfnt_zero
        have hmem_bigger : T_s + ρ_t ∈ S_z := by
          refine ⟨⟨by linarith [hT_s_Icc.1, hρt_pos], hT_plus_le⟩, fun s hs => ?_⟩
          rcases le_or_gt s T_s with hle | hgt
          · exact hT_s_in_Sz.2 s ⟨hs.1, hle⟩
          · exact hzero_ext s ⟨hgt.le, hs.2⟩
        have hle_sup : T_s + ρ_t ≤ T_s := le_csSup hSz_bdd hmem_bigger
        linarith
      exact ⟨Φ_next, hreg_next, hconv_next⟩
  -- Specialize induction to `k = M_step`!
  obtain ⟨Φ_M, hΦM_reg, hΦM_conv⟩ := hind M_step (le_refl M_step)
  filter_upwards [hΦM_reg, hΦM_conv η hη_pos] with n ⟨hcont, hsm, hπ⟩ hht
  refine ⟨Φ_M n, fun w => T (a n • s.position (Φ_M n w)) 2, hcont, hsm, fun w hw => (hht w hw).le, fun w hw => ?_⟩
  have hwM : w_node M_step w = w := by
    simp only [w_node, Complex.real_smul]; rw [div_self hM_pos.ne']; push_cast; ring
  exact hT_eq_of_proj _ w ((hπ w hw).trans hwM)


/-! ### Part 2: Quantitative Exterior Slab Regularity (Horizontal and `x₁` Cases) -/

/-- **Two-Plane Exterior Regularity & Quantitative Curvature Bound (Horizontal Case)**:
given any two distinct nonzero horizontal flat blowdown planes `c₁ < c₂`, there is a universal
constant `M_slab > 0` (depending only on `cm`) such that for EVERY point `p : E3` whose horizontal
radius `ρ = √(p 0 ^ 2 + p 1 ^ 2)` satisfies `M_slab * max |p 2 - c₁| |p 2 - c₂| < ρ`:
1. `p ∉ S`, and
2. in a neighborhood `ball p δ`, `a n • s` has `l`-eventually `surfaceCurvatureScale ≤ 30 / ρ`. -/
theorem horizontal_two_planes_exterior_regular
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p : E3,
          let ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
          M_slab * max |p 2 - c₁| |p 2 - c₂| < ρ →
          p ∉ S ∧
          ∃ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
            dist (a n • coordinateToEuclidean (s.position q)) p < δ →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ := by
  obtain ⟨ε_OS, B_os, hε_pos, _, hB_pos, htwo_graphs⟩ :=
    dilated_surface_curvature_bound_of_two_ordered_graphs cm s
  refine ⟨480 / ε_OS, by positivity, ?_⟩
  intro c₁ c₂ hc12 hc₁_ne hc₂_ne hflat₁ hflat₂ p ρ hρ_big
  have hmax_pos : 0 < max |p 2 - c₁| |p 2 - c₂| := by
    have hdiff : 0 < c₂ - c₁ := sub_pos.mpr hc12
    have hsum : c₂ - c₁ ≤ |p 2 - c₁| + |p 2 - c₂| := by
      have h1 : (p 2 - c₁) - (p 2 - c₂) = c₂ - c₁ := by ring
      calc c₂ - c₁ = |(p 2 - c₁) - (p 2 - c₂)| := by rw [h1, abs_of_pos hdiff]
        _ ≤ |p 2 - c₁| + |p 2 - c₂| := abs_sub _ _
    linarith [le_max_left |p 2 - c₁| |p 2 - c₂|, le_max_right |p 2 - c₁| |p 2 - c₂|]
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_big
  let r₁ : ℝ := ρ / 30
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hS₁ : S ∩ {y : E3 | y 2 = c₁} = {coordinateToEuclidean ![0, 0, c₁]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc₁_ne hflat₁
  have hS₂ : S ∩ {y : E3 | y 2 = c₂} = {coordinateToEuclidean ![0, 0, c₂]} :=
    horizontal_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc₂_ne hflat₂
  let T := ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)
  have hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v := fun _ _ => rfl
  let w₀ : ℂ := ⟨p 0, p 1⟩
  have hw₀_norm : ‖w₀‖ = ρ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hρ_pos.le).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
    simp only [w₀]; ring
  have hρ_le_norm : ρ ≤ ‖p‖ := by
    apply (sq_le_sq₀ hρ_pos.le (norm_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    change p 0 ^ 2 + p 1 ^ 2 ≤ p 0 * p 0 + p 1 * p 1 + p 2 * p 2
    nlinarith [sq_nonneg (p 2)]
  have hdisk_ne0 : ∀ w ∈ closedBall w₀ (12 * r₁), w ≠ 0 := by
    intro w hw hw0
    subst hw0
    have h1 : ‖w₀‖ ≤ 12 * r₁ := by simpa [mem_closedBall, dist_eq_norm] using hw
    rw [hw₀_norm] at h1; dsimp [r₁] at h1; linarith
  have hK_reg_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e3 c')
      (hSc : S ∩ {y : E3 | y 2 = c'} = {coordinateToEuclidean ![0, 0, c']}) :
      ∀ w ∈ closedBall w₀ (12 * r₁), coordinateToEuclidean (T.symm ![w.re, w.im, c']) ∈ L \ S := by
    intro w hw
    refine ⟨hfl.2.1 (by change ⟪coordinateToEuclidean (T.symm ![w.re, w.im, c']), e3⟫ = c'; rw [inner_e3_eq_9e]; rfl),
      fun hS => ?_⟩
    have hmem : coordinateToEuclidean ![w.re, w.im, c'] ∈ S ∩ {y : E3 | y 2 = c'} := ⟨hS, rfl⟩
    rw [hSc, mem_singleton_iff] at hmem
    apply hdisk_ne0 w hw
    exact Complex.ext (congrArg (fun v : E3 => v 0) hmem) (congrArg (fun v : E3 => v 1) hmem)
  have hK_tan_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e3 c')
      (hSc : S ∩ {y : E3 | y 2 = c'} = {coordinateToEuclidean ![0, 0, c']}) :
      ∀ w ∈ closedBall w₀ (12 * r₁),
        ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c'])),
          ∀ v ∈ A.tangentPlane z, (T v) 2 = 0 := by
    intro w hw z hz v hv
    have h0 := hfl.2.2.2 _ (hK_reg_of c' hfl hSc w hw) (by rw [inner_e3_eq_9e]; rfl) z hz v hv
    simpa [inner_e3_eq_9e, T] using h0
  let δ_g : ℝ := min ((c₂ - c₁) / 4) (ε_OS * r₁ / 16)
  have hδg_pos : 0 < δ_g := lt_min (by linarith) (by positivity)
  have hgr1 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c₁ (12 * r₁) δ_g (by positivity) hδg_pos
    (hK_reg_of c₁ hflat₁ hS₁) (hK_tan_of c₁ hflat₁ hS₁)
  have hgr2 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c₂ (12 * r₁) δ_g (by positivity) hδg_pos
    (hK_reg_of c₂ hflat₂ hS₂) (hK_tan_of c₂ hflat₂ hS₂)
  have hfar_ev : ∀ᶠ n in atTop, a n * B_os + 12 * r₁ ≤ ‖p‖ := by
    have h1 : 0 < (‖p‖ - 12 * r₁) / B_os := by
      apply div_pos _ hB_pos; dsimp [r₁]; linarith
    filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
    have := (lt_div_iff₀ hB_pos).mp hn; linarith
  have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_os + 12 * r₁ ≤ ‖p‖ := hfiner hfar_ev
  have hmax_le : max |p 2 - c₁| |p 2 - c₂| ≤ ε_OS * r₁ / 16 := by
    have h1 : 480 * max |p 2 - c₁| |p 2 - c₂| < ε_OS * ρ := by
      have hmul := mul_lt_mul_of_pos_left hρ_big hε_pos
      have hsimp : ε_OS * (480 / ε_OS * max |p 2 - c₁| |p 2 - c₂|) =
          480 * max |p 2 - c₁| |p 2 - c₂| := by
        field_simp [hε_pos.ne']
      linarith
    dsimp [r₁]; linarith
  have hbound_ev : ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      dist (a n • coordinateToEuclidean (s.position q)) p < ε_OS * r₁ / 4 →
      surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ := by
    filter_upwards [hgr1, hgr2, hfar_l] with n ⟨Φ₁, g₁, hΦ₁c, hg₁s, hg₁b, hg₁on⟩
      ⟨Φ₂, g₂, hΦ₂c, hg₂s, hg₂b, hg₂on⟩ hfar_n q hq_dist
    have hπp : spatialGraphProjection 0 1 (T (WithLp.ofLp p)) = w₀ := by
      apply Complex.ext <;> simp [T, w₀, spatialGraphProjection]
    have hzp : (T (WithLp.ofLp p)) 2 = p 2 := rfl
    have hle := htwo_graphs (a n) r₁ (A.positive n) hr₁_pos p hfar_n T hT_orth Φ₁ Φ₂ g₁ g₂
      (by dsimp only; rwa [hπp]) (by dsimp only; rwa [hπp])
      (by dsimp only; rwa [hπp]) (by dsimp only; rwa [hπp])
      (fun w hw => by
        dsimp only at hw; rw [hπp] at hw
        have h1 := (abs_le.mp (hg₁b w hw)).2
        have h2 := (abs_le.mp (hg₂b w hw)).1
        have hdg : δ_g ≤ (c₂ - c₁) / 4 := min_le_left _ _
        linarith)
      (fun w hw => by
        dsimp only at hw ⊢; rw [hπp] at hw; rw [hzp]
        have h1 := hg₁b w hw
        have h2 := hg₂b w hw
        have hdg : δ_g ≤ ε_OS * r₁ / 16 := min_le_right _ _
        have hc1 : |c₁ - p 2| ≤ ε_OS * r₁ / 16 := by
          rw [abs_sub_comm]; exact (le_max_left _ _).trans hmax_le
        have hc2 : |c₂ - p 2| ≤ ε_OS * r₁ / 16 := by
          rw [abs_sub_comm]; exact (le_max_right _ _).trans hmax_le
        constructor
        · calc |g₁ w - p 2| = |(g₁ w - c₁) + (c₁ - p 2)| := by ring_nf
            _ ≤ |g₁ w - c₁| + |c₁ - p 2| := abs_add_le _ _
            _ ≤ δ_g + ε_OS * r₁ / 16 := add_le_add h1 hc1
            _ ≤ ε_OS * r₁ / 8 := by linarith
        · calc |g₂ w - p 2| = |(g₂ w - c₂) + (c₂ - p 2)| := by ring_nf
            _ ≤ |g₂ w - c₂| + |c₂ - p 2| := abs_add_le _ _
            _ ≤ δ_g + ε_OS * r₁ / 16 := add_le_add h2 hc2
            _ ≤ ε_OS * r₁ / 8 := by linarith)
      (fun w hw => by dsimp only at hw; rw [hπp] at hw; exact ⟨hg₁on w hw, hg₂on w hw⟩)
      q hq_dist
    have hinv_eq : 1 / r₁ = 30 / ρ := by
      dsimp [r₁]; field_simp [hρ_pos.ne']
    rwa [hinv_eq] at hle
  refine ⟨?_, ε_OS * r₁ / 4, by positivity, hbound_ev⟩
  intro hpS
  have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ ball p (ε_OS * r₁ / 4) ∧
      30 / ρ < surfaceCurvatureScale (fun w => a n • s.position w) q :=
    hfiner (blowup p hpS (ball p (ε_OS * r₁ / 4)) (ball_mem_nhds p (by positivity)) (30 / ρ))
  obtain ⟨n, hbd, q, hq_ball, hq_hi⟩ := (hbound_ev.and hbl_ev).exists
  exact hq_hi.not_ge (hbd q (mem_ball.mp hq_ball))

/-- **Singular Cylinder Bound in a Horizontal Slab**:
between any two nonzero horizontal flat blowdown planes `c₁ < c₂`, every singular point `p ∈ S`
with `c₁ ≤ p 2 ≤ c₂` lies inside the bounded vertical cylinder `√(p 0 ^ 2 + p 1 ^ 2) ≤ M_slab * (c₂ - c₁)`. -/
theorem horizontal_slab_singular_cylinder_bound
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p ∈ S, c₁ ≤ p 2 → p 2 ≤ c₂ →
          Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ M_slab * (c₂ - c₁) := by
  obtain ⟨M_slab, hM_pos, hreg⟩ :=
    horizontal_two_planes_exterior_regular cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
  refine ⟨M_slab, hM_pos, fun {c₁ c₂} hc12 hc1 hc2 hf1 hf2 p hpS hp1 hp2 => ?_⟩
  by_contra hgt
  push Not at hgt
  have hmax : max |p 2 - c₁| |p 2 - c₂| ≤ c₂ - c₁ := by
    apply max_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hp2)]; linarith
  have hlt : M_slab * max |p 2 - c₁| |p 2 - c₂| < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax hM_pos.le) hgt
  exact (hreg hc12 hc1 hc2 hf1 hf2 p hlt).1 hpS

/-- **Two-Plane Exterior Regularity & Quantitative Curvature Bound (`x₁` Case)**:
symmetric version for `IsFlatBlowdownPlane A e1 c₁`, `IsFlatBlowdownPlane A e1 c₂`. -/
theorem x1_two_planes_exterior_regular
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e1 c₁ → IsFlatBlowdownPlane A e1 c₂ →
        ∀ p : E3,
          let ρ := Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
          M_slab * max |p 0 - c₁| |p 0 - c₂| < ρ →
          p ∉ S ∧
          ∃ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
            dist (a n • coordinateToEuclidean (s.position q)) p < δ →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ := by
  obtain ⟨ε_OS, B_os, hε_pos, _, hB_pos, htwo_graphs⟩ :=
    dilated_surface_curvature_bound_of_two_ordered_graphs cm s
  refine ⟨480 / ε_OS, by positivity, ?_⟩
  intro c₁ c₂ hc12 hc₁_ne hc₂_ne hflat₁ hflat₂ p ρ hρ_big
  have hmax_pos : 0 < max |p 0 - c₁| |p 0 - c₂| := by
    have hdiff : 0 < c₂ - c₁ := sub_pos.mpr hc12
    have hsum : c₂ - c₁ ≤ |p 0 - c₁| + |p 0 - c₂| := by
      have h1 : (p 0 - c₁) - (p 0 - c₂) = c₂ - c₁ := by ring
      calc c₂ - c₁ = |(p 0 - c₁) - (p 0 - c₂)| := by rw [h1, abs_of_pos hdiff]
        _ ≤ |p 0 - c₁| + |p 0 - c₂| := abs_sub _ _
    linarith [le_max_left |p 0 - c₁| |p 0 - c₂|, le_max_right |p 0 - c₁| |p 0 - c₂|]
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_big
  let r₁ : ℝ := ρ / 30
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hS₁ : S ∩ {y : E3 | y 0 = c₁} = {coordinateToEuclidean ![c₁, 0, 0]} :=
    x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc₁_ne hflat₁
  have hS₂ : S ∩ {y : E3 | y 0 = c₂} = {coordinateToEuclidean ![c₂, 0, 0]} :=
    x1_plane_unique_singular_point cm cm2 s horizontal vertical a shrinks hfiner A
      blowup regular hits outside hc₂_ne hflat₂
  let swap02_lin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![v 2, v 1, v 0]
      invFun := fun v => ![v 2, v 1, v 0]
      map_add' := fun u v => by ext j; fin_cases j <;> simp
      map_smul' := fun r v => by ext j; fin_cases j <;> simp
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp }
  let T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := swap02_lin.toContinuousLinearEquiv
  have hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v := fun u v => by
    simp only [T, swap02_lin, dotProduct, Fin.sum_univ_three]
    change u 2 * v 2 + u 1 * v 1 + u 0 * v 0 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hT_symm_vec (a₀ a₁ a₂ : ℝ) : T.symm ![a₀, a₁, a₂] = ![a₂, a₁, a₀] := by
    ext j; fin_cases j <;> rfl
  let w₀ : ℂ := ⟨p 2, p 1⟩
  have hw₀_norm : ‖w₀‖ = ρ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hρ_pos.le).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
    simp only [w₀]; ring
  have hρ_le_norm : ρ ≤ ‖p‖ := by
    apply (sq_le_sq₀ hρ_pos.le (norm_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    change p 1 ^ 2 + p 2 ^ 2 ≤ p 0 * p 0 + p 1 * p 1 + p 2 * p 2
    nlinarith [sq_nonneg (p 0)]
  have hdisk_ne0 : ∀ w ∈ closedBall w₀ (12 * r₁), w ≠ 0 := by
    intro w hw hw0
    subst hw0
    have h1 : ‖w₀‖ ≤ 12 * r₁ := by simpa [mem_closedBall, dist_eq_norm] using hw
    rw [hw₀_norm] at h1; dsimp [r₁] at h1; linarith
  have hK_reg_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e1 c')
      (hSc : S ∩ {y : E3 | y 0 = c'} = {coordinateToEuclidean ![c', 0, 0]}) :
      ∀ w ∈ closedBall w₀ (12 * r₁), coordinateToEuclidean (T.symm ![w.re, w.im, c']) ∈ L \ S := by
    intro w hw
    rw [hT_symm_vec]
    refine ⟨hfl.2.1 (by change ⟪coordinateToEuclidean ![c', w.im, w.re], e1⟫ = c'; rw [inner_e1_eq_9e]; rfl),
      fun hS => ?_⟩
    have hmem : coordinateToEuclidean ![c', w.im, w.re] ∈ S ∩ {y : E3 | y 0 = c'} := ⟨hS, rfl⟩
    rw [hSc, mem_singleton_iff] at hmem
    apply hdisk_ne0 w hw
    exact Complex.ext (congrArg (fun v : E3 => v 2) hmem) (congrArg (fun v : E3 => v 1) hmem)
  have hK_tan_of (c' : ℝ) (hfl : IsFlatBlowdownPlane A e1 c')
      (hSc : S ∩ {y : E3 | y 0 = c'} = {coordinateToEuclidean ![c', 0, 0]}) :
      ∀ w ∈ closedBall w₀ (12 * r₁),
        ∀ z ∈ A.leaf (coordinateToEuclidean (T.symm ![w.re, w.im, c'])),
          ∀ v ∈ A.tangentPlane z, (T v) 2 = 0 := by
    intro w hw z hz v hv
    have h0 := hfl.2.2.2 _ (hK_reg_of c' hfl hSc w hw)
      (by rw [hT_symm_vec, inner_e1_eq_9e]; rfl) z hz v hv
    simpa [inner_e1_eq_9e, T, swap02_lin] using h0
  let δ_g : ℝ := min ((c₂ - c₁) / 4) (ε_OS * r₁ / 16)
  have hδg_pos : 0 < δ_g := lt_min (by linarith) (by positivity)
  have hgr1 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c₁ (12 * r₁) δ_g (by positivity) hδg_pos
    (hK_reg_of c₁ hflat₁ hS₁) (hK_tan_of c₁ hflat₁ hS₁)
  have hgr2 := regular_rotated_graph_on_compact_disk hN_cont hN_unit hN_perp A hfiner regular hits outside
    T hT_orth w₀ c₂ (12 * r₁) δ_g (by positivity) hδg_pos
    (hK_reg_of c₂ hflat₂ hS₂) (hK_tan_of c₂ hflat₂ hS₂)
  have hfar_ev : ∀ᶠ n in atTop, a n * B_os + 12 * r₁ ≤ ‖p‖ := by
    have h1 : 0 < (‖p‖ - 12 * r₁) / B_os := by
      apply div_pos _ hB_pos; dsimp [r₁]; linarith
    filter_upwards [shrinks.eventually (eventually_lt_nhds h1)] with n hn
    have := (lt_div_iff₀ hB_pos).mp hn; linarith
  have hfar_l : ∀ᶠ n in (l : Filter ℕ), a n * B_os + 12 * r₁ ≤ ‖p‖ := hfiner hfar_ev
  have hmax_le : max |p 0 - c₁| |p 0 - c₂| ≤ ε_OS * r₁ / 16 := by
    have h1 : 480 * max |p 0 - c₁| |p 0 - c₂| < ε_OS * ρ := by
      have hmul := mul_lt_mul_of_pos_left hρ_big hε_pos
      have hsimp : ε_OS * (480 / ε_OS * max |p 0 - c₁| |p 0 - c₂|) =
          480 * max |p 0 - c₁| |p 0 - c₂| := by
        field_simp [hε_pos.ne']
      linarith
    dsimp [r₁]; linarith
  have hbound_ev : ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      dist (a n • coordinateToEuclidean (s.position q)) p < ε_OS * r₁ / 4 →
      surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ := by
    filter_upwards [hgr1, hgr2, hfar_l] with n ⟨Φ₁, g₁, hΦ₁c, hg₁s, hg₁b, hg₁on⟩
      ⟨Φ₂, g₂, hΦ₂c, hg₂s, hg₂b, hg₂on⟩ hfar_n q hq_dist
    have hπp : spatialGraphProjection 0 1 (T (WithLp.ofLp p)) = w₀ := by
      apply Complex.ext <;> simp [T, swap02_lin, w₀, spatialGraphProjection]
    have hzp : (T (WithLp.ofLp p)) 2 = p 0 := rfl
    have hle := htwo_graphs (a n) r₁ (A.positive n) hr₁_pos p hfar_n T hT_orth Φ₁ Φ₂ g₁ g₂
      (by dsimp only; rwa [hπp]) (by dsimp only; rwa [hπp])
      (by dsimp only; rwa [hπp]) (by dsimp only; rwa [hπp])
      (fun w hw => by
        dsimp only at hw; rw [hπp] at hw
        have h1 := (abs_le.mp (hg₁b w hw)).2
        have h2 := (abs_le.mp (hg₂b w hw)).1
        have hdg : δ_g ≤ (c₂ - c₁) / 4 := min_le_left _ _
        linarith)
      (fun w hw => by
        dsimp only at hw ⊢; rw [hπp] at hw; rw [hzp]
        have h1 := hg₁b w hw
        have h2 := hg₂b w hw
        have hdg : δ_g ≤ ε_OS * r₁ / 16 := min_le_right _ _
        have hc1 : |c₁ - p 0| ≤ ε_OS * r₁ / 16 := by
          rw [abs_sub_comm]; exact (le_max_left _ _).trans hmax_le
        have hc2 : |c₂ - p 0| ≤ ε_OS * r₁ / 16 := by
          rw [abs_sub_comm]; exact (le_max_right _ _).trans hmax_le
        constructor
        · calc |g₁ w - p 0| = |(g₁ w - c₁) + (c₁ - p 0)| := by ring_nf
            _ ≤ |g₁ w - c₁| + |c₁ - p 0| := abs_add_le _ _
            _ ≤ δ_g + ε_OS * r₁ / 16 := add_le_add h1 hc1
            _ ≤ ε_OS * r₁ / 8 := by linarith
        · calc |g₂ w - p 0| = |(g₂ w - c₂) + (c₂ - p 0)| := by ring_nf
            _ ≤ |g₂ w - c₂| + |c₂ - p 0| := abs_add_le _ _
            _ ≤ δ_g + ε_OS * r₁ / 16 := add_le_add h2 hc2
            _ ≤ ε_OS * r₁ / 8 := by linarith)
      (fun w hw => by dsimp only at hw; rw [hπp] at hw; exact ⟨hg₁on w hw, hg₂on w hw⟩)
      q hq_dist
    have hinv_eq : 1 / r₁ = 30 / ρ := by
      dsimp [r₁]; field_simp [hρ_pos.ne']
    rwa [hinv_eq] at hle
  refine ⟨?_, ε_OS * r₁ / 4, by positivity, hbound_ev⟩
  intro hpS
  have hbl_ev : ∀ᶠ n in (l : Filter ℕ), ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ ball p (ε_OS * r₁ / 4) ∧
      30 / ρ < surfaceCurvatureScale (fun w => a n • s.position w) q :=
    hfiner (blowup p hpS (ball p (ε_OS * r₁ / 4)) (ball_mem_nhds p (by positivity)) (30 / ρ))
  obtain ⟨n, hbd, q, hq_ball, hq_hi⟩ := (hbound_ev.and hbl_ev).exists
  exact hq_hi.not_ge (hbd q (mem_ball.mp hq_ball))

/-- **Singular Cylinder Bound in an `x₁`-Slab**:
between any two nonzero `x₁`-flat blowdown planes `c₁ < c₂`, every singular point `p ∈ S`
with `c₁ ≤ p 0 ≤ c₂` lies inside the bounded cylinder `√(p 1 ^ 2 + p 2 ^ 2) ≤ M_slab * (c₂ - c₁)`. -/
theorem x1_slab_singular_cylinder_bound
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e1 c₁ → IsFlatBlowdownPlane A e1 c₂ →
        ∀ p ∈ S, c₁ ≤ p 0 → p 0 ≤ c₂ →
          Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ M_slab * (c₂ - c₁) := by
  obtain ⟨M_slab, hM_pos, hreg⟩ :=
    x1_two_planes_exterior_regular cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
  refine ⟨M_slab, hM_pos, fun {c₁ c₂} hc12 hc1 hc2 hf1 hf2 p hpS hp1 hp2 => ?_⟩
  by_contra hgt
  push Not at hgt
  have hmax : max |p 0 - c₁| |p 0 - c₂| ≤ c₂ - c₁ := by
    apply max_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hp2)]; linarith
  have hlt : M_slab * max |p 0 - c₁| |p 0 - c₂| < Real.sqrt (p 1 ^ 2 + p 2 ^ 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax hM_pos.le) hgt
  exact (hreg hc12 hc1 hc2 hf1 hf2 p hlt).1 hpS

/-! ### Part 3: Closedness of Horizontal and `x₁` Flat Blowdown Plane Families -/

/-- The set of heights `{c : ℝ | IsFlatBlowdownPlane A e3 c}` is closed in `ℝ`. -/
theorem flat_horizontal_planes_isClosed
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    IsClosed {c : ℝ | IsFlatBlowdownPlane A e3 c} := by
  obtain ⟨M_slab, hM_pos, htwo_reg⟩ :=
    horizontal_two_planes_exterior_regular cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
  rw [← isSeqClosed_iff_isClosed]
  intro seq c hseq htend
  by_cases hhit : ∃ k, seq k = c
  · obtain ⟨k, hk⟩ := hhit; exact hk ▸ hseq k
  · push Not at hhit
    -- Extract a monotone subsequence converging strictly from above or strictly from below
    have hreg_pt (c₁ c₂ : ℝ) (hc12 : c₁ < c₂) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
        (hf1 : IsFlatBlowdownPlane A e3 c₁) (hf2 : IsFlatBlowdownPlane A e3 c₂) :
        ∃ y₀ : E3, ⟪y₀, e3⟫ = c ∧ y₀ ∉ S := by
      let R : ℝ := M_slab * max |c - c₁| |c - c₂| + 1
      have hR_pos : 0 < R := by
        have h1 : 0 ≤ M_slab * max |c - c₁| |c - c₂| :=
          mul_nonneg hM_pos.le (le_trans (abs_nonneg _) (le_max_left _ _))
        linarith
      let y₀ : E3 := coordinateToEuclidean ![R, 0, c]
      refine ⟨y₀, by rw [inner_e3_eq_9e]; rfl, ?_⟩
      have hρ : Real.sqrt (y₀ 0 ^ 2 + y₀ 1 ^ 2) = R := by
        change Real.sqrt (R ^ 2 + 0 ^ 2) = R
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR_pos.le]
      have hlt : M_slab * max |y₀ 2 - c₁| |y₀ 2 - c₂| < Real.sqrt (y₀ 0 ^ 2 + y₀ 1 ^ 2) := by
        rw [hρ]; change M_slab * max |c - c₁| |c - c₂| < M_slab * max |c - c₁| |c - c₂| + 1
        linarith
      exact (htwo_reg hc12 hc1 hc2 hf1 hf2 y₀ hlt).1
    by_cases hgt : ∃ᶠ k in atTop, c < seq k
    · obtain ⟨φ, hφ_mono, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hgt
      have ht_sub : Tendsto (seq ∘ φ) atTop (𝓝 c) := htend.comp hφ_mono.tendsto_atTop
      by_cases hc0 : c = 0
      · subst hc0
        exact (isFlatBlowdownPlane_e3_zero_of_dense_pos cm cm2 s horizontal vertical
          hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside fun ε hε => by
            obtain ⟨k, hk⟩ := (ht_sub.eventually (eventually_lt_nhds hε)).exists
            exact ⟨seq (φ k), ⟨hφ_gt k, hk⟩, hseq (φ k)⟩).2
      · -- Pick two distinct nonzero values in `seq ∘ φ`
        have hne0_ev : ∀ᶠ k in atTop, seq (φ k) ≠ 0 :=
          ht_sub.eventually (isOpen_ne.mem_nhds hc0)
        obtain ⟨k₁, hk₁_ne0⟩ := hne0_ev.exists
        have hlt_ev : ∀ᶠ k in atTop, seq (φ k) < seq (φ k₁) :=
          ht_sub.eventually (eventually_lt_nhds (hφ_gt k₁))
        obtain ⟨k₂, hk₂_ne0, hk₂_lt⟩ := (hne0_ev.and hlt_ev).exists
        obtain ⟨y₀, hy₀_P, hy₀_notS⟩ :=
          hreg_pt (seq (φ k₂)) (seq (φ k₁)) hk₂_lt hk₂_ne0 hk₁_ne0 (hseq (φ k₂)) (hseq (φ k₁))
        exact isFlatBlowdownPlane_of_tendsto_gt A e3_norm_eq_one_9e hφ_gt ht_sub
          (fun k => hseq (φ k)) hy₀_P hy₀_notS
    · have hlt_freq : ∃ᶠ k in atTop, seq k < c := by
        rw [Filter.not_frequently] at hgt
        refine (hgt.mono fun k hk => lt_of_le_of_ne (not_lt.mp hk) (hhit k)).frequently
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hlt_freq
      have ht_sub : Tendsto (seq ∘ φ) atTop (𝓝 c) := htend.comp hφ_mono.tendsto_atTop
      by_cases hc0 : c = 0
      · subst hc0
        exact (isFlatBlowdownPlane_e3_zero_of_dense_pos cm cm2 s horizontal vertical
          hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside fun ε hε => by
            obtain ⟨k, hk⟩ := (ht_sub.eventually (eventually_gt_nhds (neg_lt_zero.mpr hε))).exists
            change -ε < seq (φ k) at hk
            refine ⟨-seq (φ k), ⟨neg_pos.mpr (hφ_lt k), by linarith⟩, ?_⟩
            exact flat_plane_e3_neg s horizontal vertical A blowup regular hits outside (hseq (φ k))).2
      · have hne0_ev : ∀ᶠ k in atTop, seq (φ k) ≠ 0 :=
          ht_sub.eventually (isOpen_ne.mem_nhds hc0)
        obtain ⟨k₁, hk₁_ne0⟩ := hne0_ev.exists
        have hgt_ev : ∀ᶠ k in atTop, seq (φ k₁) < seq (φ k) :=
          ht_sub.eventually (eventually_gt_nhds (hφ_lt k₁))
        obtain ⟨k₂, hk₂_ne0, hk₂_gt⟩ := (hne0_ev.and hgt_ev).exists
        obtain ⟨y₀, hy₀_P, hy₀_notS⟩ :=
          hreg_pt (seq (φ k₁)) (seq (φ k₂)) hk₂_gt hk₁_ne0 hk₂_ne0 (hseq (φ k₁)) (hseq (φ k₂))
        exact isFlatBlowdownPlane_of_tendsto_lt A e3_norm_eq_one_9e hφ_lt ht_sub
          (fun k => hseq (φ k)) hy₀_P hy₀_notS

/-- The set of offsets `{c : ℝ | IsFlatBlowdownPlane A e1 c}` is closed in `ℝ`. -/
theorem flat_x1_planes_isClosed
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    IsClosed {c : ℝ | IsFlatBlowdownPlane A e1 c} := by
  obtain ⟨M_slab, hM_pos, htwo_reg⟩ :=
    x1_two_planes_exterior_regular cm cm2 s horizontal vertical
      hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside
  rw [← isSeqClosed_iff_isClosed]
  intro seq c hseq htend
  by_cases hhit : ∃ k, seq k = c
  · obtain ⟨k, hk⟩ := hhit; exact hk ▸ hseq k
  · push Not at hhit
    have hreg_pt (c₁ c₂ : ℝ) (hc12 : c₁ < c₂) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
        (hf1 : IsFlatBlowdownPlane A e1 c₁) (hf2 : IsFlatBlowdownPlane A e1 c₂) :
        ∃ y₀ : E3, ⟪y₀, e1⟫ = c ∧ y₀ ∉ S := by
      let R : ℝ := M_slab * max |c - c₁| |c - c₂| + 1
      have hR_pos : 0 < R := by
        have h1 : 0 ≤ M_slab * max |c - c₁| |c - c₂| :=
          mul_nonneg hM_pos.le (le_trans (abs_nonneg _) (le_max_left _ _))
        linarith
      let y₀ : E3 := coordinateToEuclidean ![c, 0, R]
      refine ⟨y₀, by rw [inner_e1_eq_9e]; rfl, ?_⟩
      have hρ : Real.sqrt (y₀ 1 ^ 2 + y₀ 2 ^ 2) = R := by
        change Real.sqrt (0 ^ 2 + R ^ 2) = R
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hR_pos.le]
      have hlt : M_slab * max |y₀ 0 - c₁| |y₀ 0 - c₂| < Real.sqrt (y₀ 1 ^ 2 + y₀ 2 ^ 2) := by
        rw [hρ]; change M_slab * max |c - c₁| |c - c₂| < M_slab * max |c - c₁| |c - c₂| + 1
        linarith
      exact (htwo_reg hc12 hc1 hc2 hf1 hf2 y₀ hlt).1
    by_cases hgt : ∃ᶠ k in atTop, c < seq k
    · obtain ⟨φ, hφ_mono, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hgt
      have ht_sub : Tendsto (seq ∘ φ) atTop (𝓝 c) := htend.comp hφ_mono.tendsto_atTop
      by_cases hc0 : c = 0
      · subst hc0
        exact (isFlatBlowdownPlane_e1_zero_of_dense_pos cm cm2 s horizontal vertical
          hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside fun ε hε => by
            obtain ⟨k, hk⟩ := (ht_sub.eventually (eventually_lt_nhds hε)).exists
            exact ⟨seq (φ k), ⟨hφ_gt k, hk⟩, hseq (φ k)⟩).2
      · have hne0_ev : ∀ᶠ k in atTop, seq (φ k) ≠ 0 :=
          ht_sub.eventually (isOpen_ne.mem_nhds hc0)
        obtain ⟨k₁, hk₁_ne0⟩ := hne0_ev.exists
        have hlt_ev : ∀ᶠ k in atTop, seq (φ k) < seq (φ k₁) :=
          ht_sub.eventually (eventually_lt_nhds (hφ_gt k₁))
        obtain ⟨k₂, hk₂_ne0, hk₂_lt⟩ := (hne0_ev.and hlt_ev).exists
        obtain ⟨y₀, hy₀_P, hy₀_notS⟩ :=
          hreg_pt (seq (φ k₂)) (seq (φ k₁)) hk₂_lt hk₂_ne0 hk₁_ne0 (hseq (φ k₂)) (hseq (φ k₁))
        exact isFlatBlowdownPlane_of_tendsto_gt A e1_norm_eq_one_9e hφ_gt ht_sub
          (fun k => hseq (φ k)) hy₀_P hy₀_notS
    · have hlt_freq : ∃ᶠ k in atTop, seq k < c := by
        rw [Filter.not_frequently] at hgt
        refine (hgt.mono fun k hk => lt_of_le_of_ne (not_lt.mp hk) (hhit k)).frequently
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hlt_freq
      have ht_sub : Tendsto (seq ∘ φ) atTop (𝓝 c) := htend.comp hφ_mono.tendsto_atTop
      by_cases hc0 : c = 0
      · subst hc0
        exact (isFlatBlowdownPlane_e1_zero_of_dense_pos cm cm2 s horizontal vertical
          hN_cont hN_unit hN_perp a shrinks hfiner A blowup regular hits outside fun ε hε => by
            obtain ⟨k, hk⟩ := (ht_sub.eventually (eventually_gt_nhds (neg_lt_zero.mpr hε))).exists
            change -ε < seq (φ k) at hk
            refine ⟨-seq (φ k), ⟨neg_pos.mpr (hφ_lt k), by linarith⟩, ?_⟩
            exact flat_plane_e1_neg s horizontal vertical A blowup regular hits outside (hseq (φ k))).2
      · have hne0_ev : ∀ᶠ k in atTop, seq (φ k) ≠ 0 :=
          ht_sub.eventually (isOpen_ne.mem_nhds hc0)
        obtain ⟨k₁, hk₁_ne0⟩ := hne0_ev.exists
        have hgt_ev : ∀ᶠ k in atTop, seq (φ k₁) < seq (φ k) :=
          ht_sub.eventually (eventually_gt_nhds (hφ_lt k₁))
        obtain ⟨k₂, hk₂_ne0, hk₂_gt⟩ := (hne0_ev.and hgt_ev).exists
        obtain ⟨y₀, hy₀_P, hy₀_notS⟩ :=
          hreg_pt (seq (φ k₁)) (seq (φ k₂)) hk₂_gt hk₁_ne0 hk₂_ne0 (hseq (φ k₁)) (hseq (φ k₂))
        exact isFlatBlowdownPlane_of_tendsto_lt A e1_norm_eq_one_9e hφ_lt ht_sub
          (fun k => hseq (φ k)) hy₀_P hy₀_notS

/-! ### Part 4: Upgrading Any Single Flat Leaf with Countable Singular Slice to `IsFlatBlowdownPlane` -/

/-- Any single flat regular leaf `A.leaf x` (`x ∈ L \ S`, tangent to `n₀⊥`) whose affine plane
meets `S` in a countable set fills the entire affine plane and yields `IsFlatBlowdownPlane A n₀ ⟪x, n₀⟫`. -/
theorem single_flat_leaf_isFlatBlowdownPlane_of_countable_slice
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x n₀ : E3} (hx : x ∈ L \ S) (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0)
    (hcount : (S ∩ {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫}).Countable) :
    IsFlatBlowdownPlane A n₀ ⟪x, n₀⟫ := by
  have hleaf_eq : A.leaf x = {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S :=
    raw_one_flat_leaf_fills_its_plane hfiner A regular hits outside hx hn₀ horth hcount
  have hL_closed : IsClosed L := isClosed_L_of_outside_9e hits outside
  -- Pick a unit tangent vector `u ⊥ n₀` using `exists_orthogonal_frame_sending_normal_to_e3`
  obtain ⟨T, hT_orth, _, hT2⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
  let u : E3 := coordinateToEuclidean (T.symm ![1, 0, 0])
  have hu_norm : ‖u‖ = 1 := by
    have h1 : (T.symm ![1, 0, 0]) ⬝ᵥ (T.symm ![1, 0, 0]) = 1 := by
      have h := hT_orth (T.symm ![1, 0, 0]) (T.symm ![1, 0, 0])
      rw [T.apply_symm_apply] at h
      simpa [dotProduct, Fin.sum_univ_three] using h.symm
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simpa [u] using h1
  have hu_orth : ⟪u, n₀⟫ = 0 := by
    rw [← hT2 u]
    change T (T.symm ![1, 0, 0]) 2 = 0
    rw [T.apply_symm_apply]; rfl
  refine ⟨hn₀, ?_, ⟨x, hx, rfl⟩, ?_⟩
  · intro y hy
    rw [← hL_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    -- The segment `{y + t • u | t ∈ Ioo 0 ε}` is uncountable, so it contains a point outside `S`!
    let f : ℝ → E3 := fun t => y + t • u
    have hf_inj : Injective f := fun t₁ t₂ h => by
      have hsub : (t₁ - t₂) • u = 0 := by
        have h1 : t₁ • u = t₂ • u := add_left_cancel h
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hu0
      · exact sub_eq_zero.mp h0
      · exfalso; rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
    have hf_plane (t : ℝ) : ⟪f t, n₀⟫ = ⟪x, n₀⟫ := by
      dsimp only [f]
      rw [inner_add_left, inner_smul_left, hu_orth, mul_zero, add_zero]
      exact hy
    have hpre_count : (f ⁻¹' (S ∩ {z : E3 | ⟪z, n₀⟫ = ⟪x, n₀⟫})).Countable :=
      hcount.preimage hf_inj
    have hIoo_uncount : ¬ (Ioo (0 : ℝ) ε).Countable := fun hc => by
      have h0 : MeasureTheory.volume (Ioo (0 : ℝ) ε) = 0 := hc.measure_zero MeasureTheory.volume
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
      linarith
    have hex : ∃ t ∈ Ioo (0 : ℝ) ε, t ∉ f ⁻¹' (S ∩ {z : E3 | ⟪z, n₀⟫ = ⟪x, n₀⟫}) := by
      by_contra hall
      push Not at hall
      exact hIoo_uncount (hpre_count.mono hall)
    obtain ⟨t, ⟨ht0, htε⟩, ht_not⟩ := hex
    refine ⟨f t, ?_, ?_⟩
    · have hnotS : f t ∉ S := fun hS => ht_not ⟨hS, hf_plane t⟩
      have hmem_leaf : f t ∈ A.leaf x := by
        rw [hleaf_eq]; exact ⟨hf_plane t, hnotS⟩
      exact (A.leaf_subset_regular hx hmem_leaf).1
    · rw [dist_eq_norm]
      change ‖y - (y + t • u)‖ < ε
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu_norm, mul_one]
      exact htε
  · intro y hy hy_plane z hz v hv
    have hy_leaf : y ∈ A.leaf x := by
      rw [hleaf_eq]; exact ⟨hy_plane, hy.2⟩
    have hz_leaf : z ∈ A.leaf x := Relation.EqvGen.trans x y z hy_leaf hz
    exact horth z hz_leaf v hv

end TwoAxisHelicoid.Paper
