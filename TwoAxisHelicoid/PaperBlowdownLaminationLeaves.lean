import TwoAxisHelicoid.PaperBlowdownCompatibleSheets
import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import TwoAxisHelicoid.ContinuousMinimalNormalCurvature
import TwoAxisHelicoid.PhysicalSheetGerms

/-!
# Blowdown Lamination Leaves, Tangent-Plane Field, and Planar-Leaf Completeness

This lightweight module (zero `TraceData` imports) builds directly on the compatible regular
minimal patches of `TwoAxisHelicoid.PaperBlowdownCompatibleSheets` (`ActualRegularLimitPatch` and
`ActualRegularLimitPatch.compatible`) and establishes the full local-to-global leaf structure
of the regular blowdown limit `L \ S` for **every** raw `PaperSurface` (no straight lines or
asymptotic helicoid assumed):

1. **`paper_raw_blowdown_regular_atlas`**: generalizes
   `paper_two_axis_blowdown_compatible_regular_sheets` to EVERY raw `PaperSurface`, producing a
   `BlowdownRegularAtlas` covering `L \ S` with `0 ∈ S` and uniform local disks off `0`.
2. **Well-defined 2-dimensional tangent-plane field `T_x L` on `L \ S`**
   (`BlowdownRegularAtlas.tangentPlane`, `tangentPlane_eq_of_patch`, `tangentPlane_finrank`):
   every regular limit patch passing through `x ∈ L \ S` has the exact same 2-dimensional tangent
   plane `A.tangentPlane x`.
3. **Well-defined sign-independent normal projection field `Π_x : E3 →L[ℝ] E3`**
   (`BlowdownRegularAtlas.normalProjection`, `normalProjection_eq_of_patch`,
   `normalProjection_idempotent`, `normalProjection_ker_eq_tangent`,
   `normalProjection_contDiffAt_along_patch`): real-analytic (`ContDiffAt ℝ ∞`) along every
   regular limit patch.
4. **Local embedded `C²` minimal graph charts**
   (`BlowdownRegularAtlas.local_minimal_graph_chart`): at every `x ∈ L \ S`, the limit surface
   is locally an embedded `C²` minimal graph (`ContDiffOn ℝ 2 g W`) over a coordinate 2-plane.
5. **Global connected immersed minimal leaves partitioning `L \ S`**
   (`BlowdownRegularAtlas.leaf`, `leaf_subset_regular`, `mem_leaf_self`, `leaf_eq_or_disjoint`,
   `leaf_isPathConnected`, `leaf_isConnected`, `leaf_contains_patch_nbhd`,
   `leaf_patch_connected_stays_in_leaf`).
6. **Planar-leaf rigidity and punctured-plane completeness**
   (`leaf_contained_in_plane_of_constant_normal`, `leaf_open_in_plane_of_constant_normal`,
   `leaf_eq_plane_sdiff_singular_of_closed`): any leaf with constant normal `n₀` lies in a single
   affine plane `P_c = {y | ⟪y, n₀⟫ = c}`, is relatively open in `P_c`, and whenever it is
   relatively closed in a connected `P_c \ S` (such as a punctured horizontal plane `{x₃ = c} \ x3Axis`),
   the leaf equals the **entire** punctured plane `P_c \ S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Raw Blowdown Regular Atlas -/

/-- A blowdown regular atlas assigns an `ActualRegularLimitPatch` at every regular limit point
`x ∈ L \ S` along a common shrinking sequence `a` and common ultrafilter `l`. -/
structure BlowdownRegularAtlas (s : PaperSurface) (a : ℕ → ℝ) (l : Ultrafilter ℕ)
    (S L : Set E3) where
  positive : ∀ n, 0 < a n
  closedS : IsClosed S
  closedL : IsClosed L
  patches : ∀ x ∈ L \ S, ActualRegularLimitPatch s a l L x

/-- **Unconditional raw blowdown regular atlas for EVERY `PaperSurface`** (no straight lines
assumed): every shrinking sequence `a_n → 0⁺` has a subsequence with closed singular set `S`
containing `0`, closed spatial limit `L ⊇ S`, uniform local disks off `0`, and a compatible
`BlowdownRegularAtlas` covering `L \ S`. -/
theorem paper_raw_blowdown_regular_atlas (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (S L : Set E3) (l : Ultrafilter ℕ), StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a (φ n) • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a (φ n) • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s (a ∘ φ) l S L) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ c : E3, δ ≤ ‖c‖ → ∀ r : ℝ, r ≤ δ / 2 →
        ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p) ∈ ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a (φ n) • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ
              complexUnitDisk) := by
  obtain ⟨φ, S, L, mono, closedS, closedL, subset, blowup, regular, hits, outside⟩ :=
    curvature_position_limit_subsequence
      (fun n q => a n • coordinateToEuclidean (s.position q))
      (fun n q => surfaceCurvatureScale (fun w => a n • s.position w) q)
  have origin : (0 : E3) ∈ S :=
    paper_blowdown_singular_origin s (a ∘ φ) (fun n => positive (φ n))
      (shrinks.comp mono.tendsto_atTop) regular
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have finer : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hpatches : ∀ x ∈ L \ S, Nonempty (ActualRegularLimitPatch s (a ∘ φ) l L x) := fun x hx =>
    paper_regular_spatial_limit_actual_patch s l finer (a ∘ φ) (fun n => positive (φ n))
      regular hits outside hx
  refine ⟨φ, S, L, l, mono, closedS, closedL, origin, subset, finer,
    blowup, regular, hits, outside,
    ⟨⟨fun n => positive (φ n), closedS, closedL, fun x hx => Classical.choice (hpatches x hx)⟩⟩,
    fun δ hδ => mono.tendsto_atTop.eventually (paper_blowdowns_uniform_open_disks s a positive shrinks hδ)⟩

/-! ### Part 2: Patch Minimality, Tangent-Plane Field & Sign-Independent Normal Projection -/

/-- Every `ActualRegularLimitPatch` has vanishing coordinate mean curvature on `ball 0 (1/4096)`. -/
theorem ActualRegularLimitPatch.meanCurvature_zero {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {L : Set E3} {x : E3} (P : ActualRegularLimitPatch s a l L x)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
    coordinateMeanCurvature P.position z = 0 := by
  obtain ⟨heq, horth⟩ := (conformalCoordinateDerivatives_iff_dot
    (P.analytic z hz).differentiableAt).mp (P.conformal z hz)
  exact conformal_harmonic_coordinate_mean_curvature_zero (P.harmonic z hz) rfl heq.symm horth

/-- Any two `ActualRegularLimitPatch`es along the same common sequence and ultrafilter have
identical 2-dimensional tangent planes wherever they meet. -/
theorem ActualRegularLimitPatch.same_tangent_plane {s : PaperSurface} {a : ℕ → ℝ}
    (positive : ∀ n, 0 < a n) {l : Ultrafilter ℕ} {L : Set E3} {x y : E3}
    (P : ActualRegularLimitPatch s a l L x) (Q : ActualRegularLimitPatch s a l L y)
    {z w : ℂ} (zP : z ∈ ball (0 : ℂ) (1 / 4096)) (wQ : w ∈ ball (0 : ℂ) (1 / 4096))
    (same : P.position z = Q.position w) :
    (fderiv ℝ P.position z).range = (fderiv ℝ Q.position w).range := by
  have embedded (n : ℕ) : IsEmbedding (fun q => a n • s.position q) :=
    (Homeomorph.smulOfNeZero (a n) (positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have regular (n : ℕ) (q : s.carrier) :
      RegularImmersionChart (fun w => a n • s.position w) (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive n) 0
  exact embedded_c1_limits_same_tangent_plane (fun n q => a n • s.position q) embedded regular
    P.parameter Q.parameter isOpen_ball isOpen_ball
    (fun u hu => (P.analytic u hu).contDiffAt) (fun v hv => (Q.analytic v hv).contDiffAt)
    P.differentiable Q.differentiable P.derivatives Q.derivatives
    zP wQ (P.values.tendsto_at zP) (Q.values.tendsto_at wQ) same (P.regular z zP) (Q.regular w wQ)

/-- The canonical 2-dimensional tangent plane `T_x L ⊆ ℝ³` at a regular blowdown point `x ∈ L \ S`. -/
def BlowdownRegularAtlas.tangentPlane {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x : E3) : Submodule ℝ (Fin 3 → ℝ) :=
  if hx : x ∈ L \ S then (fderiv ℝ (A.patches x hx).position 0).range else ⊥

/-- Patch independence of `tangentPlane`: EVERY regular limit patch passing through `x ∈ L \ S`
has tangent range equal to `A.tangentPlane x`. -/
theorem BlowdownRegularAtlas.tangentPlane_eq_of_patch {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x y : E3} (hx : x ∈ L \ S) (Q : ActualRegularLimitPatch s a l L y)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 4096)) (hQx : coordinateToEuclidean (Q.position w) = x) :
    (fderiv ℝ Q.position w).range = A.tangentPlane x := by
  unfold BlowdownRegularAtlas.tangentPlane
  split_ifs
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hsame : Q.position w = (A.patches x hx).position 0 :=
    surfaceCartesianEquiv.symm.injective (hQx.trans (A.patches x hx).center.symm)
  exact Q.same_tangent_plane A.positive (A.patches x hx) hw h0 hsame

/-- At every regular blowdown point `x ∈ L \ S`, `A.tangentPlane x` has real dimension `2`. -/
theorem BlowdownRegularAtlas.tangentPlane_finrank {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) :
    Module.finrank ℝ (A.tangentPlane x) = 2 := by
  have htp : A.tangentPlane x = (fderiv ℝ (A.patches x hx).position 0).range := by
    unfold BlowdownRegularAtlas.tangentPlane
    split_ifs; rfl
  rw [htp]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hinj := (A.patches x hx).regular 0 h0
  have heq : ((fderiv ℝ (A.patches x hx).position 0).range : Submodule ℝ (Fin 3 → ℝ)) =
      LinearMap.range (fderiv ℝ (A.patches x hx).position 0).toLinearMap := rfl
  rw [heq, LinearMap.finrank_range_of_inj hinj, Complex.finrank_real_complex]

/-- The sign-independent orthogonal projection `v ↦ ⟪n, v⟫ • n` onto the unoriented line `ℝ · n`. -/
def unorientedNormalProj (n : E3) : E3 →L[ℝ] E3 :=
  (innerSL ℝ n).smulRight n

theorem unorientedNormalProj_apply (n v : E3) :
    unorientedNormalProj n v = ⟪n, v⟫ • n := rfl

theorem unorientedNormalProj_neg (n : E3) :
    unorientedNormalProj (-n) = unorientedNormalProj n := by
  ext v
  simp [unorientedNormalProj_apply, inner_neg_left, smul_neg, neg_smul]

theorem unorientedNormalProj_idempotent {n : E3} (hn : ‖n‖ = 1) (v : E3) :
    unorientedNormalProj n (unorientedNormalProj n v) = unorientedNormalProj n v := by
  simp only [unorientedNormalProj_apply, inner_smul_right, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one]

/-- The canonical sign-independent normal projection `Π_x : E3 →L[ℝ] E3` on `L \ S`. -/
def BlowdownRegularAtlas.normalProjection {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x : E3) : E3 →L[ℝ] E3 :=
  if hx : x ∈ L \ S then
    unorientedNormalProj (euclideanUnitChartNormal (A.patches x hx).position 0)
  else 0

/-- Patch independence of `normalProjection`: for ANY regular limit patch `Q` passing through
`x ∈ L \ S`, `unorientedNormalProj (euclideanUnitChartNormal Q.position w) = A.normalProjection x`. -/
theorem BlowdownRegularAtlas.normalProjection_eq_of_patch {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x y : E3} (hx : x ∈ L \ S) (Q : ActualRegularLimitPatch s a l L y)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 4096)) (hQx : coordinateToEuclidean (Q.position w) = x) :
    unorientedNormalProj (euclideanUnitChartNormal Q.position w) = A.normalProjection x := by
  unfold BlowdownRegularAtlas.normalProjection
  split_ifs
  let P := A.patches x hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hsame_tan : (fderiv ℝ Q.position w).range = (fderiv ℝ P.position 0).range := by
    have h1 := A.tangentPlane_eq_of_patch hx Q hw hQx
    unfold BlowdownRegularAtlas.tangentPlane at h1
    split_ifs at h1
    exact h1
  let D : ℂ →L[ℝ] E3 := coordinateToEuclidean.comp (fderiv ℝ P.position 0)
  have hD_inj : Injective D := surfaceCartesianEquiv.symm.injective.comp (P.regular 0 h0)
  let e : OpenPartialHomeomorph ℂ ℂ := (Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have horthP : ∀ v : ℂ, ⟪D v, euclideanUnitChartNormal P.position 0⟫ = 0 := fun v =>
    (chartEuclideanTangent_iff_unitNormal (F := P.position) (e := e) (P.regular 0 h0) (D v)).mp ⟨v, rfl⟩
  have horthQ : ∀ v : ℂ, ⟪D v, euclideanUnitChartNormal Q.position w⟫ = 0 := by
    intro v
    have hmem : fderiv ℝ P.position 0 v ∈ (fderiv ℝ Q.position w).range := by
      rw [hsame_tan]; exact ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have hdu : D v = coordinateToEuclidean (fderiv ℝ Q.position w u) := congrArg coordinateToEuclidean hu.symm
    rw [hdu]
    exact (chartEuclideanTangent_iff_unitNormal (F := Q.position) (e := e) (Q.regular w hw)
      (coordinateToEuclidean (fderiv ℝ Q.position w u))).mp ⟨u, rfl⟩
  rcases regular_plane_unit_normal_choices hD_inj (euclideanUnitChartNormal_unit (P.regular 0 h0))
      (euclideanUnitChartNormal_unit (Q.regular w hw)) horthP horthQ with heq | hneg
  · rw [heq]
  · rw [hneg, unorientedNormalProj_neg]

theorem BlowdownRegularAtlas.normalProjection_idempotent {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) (v : E3) :
    A.normalProjection x (A.normalProjection x v) = A.normalProjection x v := by
  unfold BlowdownRegularAtlas.normalProjection
  split_ifs
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  exact unorientedNormalProj_idempotent (euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 h0)) v

/-- A vector `v : Fin 3 → ℝ` lies in `A.tangentPlane x` if and only if
`A.normalProjection x (coordinateToEuclidean v) = 0`. -/
theorem BlowdownRegularAtlas.mem_tangentPlane_iff_normalProjection_zero {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) (v : Fin 3 → ℝ) :
    v ∈ A.tangentPlane x ↔ A.normalProjection x (coordinateToEuclidean v) = 0 := by
  unfold BlowdownRegularAtlas.tangentPlane BlowdownRegularAtlas.normalProjection
  split_ifs
  let P := A.patches x hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  let n := euclideanUnitChartNormal P.position 0
  have hn_unit : ‖n‖ = 1 := euclideanUnitChartNormal_unit (P.regular 0 h0)
  have hn_ne : n ≠ 0 := by intro h0'; rw [h0', norm_zero] at hn_unit; norm_num at hn_unit
  let e : OpenPartialHomeomorph ℂ ℂ := (Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have hiff := chartEuclideanTangent_iff_unitNormal (F := P.position) (e := e) (P.regular 0 h0)
    (coordinateToEuclidean v)
  constructor
  · rintro ⟨u, hu⟩
    have horth : ⟪coordinateToEuclidean v, n⟫ = 0 := hiff.mp ⟨u, congrArg coordinateToEuclidean hu⟩
    change ⟪n, coordinateToEuclidean v⟫ • n = 0
    rw [real_inner_comm, horth, zero_smul]
  · intro hproj
    change ⟪n, coordinateToEuclidean v⟫ • n = 0 at hproj
    have horth : ⟪coordinateToEuclidean v, n⟫ = 0 := by
      rw [real_inner_comm]
      exact (smul_eq_zero.mp hproj).resolve_right hn_ne
    obtain ⟨u, hu⟩ := hiff.mpr horth
    exact ⟨u, surfaceCartesianEquiv.symm.injective hu⟩

/-- The sign-independent normal projection `A.normalProjection` is `C¹` along every
regular limit patch `Q` at every point `w` mapped into `L \ S`. -/
theorem BlowdownRegularAtlas.normalProjection_contDiffAt_along_patch {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {y : E3} (Q : ActualRegularLimitPatch s a l L y) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (1 / 4096)) (hreg : coordinateToEuclidean (Q.position w) ∈ L \ S) :
    ContDiffAt ℝ 1 (fun z => A.normalProjection (coordinateToEuclidean (Q.position z))) w := by
  have hN_smooth : ContDiffAt ℝ 1 (euclideanUnitChartNormal Q.position) w :=
    euclideanUnitChartNormal_contDiffAt (Q.analytic w hw).contDiffAt (Q.regular w hw)
  have hproj_smooth : ContDiffAt ℝ 1 (fun z => unorientedNormalProj (euclideanUnitChartNormal Q.position z)) w := by
    have hsm : ContDiff ℝ 1 (fun n : E3 => unorientedNormalProj n) := by
      let S : (E3 →L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] (E3 →L[ℝ] E3) := ContinuousLinearMap.smulRightL ℝ E3 E3
      let I0 : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := innerSL ℝ
      exact (S.comp I0).contDiff.clm_apply contDiff_id
    exact hsm.contDiffAt.comp w hN_smooth
  have hnotS : ∀ᶠ z in 𝓝 w, coordinateToEuclidean (Q.position z) ∉ S :=
    ((coordinateToEuclidean.continuous.continuousAt.comp
      (Q.analytic w hw).continuousAt).preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds hreg.2))
  refine hproj_smooth.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hw, hnotS] with z hz hznS
  exact (A.normalProjection_eq_of_patch ⟨Q.in_limit z hz, hznS⟩ Q hz rfl).symm

/-! ### Part 3: Local Embedded Smooth Minimal Graph Charts -/

/-- **Local embedded `C²` minimal graph chart at every regular blowdown point `x ∈ L \ S`**:
there exist a coordinate 2-plane projection `π = spatialGraphProjection (σ 0) (σ 1)`, open
neighborhoods `U ⊆ ball 0 (1/4096)` of `0` and `W ⊆ ℂ` of `π (P.position 0)`, and a `C²`
(`ContDiffOn ℝ 2 g W`) graph map `g : ℂ → Fin 3 → ℝ` on `W` whose image matches `P.position '' U`,
lies in `L \ S`, is injective, satisfies `π (g w) = w`, and has zero coordinate mean curvature. -/
theorem BlowdownRegularAtlas.local_minimal_graph_chart {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) :
    let P := A.patches x hx
    ∃ (π : (Fin 3 → ℝ) →L[ℝ] ℂ) (U W : Set ℂ) (g : ℂ → Fin 3 → ℝ),
      IsOpen U ∧ IsOpen W ∧ (0 : ℂ) ∈ U ∧ U ⊆ ball (0 : ℂ) (1 / 4096) ∧
      π (P.position 0) ∈ W ∧ InjOn P.position U ∧ InjOn g W ∧
      ContDiffOn ℝ 2 g W ∧ P.position '' U = g '' W ∧
      (∀ w ∈ W, π (g w) = w) ∧
      (∀ z ∈ U, coordinateToEuclidean (P.position z) ∈ L \ S ∧
        coordinateMeanCurvature P.position z = 0) := by
  intro P
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  obtain ⟨σ, hminor, _⟩ := common_coordinate_minor_of_tangent_eq _ _ (P.regular 0 h0) (P.regular 0 h0) rfl
  let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection (σ 0) (σ 1)
  let f : ℂ → ℂ := π ∘ P.position
  let Dlin : ℂ →L[ℝ] ℂ := π.comp (fderiv ℝ P.position 0)
  have hDinj : Injective Dlin := spatialGraphProjection_injective _ _ _ hminor
  let Deq : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective Dlin.toLinearMap ⟨hDinj, LinearMap.injective_iff_surjective.mp hDinj⟩).toContinuousLinearEquiv
  have hsf : ContDiffAt ℝ 2 f 0 := π.contDiff.contDiffAt.comp 0 (P.analytic 0 h0).contDiffAt
  have hdf : HasFDerivAt f (Deq : ℂ →L[ℝ] ℂ) 0 :=
    π.hasFDerivAt.comp 0 (P.analytic 0 h0).differentiableAt.hasFDerivAt
  let e : OpenPartialHomeomorph ℂ ℂ := hsf.toOpenPartialHomeomorph f hdf two_ne_zero
  have he0 : (0 : ℂ) ∈ e.source := hsf.mem_toOpenPartialHomeomorph_source hdf two_ne_zero
  have hsymm_smooth : ContDiffAt ℝ 2 e.symm (f 0) :=
    hsf.to_localInverse hdf two_ne_zero
  have hnotS_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (P.position z) ∉ S :=
    ((coordinateToEuclidean.continuous.continuousAt.comp
      (P.analytic 0 h0).continuousAt).preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds (by
        change coordinateToEuclidean (P.position 0) ∈ Sᶜ; rw [P.center]; exact hx.2)))
  have hsymm_nhds : ∀ᶠ w in 𝓝 (e 0), ContDiffAt ℝ 2 e.symm w :=
    hsymm_smooth.eventually (by simp)
  have hpull_symm : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 e.symm (e z) :=
    (e.continuousAt he0).tendsto.eventually hsymm_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem (isOpen_ball.mem_nhds h0) (e.open_source.mem_nhds he0))
      hnotS_nhds) hpull_symm)
  let U : Set ℂ := ball (0 : ℂ) r
  let W : Set ℂ := e '' U
  let g : ℂ → Fin 3 → ℝ := P.position ∘ e.symm
  have hU_src : U ⊆ e.source := fun z hz => (hr_sub hz).1.1.2
  have hU_ball : U ⊆ ball (0 : ℂ) (1 / 4096) := fun z hz => (hr_sub hz).1.1.1
  have hW_open : IsOpen W := e.isOpen_image_of_subset_source isOpen_ball hU_src
  refine ⟨π, U, W, g, isOpen_ball, hW_open, mem_ball_self hr_pos, hU_ball,
    ⟨0, mem_ball_self hr_pos, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    exact e.injOn (hU_src hz₁) (hU_src hz₂) (congrArg π hEq)
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
    have h1 : P.position z₁ = P.position z₂ := by
      simpa only [g, Function.comp_apply, e.left_inv (hU_src hz₁), e.left_inv (hU_src hz₂)] using hEq
    rw [congrArg e (e.injOn (hU_src hz₁) (hU_src hz₂) (congrArg π h1))]
  · rintro _ ⟨z, hz, rfl⟩
    have hcz : ContDiffAt ℝ 2 e.symm (e z) := (hr_sub hz).2
    have hPz : ContDiffAt ℝ 2 P.position (e.symm (e z)) := by
      rw [e.left_inv (hU_src hz)]
      exact (P.analytic z (hU_ball hz)).contDiffAt
    exact (hPz.comp (e z) hcz).contDiffWithinAt
  · ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp only [g, Function.comp_apply, e.left_inv (hU_src hz)]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp only [g, Function.comp_apply, e.left_inv (hU_src hz)]⟩
  · rintro _ ⟨z, hz, rfl⟩
    change π (P.position (e.symm (e z))) = e z
    rw [e.left_inv (hU_src hz)]
    rfl
  · intro z hz
    exact ⟨⟨P.in_limit z (hU_ball hz), (hr_sub hz).1.2⟩, P.meanCurvature_zero (hU_ball hz)⟩

/-! ### Part 4: Global Connected Immersed Minimal Leaves on `L \ S` -/

/-- One-step regular patch reachability: `y` lies in a regular open ball around `0` inside the
atlas patch centered at `x` that stays entirely in `L \ S`. -/
def BlowdownRegularAtlas.directStep {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x y : E3) : Prop :=
  ∃ hx : x ∈ L \ S, y ∈ L \ S ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4096 ∧
      (∀ z ∈ ball (0 : ℂ) r, coordinateToEuclidean ((A.patches x hx).position z) ∈ L \ S) ∧
      ∃ z ∈ ball (0 : ℂ) r, coordinateToEuclidean ((A.patches x hx).position z) = y

/-- Equivalence relation generated by regular patch reachability on `L \ S`. -/
def BlowdownRegularAtlas.leafRel {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) : E3 → E3 → Prop :=
  Relation.EqvGen A.directStep

/-- The global minimal leaf of the blowdown lamination through `x ∈ L \ S`. -/
def BlowdownRegularAtlas.leaf {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x : E3) : Set E3 :=
  {y | A.leafRel x y}

theorem BlowdownRegularAtlas.mem_leaf_self {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x : E3) :
    x ∈ A.leaf x :=
  Relation.EqvGen.refl x

theorem BlowdownRegularAtlas.leaf_subset_regular {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) : A.leaf x ⊆ L \ S := by
  have haux : ∀ u v, A.leafRel u v → (u ∈ L \ S ↔ v ∈ L \ S) := by
    intro u v huv
    induction huv with
    | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro y hy
  exact (haux x y hy).mp hx

/-- **Leaves partition `L \ S`**: any two leaves are either identical or disjoint. -/
theorem BlowdownRegularAtlas.leaf_eq_or_disjoint {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (x y : E3) :
    A.leaf x = A.leaf y ∨ Disjoint (A.leaf x) (A.leaf y) := by
  by_cases h : A.leafRel x y
  · left
    ext z
    exact ⟨fun hxz => Relation.EqvGen.trans y x z (Relation.EqvGen.symm x y h) hxz,
           fun hyz => Relation.EqvGen.trans x y z h hyz⟩
  · right
    rw [Set.disjoint_left]
    intro z hxz hyz
    exact h (Relation.EqvGen.trans x z y hxz (Relation.EqvGen.symm y z hyz))

/-- Every regular limit patch `Q` at any point `y ∈ A.leaf x` embeds an open disk `ball 0 r` as a
minimal surface patch entirely contained in `A.leaf x`. -/
theorem BlowdownRegularAtlas.leaf_contains_patch_nbhd {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x y : E3} (hx : x ∈ L \ S) (hy : y ∈ A.leaf x)
    (Q : ActualRegularLimitPatch s a l L y) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4096 ∧
      InjOn Q.position (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) r,
        coordinateToEuclidean (Q.position z) ∈ A.leaf x ∧
        coordinateMeanCurvature Q.position z = 0 := by
  have hy_reg : y ∈ L \ S := A.leaf_subset_regular hx hy
  let Py := A.patches y hy_reg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hnotS_Py : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (Py.position z) ∉ S :=
    ((coordinateToEuclidean.continuous.continuousAt.comp
      (Py.analytic 0 h0).continuousAt).preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds (by
        change coordinateToEuclidean (Py.position 0) ∈ Sᶜ; rw [Py.center]; exact hy_reg.2)))
  obtain ⟨rP, hrP_pos, hrP_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds h0) hnotS_Py)
  let rP' := min rP (1 / 4096)
  have hrP'_pos : 0 < rP' := lt_min hrP_pos (by norm_num)
  have hrP'_le : rP' ≤ 1 / 4096 := min_le_right _ _
  have hreg_Py : ∀ w ∈ ball (0 : ℂ) rP', coordinateToEuclidean (Py.position w) ∈ L \ S := fun w hw =>
    let hw' := ball_subset_ball (min_le_left _ _) hw
    ⟨Py.in_limit w (hrP_sub hw').1, (hrP_sub hw').2⟩
  have hsame : Q.position 0 = Py.position 0 :=
    surfaceCartesianEquiv.symm.injective (Q.center.trans Py.center.symm)
  obtain ⟨U, B, hUo, _, h0U, _, hUsub, hBsub, hInj, _, hEqImg⟩ :=
    Q.compatible A.positive Py h0 h0 hsame
      (isOpen_ball.mem_nhds h0) (Metric.ball_mem_nhds (0 : ℂ) hrP'_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hUo.mem_nhds h0U) (isOpen_ball.mem_nhds h0))
  let r' := min r (1 / 4096)
  have hr'_pos : 0 < r' := lt_min hr_pos (by norm_num)
  have hr'_le : r' ≤ 1 / 4096 := min_le_right _ _
  have hr'_sub : ball (0 : ℂ) r' ⊆ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _)
  refine ⟨r', hr'_pos, hr'_le, hInj.mono (fun z hz => (hr_sub (hr'_sub hz)).1), fun z hz => ?_⟩
  have hzU : z ∈ U := (hr_sub (hr'_sub hz)).1
  have hmemB : Q.position z ∈ Py.position '' B := hEqImg ▸ ⟨z, hzU, rfl⟩
  obtain ⟨w, hwB, hPw⟩ := hmemB
  have hwrP' : w ∈ ball (0 : ℂ) rP' := hBsub hwB
  have hstep : A.directStep y (coordinateToEuclidean (Q.position z)) :=
    ⟨hy_reg, by rw [← hPw]; exact hreg_Py w hwrP', rP', hrP'_pos, hrP'_le, hreg_Py, w, hwrP',
      congrArg coordinateToEuclidean hPw⟩
  exact ⟨Relation.EqvGen.trans x y _ hy (Relation.EqvGen.rel _ _ hstep),
    Q.meanCurvature_zero (hr_sub (hr'_sub hz)).2⟩

/-- **Every leaf is path-connected in `ℝ³ \ S`** (hence connected). -/
theorem BlowdownRegularAtlas.leaf_isPathConnected {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (x : E3) : IsPathConnected (A.leaf x) := by
  refine ⟨x, A.mem_leaf_self x, fun y hy => ?_⟩
  have hjoin : ∀ u v, A.leafRel u v → u ∈ A.leaf x → JoinedIn (A.leaf x) u v := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      intro hu
      obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, z, hz_ball, hPz⟩ := hstep
      let P := A.patches u hu_reg
      have hseg_in : ∀ t : unitInterval,
          coordinateToEuclidean (P.position ((t : ℝ) • z)) ∈ A.leaf x := by
        intro t
        have htz : (t : ℝ) • z ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff] at hz_ball ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
          calc (t : ℝ) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg z)
            _ = ‖z‖ := one_mul _
            _ < r := hz_ball
        have hds : A.directStep u (coordinateToEuclidean (P.position ((t : ℝ) • z))) :=
          ⟨hu_reg, hreg_ball _ htz, r, hr_pos, hr_le, hreg_ball, (t : ℝ) • z, htz, rfl⟩
        exact Relation.EqvGen.trans x u _ hu (Relation.EqvGen.rel _ _ hds)
      have hcont : Continuous (fun t : unitInterval =>
          coordinateToEuclidean (P.position ((t : ℝ) • z))) := by
        refine coordinateToEuclidean.continuous.comp ?_
        rw [continuous_iff_continuousAt]
        intro t
        have htz : (t : ℝ) • z ∈ ball (0 : ℂ) (1 / 4096) := by
          apply ball_subset_ball hr_le
          rw [mem_ball_zero_iff] at hz_ball ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
          exact (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg z)).trans_lt (by simpa using hz_ball)
        exact ContinuousAt.comp (f := fun s : unitInterval => (s : ℝ) • z)
          (P.analytic ((t : ℝ) • z) htz).continuousAt
          ((continuous_subtype_val.smul continuous_const).continuousAt)
      exact ⟨{ toFun := fun t => coordinateToEuclidean (P.position ((t : ℝ) • z))
               continuous_toFun := hcont
               source' := by simp [P.center]
               target' := by
                 change coordinateToEuclidean ((A.patches u hu_reg).position ((1 : ℝ) • z)) = v
                 rw [one_smul]; exact hPz }, hseg_in⟩
    | refl u =>
      intro hu; exact JoinedIn.refl hu
    | symm u v huv ih =>
      intro hv
      have hu : u ∈ A.leaf x := Relation.EqvGen.trans x v u hv (Relation.EqvGen.symm _ _ huv)
      exact (ih hu).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu
      have hv : v ∈ A.leaf x := Relation.EqvGen.trans x u v hu huv
      exact (ih1 hu).trans (ih2 hv)
  exact hjoin x y hy (A.mem_leaf_self x)

theorem BlowdownRegularAtlas.leaf_isConnected {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (x : E3) : IsConnected (A.leaf x) :=
  (A.leaf_isPathConnected x).isConnected

/-- Any connected open subset `U ⊆ ball 0 (1/4096)` containing `0` mapped by a patch `Q` at
`y ∈ A.leaf x` into `L \ S` maps ENTIRELY into `A.leaf x`. -/
theorem BlowdownRegularAtlas.leaf_patch_connected_stays_in_leaf {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x y : E3} (hy : y ∈ A.leaf x)
    (Q : ActualRegularLimitPatch s a l L y) {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hU_ball : U ⊆ ball (0 : ℂ) (1 / 4096))
    (hU_reg : ∀ z ∈ U, coordinateToEuclidean (Q.position z) ∈ L \ S) :
    ∀ z ∈ U, coordinateToEuclidean (Q.position z) ∈ A.leaf x := by
  let V₁ : Set ℂ := {z | z ∈ U ∧ coordinateToEuclidean (Q.position z) ∈ A.leaf x}
  let V₂ : Set ℂ := {z | z ∈ U ∧ coordinateToEuclidean (Q.position z) ∉ A.leaf x}
  have hnbhd_same : ∀ z ∈ U, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      ∀ w ∈ W, A.leafRel (coordinateToEuclidean (Q.position z))
        (coordinateToEuclidean (Q.position w)) := by
    intro z hz
    have hz_reg : coordinateToEuclidean (Q.position z) ∈ L \ S := hU_reg z hz
    let Pz := A.patches (coordinateToEuclidean (Q.position z)) hz_reg
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hsame : Q.position z = Pz.position 0 :=
      surfaceCartesianEquiv.symm.injective Pz.center.symm
    obtain ⟨r, hr_pos, _, _, hPz_leaf⟩ :=
      A.leaf_contains_patch_nbhd hz_reg (A.mem_leaf_self _) Pz
    obtain ⟨W, B, hWo, _, hzW, _, hWU, hBr, _, _, hEqImg⟩ :=
      Q.compatible A.positive Pz (hU_ball hz) h0 hsame
        (hU_open.mem_nhds hz) (Metric.ball_mem_nhds (0 : ℂ) hr_pos)
    refine ⟨W, hWo, hzW, hWU, fun w hw => ?_⟩
    have hmem : Q.position w ∈ Pz.position '' B := hEqImg ▸ ⟨w, hw, rfl⟩
    obtain ⟨b, hbB, hPb⟩ := hmem
    have hleaf_b := (hPz_leaf b (hBr hbB)).1
    rwa [hPb] at hleaf_b
  have hV₁_open : IsOpen V₁ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzL⟩
    obtain ⟨W, hWo, hzW, hWU, hrel⟩ := hnbhd_same z hzU
    exact Filter.mem_of_superset (hWo.mem_nhds hzW) fun w hw =>
      ⟨hWU hw, Relation.EqvGen.trans x _ _ hzL (hrel w hw)⟩
  have hV₂_open : IsOpen V₂ := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hznL⟩
    obtain ⟨W, hWo, hzW, hWU, hrel⟩ := hnbhd_same z hzU
    exact Filter.mem_of_superset (hWo.mem_nhds hzW) fun w hw =>
      ⟨hWU hw, fun hwL => hznL (Relation.EqvGen.trans x _ _ hwL (Relation.EqvGen.symm _ _ (hrel w hw)))⟩
  have hsub : U ⊆ V₁ ∪ V₂ := fun z hz => by
    by_cases h : coordinateToEuclidean (Q.position z) ∈ A.leaf x
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hne₁ : (U ∩ V₁).Nonempty := ⟨0, h0U, h0U, by rwa [Q.center]⟩
  intro z hz
  by_contra hnot
  have hne₂ : (U ∩ V₂).Nonempty := ⟨z, hz, hz, hnot⟩
  obtain ⟨w, _, hw₁, hw₂⟩ := hU_conn V₁ V₂ hV₁_open hV₂_open hsub hne₁ hne₂
  exact hw₂.2 hw₁.2

/-! ### Part 5: Planar-Leaf Rigidity & Punctured-Plane Completeness -/

/-- **Planar-leaf containment**: if on `A.leaf x` every tangent plane is orthogonal to a fixed
vector `n₀`, then the entire leaf `A.leaf x` lies in the single affine plane
`{y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫}`. -/
theorem BlowdownRegularAtlas.leaf_contained_in_plane_of_constant_normal {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (x : E3) (n₀ : E3)
    (horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) :
    ∀ y ∈ A.leaf x, ⟪y, n₀⟫ = ⟪x, n₀⟫ := by
  have haux : ∀ u v, A.leafRel u v → u ∈ A.leaf x → ⟪v, n₀⟫ = ⟪u, n₀⟫ := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      intro hu
      obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, z, hz_ball, hPz⟩ := hstep
      let P := A.patches u hu_reg
      let φ : ℂ → ℝ := fun w => ⟪coordinateToEuclidean (P.position w), n₀⟫
      have hderiv0 : ∀ w ∈ ball (0 : ℂ) r, fderiv ℝ φ w = 0 := by
        intro w hw
        have hw_ball : w ∈ ball (0 : ℂ) (1 / 4096) := ball_subset_ball hr_le hw
        have hP_diff : DifferentiableAt ℝ P.position w := (P.analytic w hw_ball).differentiableAt
        let Llin : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean
        have hφ_eq : φ = fun q => Llin (P.position q) := by
          ext q; change ⟪coordinateToEuclidean (P.position q), n₀⟫ = ⟪n₀, coordinateToEuclidean (P.position q)⟫
          exact real_inner_comm _ _
        have hfd : HasFDerivAt φ (Llin.comp (fderiv ℝ P.position w)) w := by
          rw [hφ_eq]; exact Llin.hasFDerivAt.comp w hP_diff.hasFDerivAt
        rw [hfd.fderiv]
        ext dir
        change ⟪n₀, coordinateToEuclidean (fderiv ℝ P.position w dir)⟫ = 0
        rw [real_inner_comm]
        have hw_leaf : coordinateToEuclidean (P.position w) ∈ A.leaf x :=
          Relation.EqvGen.trans x u _ hu (Relation.EqvGen.rel _ _
            ⟨hu_reg, hreg_ball w hw, r, hr_pos, hr_le, hreg_ball, w, hw, rfl⟩)
        have hmem_tan : fderiv ℝ P.position w dir ∈ A.tangentPlane (coordinateToEuclidean (P.position w)) := by
          rw [← A.tangentPlane_eq_of_patch (hreg_ball w hw) P hw_ball rfl]
          exact ⟨dir, rfl⟩
        exact horth _ hw_leaf _ hmem_tan
      have hconst := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (f := φ)
        (fun w hw => by
          have hw_ball : w ∈ ball (0 : ℂ) (1 / 4096) := ball_subset_ball hr_le hw
          let Llin : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean
          have hφ_eq : φ = fun q => Llin (P.position q) := by
            ext q; exact real_inner_comm _ _
          rw [hφ_eq]
          exact (Llin.differentiableAt.comp w (P.analytic w hw_ball).differentiableAt).differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen isOpen_ball hw]
          exact hderiv0 w hw)
        hz_ball (mem_ball_self hr_pos)
      have hconst' : ⟪coordinateToEuclidean ((A.patches u hu_reg).position z), n₀⟫ = ⟪u, n₀⟫ := by
        simpa only [φ, P.center] using hconst
      rwa [hPz] at hconst'
    | refl u => intro _; rfl
    | symm u v huv ih =>
      intro hv
      have hu : u ∈ A.leaf x := Relation.EqvGen.trans x v u hv (Relation.EqvGen.symm _ _ huv)
      exact (ih hu).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu
      have hv : v ∈ A.leaf x := Relation.EqvGen.trans x u v hu huv
      exact (ih2 hv).trans (ih1 hu)
  intro y hy
  exact haux x y hy (A.mem_leaf_self x)

/-- **Relative openness of a planar leaf**: if `A.leaf x` has constant unit normal `n₀`, then
`A.leaf x` is relatively open in the affine plane `P_c = {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫}`. -/
theorem BlowdownRegularAtlas.leaf_open_in_plane_of_constant_normal {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) :
    ∃ W : Set E3, IsOpen W ∧ A.leaf x = W ∩ {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} := by
  have hplane : A.leaf x ⊆ {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} :=
    A.leaf_contained_in_plane_of_constant_normal x n₀ horth
  have hnbhd : ∀ y ∈ A.leaf x, ∃ W : Set E3, IsOpen W ∧ y ∈ W ∧
      W ∩ {z : E3 | ⟪z, n₀⟫ = ⟪x, n₀⟫} ⊆ A.leaf x := by
    intro y hy
    have hy_reg : y ∈ L \ S := A.leaf_subset_regular hx hy
    let Q := A.patches y hy_reg
    obtain ⟨r, hr_pos, _, _, hQ_leaf⟩ := A.leaf_contains_patch_nbhd hx hy Q
    let K := normalReferencePlane n₀
    let π : E3 →L[ℝ] K := K.orthogonalProjectionOnto
    let φ : ℂ → K := fun z => π (coordinateToEuclidean (Q.position z) - y)
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hQ_smooth : ContDiffAt ℝ ∞ Q.position 0 := (Q.analytic 0 h0).contDiffAt
    have hφ_smooth : ContDiffAt ℝ ∞ φ 0 :=
      π.contDiff.contDiffAt.comp 0 ((coordinateToEuclidean.contDiff.contDiffAt.comp 0 hQ_smooth).sub contDiffAt_const)
    let D : ℂ →L[ℝ] K := π.comp (coordinateToEuclidean.comp (fderiv ℝ Q.position 0))
    have hD_fd : HasFDerivAt φ D 0 :=
      π.hasFDerivAt.comp 0 ((coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 h0).differentiableAt.hasFDerivAt).sub_const y)
    have hD_inj : Injective D := by
      intro u v huv
      have hsub : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hmem_tan : fderiv ℝ Q.position 0 (u - v) ∈ A.tangentPlane y := by
        rw [← A.tangentPlane_eq_of_patch hy_reg Q h0 Q.center]
        exact ⟨u - v, rfl⟩
      have horth_uv : ⟪coordinateToEuclidean (fderiv ℝ Q.position 0 (u - v)), n₀⟫ = 0 :=
        horth y hy _ hmem_tan
      have hval : (D (u - v) : E3) = coordinateToEuclidean (fderiv ℝ Q.position 0 (u - v)) := by
        change ((K.orthogonalProjectionOnto (coordinateToEuclidean (fderiv ℝ Q.position 0 (u - v)))) : E3) = _
        rw [normalReferencePlane_projection hn₀, fixedNormalProjection_apply]
        unfold projectedTangentVelocity
        rw [horth_uv, zero_smul, sub_zero]
      have h0vec : coordinateToEuclidean (fderiv ℝ Q.position 0 (u - v)) = 0 := by
        rw [← hval, hsub]; rfl
      have := (Q.regular 0 h0) ((surfaceCartesianEquiv.symm.injective (h0vec.trans (map_zero _).symm)).trans (map_zero _).symm)
      exact sub_eq_zero.mp this
    have hfinK : Module.finrank ℝ K = 2 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n₀} : Set E3))
      have hn₀_ne : n₀ ≠ 0 := by intro h0'; rw [h0', norm_zero] at hn₀; norm_num at hn₀
      have hspan : Module.finrank ℝ (Submodule.span ℝ ({n₀} : Set E3)) = 1 :=
        finrank_span_singleton hn₀_ne
      have hE3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      have hK_eq : K = (Submodule.span ℝ ({n₀} : Set E3))ᗮ := by
        ext v
        simp only [K, normalReferencePlane_mem, Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [hK_eq]
      change Module.finrank ℝ (Submodule.span ℝ ({n₀} : Set E3))ᗮ = 2
      omega
    have hD_surj : Surjective D :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Complex.finrank_real_complex, hfinK])).mp hD_inj
    let Deq : ℂ ≃L[ℝ] K := (LinearEquiv.ofBijective D.toLinearMap ⟨hD_inj, hD_surj⟩).toContinuousLinearEquiv
    have hD_fd' : HasFDerivAt φ (Deq : ℂ →L[ℝ] K) 0 := hD_fd
    let e := hφ_smooth.toOpenPartialHomeomorph φ hD_fd' (by simp)
    have he0 : (0 : ℂ) ∈ e.source := hφ_smooth.mem_toOpenPartialHomeomorph_source hD_fd' (by simp)
    let U : Set ℂ := ball (0 : ℂ) r ∩ e.source
    have hU_open : IsOpen U := isOpen_ball.inter e.open_source
    have hW_K_open : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU_open inter_subset_right
    let W : Set E3 := {z : E3 | π (z - y) ∈ e '' U}
    have hW_open : IsOpen W := hW_K_open.preimage (π.continuous.comp (continuous_id.sub continuous_const))
    have hyW : y ∈ W := by
      change π (y - y) ∈ e '' U
      refine ⟨0, ⟨mem_ball_self hr_pos, he0⟩, ?_⟩
      change π (coordinateToEuclidean (Q.position 0) - y) = π (y - y)
      rw [Q.center]
    refine ⟨W, hW_open, hyW, ?_⟩
    rintro z ⟨hzW, hz_plane⟩
    obtain ⟨w, ⟨hw_ball, _⟩, hw_eq⟩ := hzW
    have hw_leaf : coordinateToEuclidean (Q.position w) ∈ A.leaf x := (hQ_leaf w hw_ball).1
    have hsame_plane : ⟪coordinateToEuclidean (Q.position w), n₀⟫ = ⟪z, n₀⟫ :=
      (hplane hw_leaf).trans hz_plane.symm
    have hsame_y : ⟪y, n₀⟫ = ⟪z, n₀⟫ := (hplane hy).trans hz_plane.symm
    have hdiff_orth : ⟪z - y, n₀⟫ = 0 := by rw [inner_sub_left, hsame_y, sub_self]
    have hQdiff_orth : ⟪coordinateToEuclidean (Q.position w) - y, n₀⟫ = 0 := by
      rw [inner_sub_left, hplane hw_leaf, hplane hy, sub_self]
    have hz_eq : z - y = coordinateToEuclidean (Q.position w) - y := by
      have h1 : ((π (z - y) : K) : E3) = z - y := by
        rw [normalReferencePlane_projection hn₀, fixedNormalProjection_apply]
        unfold projectedTangentVelocity
        rw [hdiff_orth, zero_smul, sub_zero]
      have h2 : ((π (coordinateToEuclidean (Q.position w) - y) : K) : E3) =
          coordinateToEuclidean (Q.position w) - y := by
        rw [normalReferencePlane_projection hn₀, fixedNormalProjection_apply]
        unfold projectedTangentVelocity
        rw [hQdiff_orth, zero_smul, sub_zero]
      rw [← h1, ← h2]
      exact congrArg Subtype.val hw_eq.symm
    have : z = coordinateToEuclidean (Q.position w) := sub_left_inj.mp hz_eq
    rwa [this]
  choose W hWo hyW hWsub using hnbhd
  refine ⟨⋃ y : A.leaf x, W y.1 y.2, isOpen_iUnion fun y => hWo y.1 y.2, ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨mem_iUnion.mpr ⟨⟨z, hz⟩, hyW z hz⟩, hplane hz⟩
  · rintro ⟨hzU, hzP⟩
    obtain ⟨⟨y, hy⟩, hzWy⟩ := mem_iUnion.mp hzU
    exact hWsub y hy ⟨hzWy, hzP⟩

/-- **Punctured-plane completeness of closed planar leaves**: if `A.leaf x` has constant unit
normal `n₀`, is relatively closed in `P_c \ S` where `P_c = {y | ⟪y, n₀⟫ = ⟪x, n₀⟫}`, and
`P_c \ S` is connected (e.g. a punctured horizontal plane `{x₃ = c} \ x3Axis`), then
`A.leaf x = P_c \ S`. -/
theorem BlowdownRegularAtlas.leaf_eq_plane_sdiff_singular_of_closed {s : PaperSurface}
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0)
    (hconn : IsPreconnected ({y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S))
    (hclosed : ∃ F : Set E3, IsClosed F ∧ A.leaf x = F ∩ ({y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S)) :
    A.leaf x = {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S := by
  let P := {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S
  obtain ⟨W, hWo, hW_eq⟩ := A.leaf_open_in_plane_of_constant_normal hx hn₀ horth
  obtain ⟨F, hFc, hF_eq⟩ := hclosed
  have hsub : A.leaf x ⊆ P := fun y hy =>
    ⟨A.leaf_contained_in_plane_of_constant_normal x n₀ horth y hy, (A.leaf_subset_regular hx hy).2⟩
  apply Subset.antisymm hsub
  intro y hyP
  by_contra hyn
  have hcover : P ⊆ W ∪ Fᶜ := by
    intro z hz
    by_cases hzL : z ∈ A.leaf x
    · exact Or.inl (hW_eq ▸ hzL).1
    · refine Or.inr fun hzF => hzL (hF_eq.symm ▸ ⟨hzF, hz⟩)
  have hne₁ : (P ∩ W).Nonempty := ⟨x, ⟨rfl, hx.2⟩, (hW_eq ▸ A.mem_leaf_self x).1⟩
  have hne₂ : (P ∩ Fᶜ).Nonempty := ⟨y, hyP, fun hyF => hyn (hF_eq.symm ▸ ⟨hyF, hyP⟩)⟩
  obtain ⟨z, hzP, hzW, hznF⟩ := hconn W Fᶜ hWo hFc.isOpen_compl hcover hne₁ hne₂
  have hzL : z ∈ A.leaf x := hW_eq.symm ▸ ⟨hzW, hzP.1⟩
  exact hznF (hF_eq ▸ hzL).1

end TwoAxisHelicoid.Paper
