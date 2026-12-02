import TwoAxisHelicoid.PaperAxisCompactification
import TwoAxisHelicoid.PaperAxisComplementExactlyTwoDisks
import TwoAxisHelicoid.PaperBlowdownCompatibleSheets
import TwoAxisHelicoid.PaperEndTopology
import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.HarmonicLocalMaximum
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.CurvatureScaleDilation

/-!
# Two-Axis Blowdown Symmetry, Automatic Singular Axis, and Height Rigidity

This lightweight module (zero `TraceData` imports) establishes structural shortcuts available
for every raw `PaperSurface` containing the two coordinate axes `x1Axis` and `x3Axis`
(normalized via `PaperSurface.orthogonal_lines_axes_frame`, with NO asymptotic helicoid or
conformal filling assumed except in the explicit helicoid-axis classification theorem):

1. **Exact curvature-scale invariance under Schwarz half-turns**
   (`paper_two_axis_curvature_halfTurn_invariance`): for the involutions `f, g` of
   `paper_coordinate_axes_compactification`, both `f` and `g` preserve
   `surfaceCurvatureScale (fun q => a • s.position q)` at every point `p : s.carrier` and
   every scale `a > 0`.
2. **Blowdown symmetry & axis containment** (`paper_two_axis_blowdown_symmetry`,
   `paper_two_axis_blowdown_symmetric_compatible_sheets`): for every blowdown subsequence
   `(S, L)` of `a_n • s.image`, BOTH `L` and the curvature singular set `S` are invariant under
   the three coordinate half-turns `R₁, R₃, R₂ = R₁ ∘ R₃`, and `x1Axis ∪ x3Axis ⊆ L`.
3. **Discrete foliation-normal classification & automatic singular axis**
   (`parallel_foliation_normal_of_halfTurns`, `two_axis_singular_subset_x3Axis`,
   `two_axis_singular_eq_x3Axis`, `two_axis_singular_subset_x1Axis`,
   `two_axis_singular_eq_x1Axis`, `two_axis_singular_subset_x2Axis`):
   any plane family invariant under `R₁, R₃` has normal in `{±e₁, ±e₂, ±e₃}`; and whenever an
   `R₁, R₃`-invariant singular set `S` meets each plane orthogonal to `e₃` (resp. `e₁`) in at
   most one point (resp. a unique point), `S ⊆ x3Axis` (resp. `S = x3Axis`) **automatically** —
   bypassing Meeks's Lipschitz regularity theorem and Bernstein–Breiner Lemma D.3.
4. **Exclusion of `x2Axis` / `±e₂` for asymptotic helicoids**
   (`two_axis_asymptotic_helicoid_axis_eq_x1_or_x3`,
   `two_axis_asymptotic_helicoid_axis_not_x2Axis`): any helicoid `H` with axis `Z` satisfying
   `DistTendsToZero s.image H` must satisfy `Z = x1Axis ∨ Z = x3Axis` (in particular `Z ≠ x2Axis`).
5. **Two-axis disk symmetry & harmonic height rigidity**
   (`paper_axis_vertical_reflection_changes_component`,
   `paper_axis_normal_halfTurn_preserves_components`,
   `paper_coordinate_no_local_max`, `paper_coordinate_no_local_min`,
   `paper_coordinate_strict_frontier_extremum`, `paper_no_closed_coordinate_level_domain`):
   both `f` (`R₁`) and `g` (`R₃`) swap the two open disks `D₁, D₂` of `s.axisComplement`,
   while `J = f ∘ g` (`R₂`) preserves each disk; and on every raw `PaperSurface`, no coordinate
   function `x_j` (in particular height `x₃`) has an interior local extremum or a closed level
   curve bounding a relatively compact open domain (e.g., inside `D₁` or `D₂`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Matrix InnerProductSpace TopologicalSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Coordinate Axes and Half-Turn Linear Isometries -/

/-- The unit vector `e₁ = (1, 0, 0)`. -/
def e1 : E3 := coordinateToEuclidean ![1, 0, 0]

/-- The unit vector `e₂ = (0, 1, 0)`. -/
def e2 : E3 := coordinateToEuclidean ![0, 1, 0]

/-- The `x₂`-axis `{(0, t, 0) | t ∈ ℝ}`. -/
def x2Axis : Set E3 := range fun s : ℝ => coordinateToEuclidean ![0, s, 0]

/-- The half-turn `R₂(x₀, x₁, x₂) = (-x₀, x₁, -x₂)` about the `x₂`-axis. -/
def halfTurnY (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 0, x 1, -x 2]

/-- `halfTurnX` as a continuous linear equivalence of `Fin 3 → ℝ`. -/
def halfTurnX_linEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun := halfTurnX
  invFun := halfTurnX
  left_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnX]
  right_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnX]
  map_add' := fun u v => by ext j; fin_cases j <;> simp [halfTurnX, add_comm]
  map_smul' := fun r v => by ext j; fin_cases j <;> simp [halfTurnX]
  continuous_toFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 2).neg
  continuous_invFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 2).neg

/-- `halfTurnZ` as a continuous linear equivalence of `Fin 3 → ℝ`. -/
def halfTurnZ_linEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun := halfTurnZ
  invFun := halfTurnZ
  left_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnZ]
  right_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnZ]
  map_add' := fun u v => by ext j; fin_cases j <;> simp [halfTurnZ, add_comm]
  map_smul' := fun r v => by ext j; fin_cases j <;> simp [halfTurnZ]
  continuous_toFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact (continuous_apply 0).neg
    · exact (continuous_apply 1).neg
    · exact continuous_apply 2
  continuous_invFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact (continuous_apply 0).neg
    · exact (continuous_apply 1).neg
    · exact continuous_apply 2

/-- `halfTurnY` as a continuous linear equivalence of `Fin 3 → ℝ`. -/
def halfTurnY_linEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun := halfTurnY
  invFun := halfTurnY
  left_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnY]
  right_inv := fun v => by ext j; fin_cases j <;> simp [halfTurnY]
  map_add' := fun u v => by ext j; fin_cases j <;> simp [halfTurnY, add_comm]
  map_smul' := fun r v => by ext j; fin_cases j <;> simp [halfTurnY]
  continuous_toFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact (continuous_apply 0).neg
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg
  continuous_invFun := by
    apply continuous_pi; intro j; fin_cases j
    · exact (continuous_apply 0).neg
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg

theorem halfTurnX_linEquiv_dot (u v : Fin 3 → ℝ) :
    halfTurnX_linEquiv u ⬝ᵥ halfTurnX_linEquiv v = u ⬝ᵥ v := by
  simp [halfTurnX_linEquiv, halfTurnX, dotProduct, Fin.sum_univ_three]

theorem halfTurnZ_linEquiv_dot (u v : Fin 3 → ℝ) :
    halfTurnZ_linEquiv u ⬝ᵥ halfTurnZ_linEquiv v = u ⬝ᵥ v := by
  simp [halfTurnZ_linEquiv, halfTurnZ, dotProduct, Fin.sum_univ_three]

theorem halfTurnX_linEquiv_cross (u v : Fin 3 → ℝ) :
    halfTurnX_linEquiv (u ⨯₃ v) = halfTurnX_linEquiv u ⨯₃ halfTurnX_linEquiv v := by
  ext j; fin_cases j <;>
    simp [halfTurnX_linEquiv, halfTurnX, crossProduct] <;> ring

theorem halfTurnZ_linEquiv_cross (u v : Fin 3 → ℝ) :
    halfTurnZ_linEquiv (u ⨯₃ v) = halfTurnZ_linEquiv u ⨯₃ halfTurnZ_linEquiv v := by
  ext j; fin_cases j <;>
    simp [halfTurnZ_linEquiv, halfTurnZ, crossProduct] <;> ring

/-- Euclidean linear isometry `R₁(x₀, x₁, x₂) = (x₀, -x₁, -x₂)`. -/
def halfTurnX_E3 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => coordinateToEuclidean (halfTurnX (WithLp.ofLp x))
  invFun := fun x => coordinateToEuclidean (halfTurnX (WithLp.ofLp x))
  left_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnX]
  right_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnX]
  map_add' := fun x y => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnX, add_comm]
  map_smul' := fun r x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnX]
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateToEuclidean (halfTurnX (WithLp.ofLp x))‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_coord_sq, ← coord_ofLp x, norm_coord_sq]
    simp [halfTurnX]

/-- Euclidean linear isometry `R₃(x₀, x₁, x₂) = (-x₀, -x₁, x₂)`. -/
def halfTurnZ_E3 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => coordinateToEuclidean (halfTurnZ (WithLp.ofLp x))
  invFun := fun x => coordinateToEuclidean (halfTurnZ (WithLp.ofLp x))
  left_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnZ]
  right_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnZ]
  map_add' := fun x y => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnZ, add_comm]
  map_smul' := fun r x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnZ]
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateToEuclidean (halfTurnZ (WithLp.ofLp x))‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_coord_sq, ← coord_ofLp x, norm_coord_sq]
    simp [halfTurnZ]

/-- Euclidean linear isometry `R₂(x₀, x₁, x₂) = (-x₀, x₁, -x₂) = R₁ ∘ R₃`. -/
def halfTurnY_E3 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => coordinateToEuclidean (halfTurnY (WithLp.ofLp x))
  invFun := fun x => coordinateToEuclidean (halfTurnY (WithLp.ofLp x))
  left_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnY]
  right_inv := fun x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnY]
  map_add' := fun x y => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnY, add_comm]
  map_smul' := fun r x => by apply PiLp.ext; intro j; fin_cases j <;> simp [halfTurnY]
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateToEuclidean (halfTurnY (WithLp.ofLp x))‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_coord_sq, ← coord_ofLp x, norm_coord_sq]
    simp [halfTurnY]

theorem halfTurnX_E3_involutive (x : E3) : halfTurnX_E3 (halfTurnX_E3 x) = x :=
  halfTurnX_E3.left_inv x

theorem halfTurnZ_E3_involutive (x : E3) : halfTurnZ_E3 (halfTurnZ_E3 x) = x :=
  halfTurnZ_E3.left_inv x

theorem halfTurnY_E3_involutive (x : E3) : halfTurnY_E3 (halfTurnY_E3 x) = x :=
  halfTurnY_E3.left_inv x

theorem halfTurnX_comp_halfTurnZ_E3 (x : E3) :
    halfTurnX_E3 (halfTurnZ_E3 x) = halfTurnY_E3 x := by
  apply PiLp.ext; intro j
  fin_cases j <;> simp [halfTurnX_E3, halfTurnZ_E3, halfTurnY_E3, halfTurnX, halfTurnZ, halfTurnY]

theorem halfTurnX_E3_coord (v : Fin 3 → ℝ) :
    halfTurnX_E3 (coordinateToEuclidean v) = coordinateToEuclidean (halfTurnX v) := rfl

theorem halfTurnZ_E3_coord (v : Fin 3 → ℝ) :
    halfTurnZ_E3 (coordinateToEuclidean v) = coordinateToEuclidean (halfTurnZ v) := rfl

theorem halfTurnY_E3_coord (v : Fin 3 → ℝ) :
    halfTurnY_E3 (coordinateToEuclidean v) = coordinateToEuclidean (halfTurnY v) := rfl

/-! ### Part 2: Exact Curvature-Scale Invariance under Orthogonal Maps & Half-Turns -/

private def orthogonalEuclideanEquiv (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => coordinateToEuclidean (L (WithLp.ofLp x))
  invFun := fun x => coordinateToEuclidean (L.symm (WithLp.ofLp x))
  left_inv := fun x => by apply PiLp.ext; intro j; simp
  right_inv := fun x => by apply PiLp.ext; intro j; simp
  map_add' := fun x y => by apply PiLp.ext; intro j; simp [map_add]
  map_smul' := fun r x => by apply PiLp.ext; intro j; simp [map_smul]
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
    exact horth (WithLp.ofLp x) (WithLp.ofLp x)

/-- An orientation-preserving orthogonal linear transformation of `ℝ³` preserves
`chartCurvatureScale` in any regular minimal chart. -/
theorem chartCurvatureScale_orthogonal_orientation {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (reg : RegularImmersionChart X e) {z : ℂ} (hz : z ∈ e.target)
    (minimal : coordinateMeanCurvature (X ∘ e.symm) z = 0)
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v)
    (hcross : ∀ u v, L (u ⨯₃ v) = L u ⨯₃ L v) :
    chartCurvatureScale ((L ∘ X) ∘ e.symm) z = chartCurvatureScale (X ∘ e.symm) z := by
  let Y := X ∘ e.symm
  let LE := orthogonalEuclideanEquiv L horth
  have hregL : RegularImmersionChart (L ∘ X) e := by
    intro w hw
    obtain ⟨hs, hi⟩ := reg w hw
    have hcomp : (L ∘ X) ∘ e.symm = L.toContinuousLinearMap ∘ Y := rfl
    refine ⟨L.contDiff.contDiffAt.comp w hs, ?_⟩
    rw [hcomp, (L.toContinuousLinearMap.hasFDerivAt.comp w
      (hs.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact L.injective.comp hi
  have hminL : coordinateMeanCurvature ((L ∘ X) ∘ e.symm) z = 0 := by
    have hmetric : ∀ u v, L u ⬝ᵥ L v = (1 : ℝ) * (u ⬝ᵥ v) := fun u v => by
      rw [one_mul]; exact horth u v
    exact coordinate_minimal_linear_similarity L hmetric minimal
  have hnorm_eq : euclideanUnitChartNormal ((L ∘ X) ∘ e.symm) =ᶠ[𝓝 z]
      (fun w => LE (euclideanUnitChartNormal Y w)) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    have hdiff : DifferentiableAt ℝ Y w := (reg w hw).1.differentiableAt (by simp)
    have hfd : fderiv ℝ (L ∘ Y) w = L.toContinuousLinearMap.comp (fderiv ℝ Y w) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp w hdiff.hasFDerivAt).fderiv
    have hcr : surfaceTangentCross (L ∘ Y) w = L (surfaceTangentCross Y w) := by
      unfold surfaceTangentCross
      change fderiv ℝ (L ∘ Y) w 1 ⨯₃ fderiv ℝ (L ∘ Y) w I = _
      rw [hfd]
      exact (hcross _ _).symm
    have hLE_apply (v : Fin 3 → ℝ) : LE (coordinateToEuclidean v) = coordinateToEuclidean (L v) := rfl
    unfold euclideanUnitChartNormal
    change ‖coordinateToEuclidean (surfaceTangentCross (L ∘ Y) w)‖⁻¹ •
        coordinateToEuclidean (surfaceTangentCross (L ∘ Y) w) =
      LE (‖coordinateToEuclidean (surfaceTangentCross Y w)‖⁻¹ •
        coordinateToEuclidean (surfaceTangentCross Y w))
    rw [hcr, ← hLE_apply, LE.norm_map, map_smul]
  have hN_diff : DifferentiableAt ℝ (euclideanUnitChartNormal Y) z :=
    (euclideanUnitChartNormal_contDiffAt ((reg z hz).1.of_le (by simp)) (reg z hz).2).differentiableAt (by simp)
  have hN_len : ‖fderiv ℝ (euclideanUnitChartNormal ((L ∘ X) ∘ e.symm)) z 1‖ =
      ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ := by
    rw [hnorm_eq.fderiv_eq]
    change ‖fderiv ℝ (LE.toContinuousLinearMap ∘ euclideanUnitChartNormal Y) z 1‖ = _
    rw [(LE.toContinuousLinearMap.hasFDerivAt.comp z hN_diff.hasFDerivAt).fderiv]
    exact LE.norm_map _
  have hT_len : ‖coordinateToEuclidean (fderiv ℝ ((L ∘ X) ∘ e.symm) z 1)‖ =
      ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ := by
    have hdiff : DifferentiableAt ℝ Y z := (reg z hz).1.differentiableAt (by simp)
    have hfd : fderiv ℝ (L ∘ Y) z = L.toContinuousLinearMap.comp (fderiv ℝ Y z) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    change ‖coordinateToEuclidean (fderiv ℝ (L ∘ Y) z 1)‖ = _
    rw [hfd]
    exact LE.norm_map (coordinateToEuclidean (fderiv ℝ Y z 1))
  have hidL := regular_minimal_chart_normal_derivative_length hregL hz hminL (1 : ℂ)
  have hid := regular_minimal_chart_normal_derivative_length reg hz minimal (1 : ℂ)
  rw [hN_len, hT_len, hid] at hidL
  have hne : ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ ≠ 0 := by
    intro h0
    have h1 := congrArg surfaceCartesianEquiv (norm_eq_zero.mp h0)
    rw [surfaceCartesian_toEuclidean, map_zero] at h1
    exact one_ne_zero ((reg z hz).2 (h1.trans (map_zero _).symm))
  exact mul_right_cancel₀ hne hidL.symm

/-- Exact curvature-scale invariance under an involutive homeomorphism acting spatially by an
orientation-preserving orthogonal linear equivalence. -/
private theorem surfaceCurvatureScale_involutive_orthogonal (s : PaperSurface)
    (h : s.carrier ≃ₜ s.carrier) (hinv : Involutive h)
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v)
    (hcross : ∀ u v, L (u ⨯₃ v) = L u ⨯₃ L v)
    (hmove : ∀ q, s.position (h q) = L (s.position q)) (p : s.carrier) :
    surfaceCurvatureScale s.position (h p) = surfaceCurvatureScale s.position p := by
  let e := chartAt ℂ (h p)
  have he_mem : h p ∈ e.source := mem_chart_source ℂ (h p)
  let e_pull : OpenPartialHomeomorph s.carrier ℂ := h.toOpenPartialHomeomorph.trans e
  have hp_mem : p ∈ e_pull.source := ⟨mem_univ _, he_mem⟩
  have hcomp : s.position ∘ e_pull.symm = (L ∘ s.position) ∘ e.symm := by
    ext z j
    change s.position (h.symm (e.symm z)) j = L (s.position (e.symm z)) j
    have hsym : h.symm (e.symm z) = h (e.symm z) := by
      have := hinv (h.symm (e.symm z))
      rw [h.apply_symm_apply] at this
      exact this.symm
    rw [hsym, hmove]
  have hreg_pull : RegularImmersionChart s.position e_pull := by
    intro z hz
    have hz_e : z ∈ e.target := hz.1
    obtain ⟨hs, hi⟩ := s.regular_charts (h p) z hz_e
    rw [hcomp]
    refine ⟨L.contDiff.contDiffAt.comp z hs, ?_⟩
    have hfd : fderiv ℝ (L.toContinuousLinearMap ∘ (s.position ∘ e.symm)) z =
        L.toContinuousLinearMap.comp (fderiv ℝ (s.position ∘ e.symm) z) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp z (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
    change Function.Injective (fderiv ℝ (L.toContinuousLinearMap ∘ (s.position ∘ e.symm)) z)
    rw [hfd]
    exact L.injective.comp hi
  have heq_p := surfaceCurvatureScale_eq_in_chart s.regular_charts s.minimal hreg_pull hp_mem
  rw [heq_p, hcomp]
  have hep_eq : e_pull p = e (h p) := rfl
  rw [hep_eq]
  exact (chartCurvatureScale_orthogonal_orientation (s.regular_charts (h p))
    (e.map_source he_mem) (s.minimal (h p)) L horth hcross).symm

/-- **Exact curvature-scale invariance under both Schwarz half-turns** at every positive scale
`a > 0` for any normalized two-axis `PaperSurface`. -/
theorem paper_two_axis_curvature_halfTurn_invariance (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ f g : s.carrier ≃ₜ s.carrier,
      Involutive f ∧ Involutive g ∧
      (∀ p, s.position (f p) = halfTurnX (s.position p)) ∧
      (∀ p, s.position (g p) = halfTurnZ (s.position p)) ∧
      (∀ p, f (g p) = g (f p)) ∧
      (∀ a : ℝ, 0 < a → ∀ p : s.carrier,
        surfaceCurvatureScale (fun q => a • s.position q) (f p) =
          surfaceCurvatureScale (fun q => a • s.position q) p) ∧
      (∀ a : ℝ, 0 < a → ∀ p : s.carrier,
        surfaceCurvatureScale (fun q => a • s.position q) (g p) =
          surfaceCurvatureScale (fun q => a • s.position q) p) := by
  obtain ⟨_, _, _, f, g, _, _, _, _, _, _, _, hfi, hgi, hfmove, hgmove, hcomm, _⟩ :=
    paper_coordinate_axes_compactification s horizontal vertical
  have hf1 (p : s.carrier) : surfaceCurvatureScale s.position (f p) = surfaceCurvatureScale s.position p :=
    surfaceCurvatureScale_involutive_orthogonal s f hfi halfTurnX_linEquiv
      halfTurnX_linEquiv_dot halfTurnX_linEquiv_cross hfmove p
  have hg1 (p : s.carrier) : surfaceCurvatureScale s.position (g p) = surfaceCurvatureScale s.position p :=
    surfaceCurvatureScale_involutive_orthogonal s g hgi halfTurnZ_linEquiv
      halfTurnZ_linEquiv_dot halfTurnZ_linEquiv_cross hgmove p
  refine ⟨f, g, hfi, hgi, hfmove, hgmove, hcomm, ?_, ?_⟩
  · intro a ha p
    have h1 := positive_surface_dilation_curvature s.regular_charts s.minimal ha 0 (f p)
    have h2 := positive_surface_dilation_curvature s.regular_charts s.minimal ha 0 p
    simp only [sub_zero] at h1 h2
    rw [h1, h2, hf1 p]
  · intro a ha p
    have h1 := positive_surface_dilation_curvature s.regular_charts s.minimal ha 0 (g p)
    have h2 := positive_surface_dilation_curvature s.regular_charts s.minimal ha 0 p
    simp only [sub_zero] at h1 h2
    rw [h1, h2, hg1 p]

/-! ### Part 3: Blowdown Symmetry and Axis Containment -/

/-- For ANY blowdown limit `(S, L)` of a normalized two-axis `PaperSurface`, both `L` and the
curvature singular set `S` are invariant under all three half-turns `R₁, R₃, R₂`, and
`x1Axis ∪ x3Axis ⊆ L`. -/
theorem paper_two_axis_blowdown_symmetry (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) {S L : Set E3}
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∉ V) :
    x1Axis ⊆ L ∧ x3Axis ⊆ L ∧
      (∀ x, halfTurnX_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnZ_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnY_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnX_E3 x ∈ S ↔ x ∈ S) ∧
      (∀ x, halfTurnZ_E3 x ∈ S ↔ x ∈ S) ∧
      (∀ x, halfTurnY_E3 x ∈ S ↔ x ∈ S) := by
  obtain ⟨f, g, _, _, hfmove, hgmove, _, hfcurv, hgcurv⟩ :=
    paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  have hmemL_of_all (x : E3) (hx : ∀ n, ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) = x) :
      x ∈ L := by
    by_contra hnot
    obtain ⟨V, hV, hev⟩ := outside x hnot
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨q, hq⟩ := hx n
    exact hn q (hq.symm ▸ mem_of_mem_nhds hV)
  have hx1 : x1Axis ⊆ L := by
    rintro _ ⟨t, rfl⟩
    apply hmemL_of_all
    intro n
    obtain ⟨q, hq⟩ := horizontal (t / a n)
    refine ⟨q, ?_⟩
    rw [hq]
    apply PiLp.ext; intro j
    fin_cases j
    · change a n * (t / a n) = t; exact mul_div_cancel₀ t (positive n).ne'
    · simp
    · simp
  have hx3 : x3Axis ⊆ L := by
    rintro _ ⟨t, rfl⟩
    apply hmemL_of_all
    intro n
    obtain ⟨q, hq⟩ := vertical (t / a n)
    refine ⟨q, ?_⟩
    rw [hq]
    apply PiLp.ext; intro j
    fin_cases j
    · simp
    · simp
    · change a n * (t / a n) = t; exact mul_div_cancel₀ t (positive n).ne'
  have hL_symm (R : E3 ≃ₗᵢ[ℝ] E3) (h : s.carrier ≃ₜ s.carrier)
      (hact : ∀ q, coordinateToEuclidean (s.position (h q)) = R (coordinateToEuclidean (s.position q)))
      (x : E3) (hx : x ∈ L) : R x ∈ L := by
    by_contra hnot
    obtain ⟨V, hV, hmiss⟩ := outside (R x) hnot
    have hpre : R ⁻¹' V ∈ 𝓝 x := R.continuous.continuousAt.preimage_mem_nhds hV
    have hhit := hits x hx (R ⁻¹' V) hpre
    obtain ⟨n, ⟨q, hq⟩, hno⟩ := (hhit.and hmiss).exists
    apply hno (h q)
    rw [hact q, ← map_smul]
    exact hq
  have hS_symm (R : E3 ≃ₗᵢ[ℝ] E3) (h : s.carrier ≃ₜ s.carrier)
      (hact : ∀ q, coordinateToEuclidean (s.position (h q)) = R (coordinateToEuclidean (s.position q)))
      (hcurv : ∀ n q, surfaceCurvatureScale (fun w => a n • s.position w) (h q) =
        surfaceCurvatureScale (fun w => a n • s.position w) q)
      (x : E3) (hx : x ∈ S) : R x ∈ S := by
    by_contra hnot
    obtain ⟨V, hV, B, hbd⟩ := regular (R x) hnot
    have hpre : R ⁻¹' V ∈ 𝓝 x := R.continuous.continuousAt.preimage_mem_nhds hV
    have hbu := blowup x hx (R ⁻¹' V) hpre B
    obtain ⟨n, ⟨q, hq, hbig⟩, hle⟩ := (hbu.and hbd).exists
    have hmem : a n • coordinateToEuclidean (s.position (h q)) ∈ V := by
      rw [hact q, ← map_smul]; exact hq
    have hle' := hle (h q) hmem
    rw [hcurv n q] at hle'
    linarith
  have hf_act (q : s.carrier) :
      coordinateToEuclidean (s.position (f q)) = halfTurnX_E3 (coordinateToEuclidean (s.position q)) := by
    rw [hfmove q]; rfl
  have hg_act (q : s.carrier) :
      coordinateToEuclidean (s.position (g q)) = halfTurnZ_E3 (coordinateToEuclidean (s.position q)) := by
    rw [hgmove q]; rfl
  have hLX : ∀ x, halfTurnX_E3 x ∈ L ↔ x ∈ L := fun x =>
    ⟨fun h => by simpa only [halfTurnX_E3_involutive] using hL_symm halfTurnX_E3 f hf_act (halfTurnX_E3 x) h,
     hL_symm halfTurnX_E3 f hf_act x⟩
  have hLZ : ∀ x, halfTurnZ_E3 x ∈ L ↔ x ∈ L := fun x =>
    ⟨fun h => by simpa only [halfTurnZ_E3_involutive] using hL_symm halfTurnZ_E3 g hg_act (halfTurnZ_E3 x) h,
     hL_symm halfTurnZ_E3 g hg_act x⟩
  have hLY : ∀ x, halfTurnY_E3 x ∈ L ↔ x ∈ L := fun x => by
    rw [← halfTurnX_comp_halfTurnZ_E3, hLX, hLZ]
  have hSX : ∀ x, halfTurnX_E3 x ∈ S ↔ x ∈ S := fun x =>
    ⟨fun h => by
       have := hS_symm halfTurnX_E3 f hf_act (fun n => hfcurv (a n) (positive n)) (halfTurnX_E3 x) h
       rwa [halfTurnX_E3_involutive] at this,
     hS_symm halfTurnX_E3 f hf_act (fun n => hfcurv (a n) (positive n)) x⟩
  have hSZ : ∀ x, halfTurnZ_E3 x ∈ S ↔ x ∈ S := fun x =>
    ⟨fun h => by
       have := hS_symm halfTurnZ_E3 g hg_act (fun n => hgcurv (a n) (positive n)) (halfTurnZ_E3 x) h
       rwa [halfTurnZ_E3_involutive] at this,
     hS_symm halfTurnZ_E3 g hg_act (fun n => hgcurv (a n) (positive n)) x⟩
  have hSY : ∀ x, halfTurnY_E3 x ∈ S ↔ x ∈ S := fun x => by
    rw [← halfTurnX_comp_halfTurnZ_E3, hSX, hSZ]
  exact ⟨hx1, hx3, hLX, hLZ, hLY, hSX, hSZ, hSY⟩

/-! ### Part 4: Discrete Foliation-Normal Classification & Automatic Singular Axis -/

/-- If a unit vector `n₀ ∈ E3` generates a parallel-plane foliation whose unoriented normal line
`{n₀, -n₀}` is preserved by both `halfTurnX_E3` and `halfTurnZ_E3`, then `n₀` MUST be one of the
six coordinate unit vectors `±e₁, ±e₂, ±e₃`. -/
theorem parallel_foliation_normal_of_halfTurns (n₀ : E3) (hunit : ‖n₀‖ = 1)
    (hX : halfTurnX_E3 n₀ = n₀ ∨ halfTurnX_E3 n₀ = -n₀)
    (hZ : halfTurnZ_E3 n₀ = n₀ ∨ halfTurnZ_E3 n₀ = -n₀) :
    n₀ = e1 ∨ n₀ = -e1 ∨ n₀ = e2 ∨ n₀ = -e2 ∨ n₀ = e3 ∨ n₀ = -e3 := by
  have hsq : n₀ 0 ^ 2 + n₀ 1 ^ 2 + n₀ 2 ^ 2 = 1 := by
    have h1 := norm_coord_sq (WithLp.ofLp n₀)
    rw [coord_ofLp, hunit, one_pow] at h1
    exact h1.symm
  have hx_coord (k : Fin 3) (heq : halfTurnX_E3 n₀ = n₀) :
      halfTurnX (WithLp.ofLp n₀) k = n₀ k := congrArg (fun v : E3 => v k) heq
  have hxn_coord (k : Fin 3) (heq : halfTurnX_E3 n₀ = -n₀) :
      halfTurnX (WithLp.ofLp n₀) k = -(n₀ k) := congrArg (fun v : E3 => v k) heq
  have hz_coord (k : Fin 3) (heq : halfTurnZ_E3 n₀ = n₀) :
      halfTurnZ (WithLp.ofLp n₀) k = n₀ k := congrArg (fun v : E3 => v k) heq
  have hzn_coord (k : Fin 3) (heq : halfTurnZ_E3 n₀ = -n₀) :
      halfTurnZ (WithLp.ofLp n₀) k = -(n₀ k) := congrArg (fun v : E3 => v k) heq
  rcases hX with hXp | hXn
  · have h1 : n₀ 1 = 0 := by have := hx_coord 1 hXp; simp [halfTurnX] at this; linarith
    have h2 : n₀ 2 = 0 := by have := hx_coord 2 hXp; simp [halfTurnX] at this; linarith
    have h0sq : n₀ 0 ^ 2 = 1 := by rw [h1, h2] at hsq; linarith
    rcases sq_eq_one_iff.mp h0sq with h0 | h0
    · left; apply PiLp.ext; intro j; fin_cases j <;> simp [e1, h0, h1, h2]
    · right; left; apply PiLp.ext; intro j; fin_cases j <;> simp [e1, h0, h1, h2]
  · have h0 : n₀ 0 = 0 := by have := hxn_coord 0 hXn; simp [halfTurnX] at this; linarith
    rcases hZ with hZp | hZn
    · have h1 : n₀ 1 = 0 := by have := hz_coord 1 hZp; simp [halfTurnZ] at this; linarith
      have h2sq : n₀ 2 ^ 2 = 1 := by rw [h0, h1] at hsq; linarith
      rcases sq_eq_one_iff.mp h2sq with h2 | h2
      · right; right; right; right; left; apply PiLp.ext; intro j; fin_cases j <;> simp [e3, h0, h1, h2]
      · right; right; right; right; right; apply PiLp.ext; intro j; fin_cases j <;> simp [e3, h0, h1, h2]
    · have h2 : n₀ 2 = 0 := by have := hzn_coord 2 hZn; simp [halfTurnZ] at this; linarith
      have h1sq : n₀ 1 ^ 2 = 1 := by rw [h0, h2] at hsq; linarith
      rcases sq_eq_one_iff.mp h1sq with h1 | h1
      · right; right; left; apply PiLp.ext; intro j; fin_cases j <;> simp [e2, h0, h1, h2]
      · right; right; right; left; apply PiLp.ext; intro j; fin_cases j <;> simp [e2, h0, h1, h2]

/-- **Automatic singular axis (`x3Axis`) bypassing Meeks's regularity theorem**:
any `halfTurnZ_E3`-invariant singular set `S` meeting each horizontal plane `{x₂ = t}` in at most
one point is automatically contained in `x3Axis`. -/
theorem two_axis_singular_subset_x3Axis {S : Set E3}
    (hZ : ∀ x, halfTurnZ_E3 x ∈ S ↔ x ∈ S)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 2 = t → y 2 = t → x = y) :
    S ⊆ x3Axis := by
  intro x hx
  have hRx : halfTurnZ_E3 x ∈ S := (hZ x).mpr hx
  have hsame : halfTurnZ_E3 x = x := huniq (x 2) (halfTurnZ_E3 x) hRx x hx rfl rfl
  have h0 : x 0 = 0 := by
    have := congrArg (fun v : E3 => v 0) hsame
    change -x 0 = x 0 at this; linarith
  have h1 : x 1 = 0 := by
    have := congrArg (fun v : E3 => v 1) hsame
    change -x 1 = x 1 at this; linarith
  refine ⟨x 2, ?_⟩
  apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]

/-- If moreover `S` meets every horizontal plane `{x₂ = t}`, then `S = x3Axis` automatically. -/
theorem two_axis_singular_eq_x3Axis {S : Set E3}
    (hZ : ∀ x, halfTurnZ_E3 x ∈ S ↔ x ∈ S)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 2 = t → y 2 = t → x = y)
    (hsurj : ∀ t : ℝ, ∃ x ∈ S, x 2 = t) :
    S = x3Axis := by
  apply Subset.antisymm (two_axis_singular_subset_x3Axis hZ huniq)
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, hxS, hxt⟩ := hsurj t
  obtain ⟨u, hu⟩ := two_axis_singular_subset_x3Axis hZ huniq hxS
  have hut : u = t := by
    have := congrArg (fun v : E3 => v 2) hu
    simpa [hxt] using this
  rwa [← hut, hu]

/-- Symmetric automatic singular axis (`x1Axis`) for a `halfTurnX_E3`-invariant singular set
meeting each plane `{x₀ = t}` in at most one point. -/
theorem two_axis_singular_subset_x1Axis {S : Set E3}
    (hX : ∀ x, halfTurnX_E3 x ∈ S ↔ x ∈ S)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 0 = t → y 0 = t → x = y) :
    S ⊆ x1Axis := by
  intro x hx
  have hRx : halfTurnX_E3 x ∈ S := (hX x).mpr hx
  have hsame : halfTurnX_E3 x = x := huniq (x 0) (halfTurnX_E3 x) hRx x hx rfl rfl
  have h1 : x 1 = 0 := by
    have := congrArg (fun v : E3 => v 1) hsame
    change -x 1 = x 1 at this; linarith
  have h2 : x 2 = 0 := by
    have := congrArg (fun v : E3 => v 2) hsame
    change -x 2 = x 2 at this; linarith
  refine ⟨x 0, ?_⟩
  apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]

/-- If moreover `S` meets every plane `{x₀ = t}`, then `S = x1Axis` automatically. -/
theorem two_axis_singular_eq_x1Axis {S : Set E3}
    (hX : ∀ x, halfTurnX_E3 x ∈ S ↔ x ∈ S)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 0 = t → y 0 = t → x = y)
    (hsurj : ∀ t : ℝ, ∃ x ∈ S, x 0 = t) :
    S = x1Axis := by
  apply Subset.antisymm (two_axis_singular_subset_x1Axis hX huniq)
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, hxS, hxt⟩ := hsurj t
  obtain ⟨u, hu⟩ := two_axis_singular_subset_x1Axis hX huniq hxS
  have hut : u = t := by
    have := congrArg (fun v : E3 => v 0) hu
    simpa [hxt] using this
  rwa [← hut, hu]

/-- Symmetric containment `S ⊆ x2Axis` for a `halfTurnY_E3`-invariant singular set meeting each
plane `{x₁ = t}` in at most one point. -/
theorem two_axis_singular_subset_x2Axis {S : Set E3}
    (hY : ∀ x, halfTurnY_E3 x ∈ S ↔ x ∈ S)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 1 = t → y 1 = t → x = y) :
    S ⊆ x2Axis := by
  intro x hx
  have hRx : halfTurnY_E3 x ∈ S := (hY x).mpr hx
  have hsame : halfTurnY_E3 x = x := huniq (x 1) (halfTurnY_E3 x) hRx x hx rfl rfl
  have h0 : x 0 = 0 := by
    have := congrArg (fun v : E3 => v 0) hsame
    change -x 0 = x 0 at this; linarith
  have h2 : x 2 = 0 := by
    have := congrArg (fun v : E3 => v 2) hsame
    change -x 2 = x 2 at this; linarith
  refine ⟨x 1, ?_⟩
  apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h2]

/-! ### Part 5: Exact Axis Identification & Exclusion of `x2Axis` for Asymptotic Helicoids -/

/-- **Exact axis identification for any helicoid asymptotic to a normalized two-axis surface**:
if `s : PaperSurface` contains `x1Axis` and `x3Axis` and approaches a helicoid `H` with axis `Z`,
then `Z = x1Axis` or `Z = x3Axis`. In particular, `Z` can NEVER be `x2Axis` or any oblique or
shifted line. -/
theorem two_axis_asymptotic_helicoid_axis_eq_x1_or_x3 (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {H Z : Set E3} (hHZ : IsHelicoidWithAxis H Z) (hd : DistTendsToZero s.image H) :
    Z = x1Axis ∨ Z = x3Axis := by
  obtain ⟨U, p, hp, rfl, rfl⟩ := hHZ
  obtain ⟨F, hF⟩ := frame_of_isometry U
  let s' := s.transport F
  have hne : (U '' helicoidSurface p).Nonempty := (Set.range_nonempty (helicoidMap p)).image U
  have h1 := (approaches_of_dist s hne hd).affine_image F.linear.toContinuousLinearMap F.offset
  have himg : (fun x => F.offset + F.linear.toContinuousLinearMap x) '' range s.position =
      range s'.position := by
    rw [← range_comp]; rfl
  have hhel : (fun x => F.offset + F.linear.toContinuousLinearMap x) ''
      (coordinateToEuclidean ⁻¹' (U '' helicoidSurface p)) = range (axisRuledHelicoid I p⁻¹ 0) := by
    rw [← helicoid_preimage p hp]
    ext v
    constructor
    · rintro ⟨w, ⟨y, hy, hyw⟩, rfl⟩
      change coordinateToEuclidean (F.homeo w) ∈ helicoidSurface p
      rw [hF, ← hyw, U.symm_apply_apply]; exact hy
    · intro hv
      refine ⟨F.homeo.symm v, ?_, F.homeo.apply_symm_apply v⟩
      have e := hF (F.homeo.symm v)
      rw [F.homeo.apply_symm_apply] at e
      exact ⟨coordinateToEuclidean v, hv, by rw [e, U.apply_symm_apply]⟩
  rw [himg, hhel] at h1
  let V₁ : Fin 3 → ℝ := F.linear ![1, 0, 0]
  let V₃ : Fin 3 → ℝ := F.linear ![0, 0, 1]
  have hV₁_ne : V₁ ≠ 0 := by
    intro h0
    have := F.linear.injective (h0.trans F.linear.map_zero.symm)
    have := congrFun this 0; norm_num at this
  have hV₃_ne : V₃ ≠ 0 := by
    intro h0
    have := F.linear.injective (h0.trans F.linear.map_zero.symm)
    have := congrFun this 2; norm_num at this
  have horth : V₁ ⬝ᵥ V₃ = 0 := by
    rw [F.orthogonal]
    simp [dotProduct, Fin.sum_univ_three]
  have l₁ (t : ℝ) : F.offset + t • V₁ ∈ range s'.position := by
    obtain ⟨q, hq⟩ := horizontal t
    refine ⟨q, ?_⟩
    have ht : (![t, 0, 0] : Fin 3 → ℝ) = t • ![1, 0, 0] := by ext j; fin_cases j <;> simp
    change F.offset + F.linear (s.position q) = _
    rw [hq, ht, map_smul]
  have l₃ (t : ℝ) : F.offset + t • V₃ ∈ range s'.position := by
    obtain ⟨q, hq⟩ := vertical t
    refine ⟨q, ?_⟩
    have ht : (![0, 0, t] : Fin 3 → ℝ) = t • ![0, 0, 1] := by ext j; fin_cases j <;> simp
    change F.offset + F.linear (s.position q) = _
    rw [hq, ht, map_smul]
  have haxis_of_vertical (w : Fin 3 → ℝ) (hw_ne : F.linear w ≠ 0)
      (h0 : F.linear w 0 = 0) (h1' : F.linear w 1 = 0)
      (hl : ∀ t : ℝ, F.offset + t • F.linear w ∈ range s'.position) :
      U '' x3Axis = range (fun t : ℝ => coordinateToEuclidean (t • w)) := by
    have h2 : F.linear w 2 ≠ 0 := by
      intro hz; apply hw_ne; ext j; fin_cases j <;> simp [h0, h1', hz]
    have hall (z : ℝ) : (![F.offset 0, F.offset 1, z] : Fin 3 → ℝ) ∈ range s'.position := by
      convert hl ((z - F.offset 2) / F.linear w 2) using 1
      ext j; fin_cases j <;> simp [h0, h1', div_mul_cancel₀ _ h2]
    obtain ⟨ho0, ho1⟩ := vertical_line_in_helicoid_end_is_central (inv_ne_zero hp) h1
      (F.offset 0) (F.offset 1) hall
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨(z - F.offset 2) / F.linear w 2, ?_⟩
      apply U.symm.injective
      rw [U.symm_apply_apply, ← hF]
      change coordinateToEuclidean (F.offset + F.linear (((z - F.offset 2) / F.linear w 2) • w)) =
        coordinateToEuclidean ![0, 0, z]
      rw [map_smul]
      apply PiLp.ext; intro j
      fin_cases j <;> simp [ho0, ho1, h0, h1', div_mul_cancel₀ _ h2]
    · rintro ⟨t, rfl⟩
      refine ⟨coordinateToEuclidean ![0, 0, F.offset 2 + t * F.linear w 2], ⟨_, rfl⟩, ?_⟩
      apply U.symm.injective
      rw [U.symm_apply_apply, ← hF]
      change coordinateToEuclidean ![0, 0, F.offset 2 + t * F.linear w 2] =
        coordinateToEuclidean (F.offset + F.linear (t • w))
      rw [map_smul]
      apply PiLp.ext; intro j
      fin_cases j <;> simp [ho0, ho1, h0, h1']
  rcases line_approaching_helicoid_horizontal_or_vertical (inv_ne_zero hp) h1 F.offset V₁ l₁ with hz₁ | ⟨v0, v1⟩
  · rcases line_approaching_helicoid_horizontal_or_vertical (inv_ne_zero hp) h1 F.offset V₃ l₃ with hz₃ | ⟨w0, w1⟩
    · exfalso
      obtain ⟨c, n, hc, hn, hVc⟩ := horizontal_unit_direction V₁ hV₁_ne hz₁
      obtain ⟨d, m, hd, hm, hVd⟩ := horizontal_unit_direction V₃ hV₃_ne hz₃
      have lc (r : ℝ) : F.offset + r • ![c.re, c.im, 0] ∈ range s'.position := by
        convert l₁ (r / n) using 1; rw [hVc, smul_smul, div_mul_cancel₀ r hn.ne']
      have ld (r : ℝ) : F.offset + r • ![d.re, d.im, 0] ∈ range s'.position := by
        convert l₃ (r / m) using 1; rw [hVd, smul_smul, div_mul_cancel₀ r hm.ne']
      have t₁ := horizontal_line_tangent_to_ruling h1 F.offset c hc lc
      have t₂ := horizontal_line_tangent_to_ruling h1 F.offset d hd ld
      have hcd : c.re * d.re + c.im * d.im = 0 := by
        rw [hVc, hVd] at horth
        simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at horth
        have hnm : n * m ≠ 0 := mul_ne_zero hn.ne' hm.ne'
        have : n * m * (c.re * d.re + c.im * d.im) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hnm
      exact not_orthogonal_of_parallel c d hc hd (p⁻¹ * F.offset 2) t₁ t₂ hcd
    · right
      rw [haxis_of_vertical ![0, 0, 1] hV₃_ne w0 w1 l₃]
      ext x; simp only [x3Axis, mem_range]; constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨t, ?_⟩ <;>
        (apply PiLp.ext; intro j; fin_cases j <;> simp)
  · left
    rw [haxis_of_vertical ![1, 0, 0] hV₁_ne v0 v1 l₁]
    ext x; simp only [x1Axis, mem_range]; constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨t, ?_⟩ <;>
      (apply PiLp.ext; intro j; fin_cases j <;> simp)

/-- Immediate corollary: no helicoid asymptotic to a normalized two-axis `PaperSurface` can have
`x2Axis` as its axis. -/
theorem two_axis_asymptotic_helicoid_axis_not_x2Axis (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {H Z : Set E3} (hHZ : IsHelicoidWithAxis H Z) (hd : DistTendsToZero s.image H) :
    Z ≠ x2Axis := by
  intro heq
  rcases two_axis_asymptotic_helicoid_axis_eq_x1_or_x3 s horizontal vertical hHZ hd with h1 | h3
  · have hmem : e2 ∈ x1Axis := h1 ▸ heq ▸ ⟨1, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    have := congrArg (fun v : E3 => v 1) ht
    simp [e2] at this
  · have hmem : e2 ∈ x3Axis := h3 ▸ heq ▸ ⟨1, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    have := congrArg (fun v : E3 => v 1) ht
    simp [e2] at this

/-! ### Part 6: Two-Axis Component Action & Strict Harmonic Maximum Principle -/

/-- The vertical Schwarz half-turn `g` (`halfTurnZ`) ALSO swaps the two open disks of
`s.axisComplement`, while the composite normal half-turn `J = f ∘ g` (`halfTurnY`) preserves each
open disk separately. -/
theorem paper_axis_component_halfTurn_actions (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position) :
    ∃ (p q : s.carrier) (f g : s.carrier ≃ₜ s.carrier),
      p ∈ s.axisComplement ∧ q ∈ s.axisComplement ∧
      Disjoint (connectedComponentIn s.axisComplement p) (connectedComponentIn s.axisComplement q) ∧
      s.axisComplement = connectedComponentIn s.axisComplement p ∪ connectedComponentIn s.axisComplement q ∧
      Nonempty (connectedComponentIn s.axisComplement p ≃ₜ complexUnitDisk) ∧
      Nonempty (connectedComponentIn s.axisComplement q ≃ₜ complexUnitDisk) ∧
      Involutive f ∧ Involutive g ∧
      (∀ x, s.position (f x) = halfTurnX (s.position x)) ∧
      (∀ x, s.position (g x) = halfTurnZ (s.position x)) ∧
      (∀ x ∈ s.axisComplement, f x ∉ connectedComponentIn s.axisComplement x) ∧
      (∀ x ∈ s.axisComplement, g x ∉ connectedComponentIn s.axisComplement x) ∧
      (∀ x ∈ s.axisComplement, f (g x) ∈ connectedComponentIn s.axisComplement x) := by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨S, man, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier := S
  let _ : IsManifold 𝓘(ℂ, ℂ) ω s.carrier := man
  obtain ⟨f, hf_anti, hfi, hfmove⟩ := horizontal_schwarz_on_original_surface s.closedEmbedding charts horizontal
  obtain ⟨g, hg_anti, hgi, hgmove⟩ := vertical_schwarz_on_original_surface s.closedEmbedding charts vertical
  obtain ⟨p, q, hp, hq, hdisj, hcover, hdiskP, hdiskQ⟩ :=
    paper_axis_complement_exactly_two_disks s horizontal vertical
  have keeps_f (x : s.carrier) : f x ∈ s.axisComplement ↔ x ∈ s.axisComplement := by
    simp [PaperSurface.axisComplement, hfmove, halfTurnX]
  have keeps_g (x : s.carrier) : g x ∈ s.axisComplement ↔ x ∈ s.axisComplement := by
    simp [PaperSurface.axisComplement, hgmove, halfTurnZ]
  have himg_f : f '' s.axisComplement = s.axisComplement := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (keeps_f y).mpr hy
    · intro hx; exact ⟨f x, (keeps_f x).mpr hx, hfi x⟩
  have himg_g : g '' s.axisComplement = s.axisComplement := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (keeps_g y).mpr hy
    · intro hx; exact ⟨g x, (keeps_g x).mpr hx, hgi x⟩
  have hchanges_f : ∀ x ∈ s.axisComplement, f x ∉ connectedComponentIn s.axisComplement x := by
    intro x hx hsame
    let U : Opens s.carrier := ⟨connectedComponentIn s.axisComplement x,
      s.axisComplement_isOpen.connectedComponentIn⟩
    have heq : connectedComponentIn s.axisComplement x = connectedComponentIn s.axisComplement (f x) :=
      connectedComponentIn_eq hsame
    have hkeep : ∀ y ∈ (U : Set s.carrier), f y ∈ (U : Set s.carrier) := by
      intro y hy
      have h := mem_image_of_mem f hy
      change f y ∈ f '' connectedComponentIn s.axisComplement x at h
      rw [invariant_homeomorph_image_component f s.axisComplement himg_f x hx, ← heq] at h
      exact h
    obtain ⟨T⟩ := paper_two_axis_component_open_disk s horizontal vertical x hx
    have htop : Nonempty (U ≃ₜ ℂ) := ⟨T.trans (Homeomorph.unitBall (E := ℂ)).symm⟩
    obtain ⟨y, hy, hfix⟩ := antiholomorphic_open_plane_involution_fixed_point f hfi hf_anti U hkeep htop
    have hout : y ∈ s.axisComplement := connectedComponentIn_subset _ _ hy
    have he := (hfmove y).symm.trans (congrArg s.position hfix)
    have e1 := congrFun he 1; have e2 := congrFun he 2
    change -s.position y 1 = s.position y 1 at e1
    change -s.position y 2 = s.position y 2 at e2
    simp [PaperSurface.axisComplement, show s.position y 1 = 0 by linarith,
      show s.position y 2 = 0 by linarith] at hout
  have hchanges_g : ∀ x ∈ s.axisComplement, g x ∉ connectedComponentIn s.axisComplement x := by
    intro x hx hsame
    let U : Opens s.carrier := ⟨connectedComponentIn s.axisComplement x,
      s.axisComplement_isOpen.connectedComponentIn⟩
    have heq : connectedComponentIn s.axisComplement x = connectedComponentIn s.axisComplement (g x) :=
      connectedComponentIn_eq hsame
    have hkeep : ∀ y ∈ (U : Set s.carrier), g y ∈ (U : Set s.carrier) := by
      intro y hy
      have h := mem_image_of_mem g hy
      change g y ∈ g '' connectedComponentIn s.axisComplement x at h
      rw [invariant_homeomorph_image_component g s.axisComplement himg_g x hx, ← heq] at h
      exact h
    obtain ⟨T⟩ := paper_two_axis_component_open_disk s horizontal vertical x hx
    have htop : Nonempty (U ≃ₜ ℂ) := ⟨T.trans (Homeomorph.unitBall (E := ℂ)).symm⟩
    obtain ⟨y, hy, hfix⟩ := antiholomorphic_open_plane_involution_fixed_point g hgi hg_anti U hkeep htop
    have hout : y ∈ s.axisComplement := connectedComponentIn_subset _ _ hy
    have he := (hgmove y).symm.trans (congrArg s.position hfix)
    have e0 := congrFun he 0; have e1 := congrFun he 1
    change -s.position y 0 = s.position y 0 at e0
    change -s.position y 1 = s.position y 1 at e1
    simp [PaperSurface.axisComplement, show s.position y 0 = 0 by linarith,
      show s.position y 1 = 0 by linarith] at hout
  have hkeeps_fg : ∀ x ∈ s.axisComplement, f (g x) ∈ connectedComponentIn s.axisComplement x := by
    intro x hx
    have hgx : g x ∈ s.axisComplement := (keeps_g x).mpr hx
    have hfgx : f (g x) ∈ s.axisComplement := (keeps_f (g x)).mpr hgx
    have hmem_x : x ∈ connectedComponentIn s.axisComplement p ∪ connectedComponentIn s.axisComplement q :=
      hcover ▸ hx
    have hmem_gx : g x ∈ connectedComponentIn s.axisComplement p ∪ connectedComponentIn s.axisComplement q :=
      hcover ▸ hgx
    have hmem_fgx : f (g x) ∈ connectedComponentIn s.axisComplement p ∪ connectedComponentIn s.axisComplement q :=
      hcover ▸ hfgx
    rcases hmem_x with hxP | hxQ
    · have hcx : connectedComponentIn s.axisComplement x = connectedComponentIn s.axisComplement p :=
        (connectedComponentIn_eq hxP).symm
      rw [hcx]
      have hgxQ : g x ∈ connectedComponentIn s.axisComplement q := by
        rcases hmem_gx with hgxP | hgxQ
        · exact absurd (hcx.symm ▸ hgxP) (hchanges_g x hx)
        · exact hgxQ
      have hcgx : connectedComponentIn s.axisComplement (g x) = connectedComponentIn s.axisComplement q :=
        (connectedComponentIn_eq hgxQ).symm
      rcases hmem_fgx with hfgP | hfgQ
      · exact hfgP
      · exact absurd (hcgx.symm ▸ hfgQ) (hchanges_f (g x) hgx)
    · have hcx : connectedComponentIn s.axisComplement x = connectedComponentIn s.axisComplement q :=
        (connectedComponentIn_eq hxQ).symm
      rw [hcx]
      have hgxP : g x ∈ connectedComponentIn s.axisComplement p := by
        rcases hmem_gx with hgxP | hgxQ
        · exact hgxP
        · exact absurd (hcx.symm ▸ hgxQ) (hchanges_g x hx)
      have hcgx : connectedComponentIn s.axisComplement (g x) = connectedComponentIn s.axisComplement p :=
        (connectedComponentIn_eq hgxP).symm
      rcases hmem_fgx with hfgP | hfgQ
      · exact absurd (hcgx.symm ▸ hfgP) (hchanges_f (g x) hgx)
      · exact hfgQ
  exact ⟨p, q, f, g, hp, hq, hdisj, hcover, hdiskP, hdiskQ, hfi, hgi, hfmove, hgmove,
    hchanges_f, hchanges_g, hkeeps_fg⟩

private theorem coord_plane_parametrization (j : Fin 3) (c : ℝ) :
    ∃ (T : ℂ →L[ℝ] (Fin 3 → ℝ)) (o : Fin 3 → ℝ), Function.Injective T ∧
      ∀ v : Fin 3 → ℝ, v j = c → v ∈ range (fun z => o + T z) := by
  fin_cases j
  · let Tlin : ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun z => ![0, z.re, z.im]
        map_add' := fun z w => by ext k; fin_cases k <;> simp
        map_smul' := fun r z => by ext k; fin_cases k <;> simp }
    refine ⟨Tlin.toContinuousLinearMap, ![c, 0, 0], ?_, ?_⟩
    · intro z w h; exact Complex.ext (congrFun h 1) (congrFun h 2)
    · intro v hv
      have hv0 : v 0 = c := hv
      refine ⟨⟨v 1, v 2⟩, ?_⟩; ext k; fin_cases k <;> simp [Tlin, hv0]
  · let Tlin : ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun z => ![z.re, 0, z.im]
        map_add' := fun z w => by ext k; fin_cases k <;> simp
        map_smul' := fun r z => by ext k; fin_cases k <;> simp }
    refine ⟨Tlin.toContinuousLinearMap, ![0, c, 0], ?_, ?_⟩
    · intro z w h; exact Complex.ext (congrFun h 0) (congrFun h 2)
    · intro v hv
      have hv1 : v 1 = c := hv
      refine ⟨⟨v 0, v 2⟩, ?_⟩; ext k; fin_cases k <;> simp [Tlin, hv1]
  · let Tlin : ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun z => ![z.re, z.im, 0]
        map_add' := fun z w => by ext k; fin_cases k <;> simp
        map_smul' := fun r z => by ext k; fin_cases k <;> simp }
    refine ⟨Tlin.toContinuousLinearMap, ![0, 0, c], ?_, ?_⟩
    · intro z w h; exact Complex.ext (congrFun h 0) (congrFun h 1)
    · intro v hv
      have hv2 : v 2 = c := hv
      refine ⟨⟨v 0, v 1⟩, ?_⟩; ext k; fin_cases k <;> simp [Tlin, hv2]

/-- **Strict harmonic maximum principle on every raw `PaperSurface`**: no coordinate function
`p ↦ s.position p j` (`j : Fin 3`, in particular height `j = 2`) attains a local maximum anywhere
on `s.carrier`. -/
theorem paper_coordinate_no_local_max (s : PaperSurface) (j : Fin 3) (p₀ : s.carrier) :
    ¬ IsLocalMax (fun p => s.position p j) p₀ := by
  intro hmax
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, man, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier := S
  let _ : IsManifold 𝓘(ℂ, ℂ) ω s.carrier := man
  let f : s.carrier → ℝ := fun p => s.position p j
  let c : ℝ := f p₀
  let A : Set s.carrier := {p | ∀ᶠ q in 𝓝 p, f q = c}
  have hp₀_A : p₀ ∈ A := by
    let e := chartAt ℂ p₀
    have he_mem : p₀ ∈ e.source := mem_chart_source ℂ p₀
    have he_tgt : e p₀ ∈ e.target := e.map_source he_mem
    have hharm : HarmonicAt (fun z => s.position (e.symm z) j) (e p₀) :=
      (charts e (chart_mem_atlas ℂ p₀) (e p₀) he_tgt).1 j
    have hmax_e : IsLocalMax (fun z => s.position (e.symm z) j) (e p₀) := by
      have htend : Tendsto e.symm (𝓝 (e p₀)) (𝓝 p₀) := by
        simpa only [e.left_inv he_mem] using (e.continuousAt_symm he_tgt).tendsto
      filter_upwards [htend.eventually hmax] with z hz
      change s.position (e.symm z) j ≤ s.position p₀ j at hz
      simpa only [e.left_inv he_mem] using hz
    have hconst := harmonic_eventually_constant_at_local_max hharm hmax_e
    have hleft : e.symm (e p₀) = p₀ := e.left_inv he_mem
    filter_upwards [(e.continuousAt he_mem).tendsto.eventually hconst,
      e.open_source.mem_nhds he_mem] with q hq hqs
    rw [e.left_inv hqs, hleft] at hq
    exact hq
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [eventually_eventually_nhds.mpr hp] with q hq
    exact hq
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    let e := chartAt ℂ p
    have he_mem : p ∈ e.source := mem_chart_source ℂ p
    have he_tgt : e p ∈ e.target := e.map_source he_mem
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) he_tgt
    have han : AnalyticOnNhd ℝ (fun z => s.position (e.symm z) j) (ball (e p) r) :=
      fun z hz => _root_.HarmonicAt.analyticAt ((charts e (chart_mem_atlas ℂ p) z (hball hz)).1 j)
    have hU_nhds : e ⁻¹' ball (e p) r ∩ e.source ∈ 𝓝 p :=
      inter_mem ((e.continuousAt he_mem).preimage_mem_nhds (ball_mem_nhds _ hr))
        (e.open_source.mem_nhds he_mem)
    obtain ⟨q, ⟨hq_ball, hq_src⟩, hq_A⟩ := mem_closure_iff_nhds.mp hp _ hU_nhds
    have hgerm : (fun z => s.position (e.symm z) j) =ᶠ[𝓝 (e q)] (fun _ => c) := by
      have hqt : e q ∈ e.target := e.map_source hq_src
      have htend : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
        simpa only [e.left_inv hq_src] using (e.continuousAt_symm hqt).tendsto
      exact htend.eventually hq_A
    have heq_on := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (e p) r).isPreconnected hq_ball hgerm
    filter_upwards [hU_nhds] with x ⟨hx_ball, hx_src⟩
    have h1 := heq_on hx_ball
    change s.position (e.symm (e x)) j = c at h1
    rwa [e.left_inv hx_src] at h1
  have hA_univ : A = univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨p₀, hp₀_A⟩
  obtain ⟨T, o, hTinj, hTrange⟩ := coord_plane_parametrization j c
  apply s.not_contained_in_parametric_plane T hTinj o
  rintro _ ⟨p, rfl⟩
  have hpA : p ∈ A := hA_univ ▸ mem_univ p
  exact hTrange (s.position p) hpA.self_of_nhds

/-- Dual strict harmonic minimum principle: no coordinate function `p ↦ s.position p j` attains a
local minimum anywhere on `s.carrier`. -/
theorem paper_coordinate_no_local_min (s : PaperSurface) (j : Fin 3) (p₀ : s.carrier) :
    ¬ IsLocalMin (fun p => s.position p j) p₀ := by
  intro hmin
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, man, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier := S
  let _ : IsManifold 𝓘(ℂ, ℂ) ω s.carrier := man
  let e := chartAt ℂ p₀
  have he_mem : p₀ ∈ e.source := mem_chart_source ℂ p₀
  have he_tgt : e p₀ ∈ e.target := e.map_source he_mem
  have hharm : HarmonicAt (fun z => -(s.position (e.symm z) j)) (e p₀) :=
    ((charts e (chart_mem_atlas ℂ p₀) (e p₀) he_tgt).1 j).neg
  have hmax_e : IsLocalMax (fun z => -(s.position (e.symm z) j)) (e p₀) := by
    have htend : Tendsto e.symm (𝓝 (e p₀)) (𝓝 p₀) := by
      simpa only [e.left_inv he_mem] using (e.continuousAt_symm he_tgt).tendsto
    filter_upwards [htend.eventually hmin] with z hz
    change s.position p₀ j ≤ s.position (e.symm z) j at hz
    simpa only [e.left_inv he_mem] using neg_le_neg hz
  have hconst := harmonic_eventually_constant_at_local_max hharm hmax_e
  have hlocal_max : IsLocalMax (fun p => s.position p j) p₀ := by
    filter_upwards [(e.continuousAt he_mem).tendsto.eventually hconst,
      e.open_source.mem_nhds he_mem] with q hq hqs
    rw [e.left_inv hqs, e.left_inv he_mem] at hq
    exact (neg_injective hq).le
  exact paper_coordinate_no_local_max s j p₀ hlocal_max

/-- **Strict frontier extremum principle**: on every nonempty open subset `U ⊆ s.carrier` with
compact closure, every interior point `p ∈ U` has strictly larger AND strictly smaller coordinate
values on `frontier U` (for every coordinate `j : Fin 3`, in particular height `j = 2`). -/
theorem paper_coordinate_strict_frontier_extremum (s : PaperSurface) (j : Fin 3)
    {U : Set s.carrier} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    {p : s.carrier} (hp : p ∈ U) :
    (∃ q ∈ frontier U, s.position p j < s.position q j) ∧
    (∃ q ∈ frontier U, s.position q j < s.position p j) := by
  have hcont : Continuous (fun x : s.carrier => s.position x j) :=
    (continuous_apply j).comp s.closedEmbedding.continuous
  have hne : (closure U).Nonempty := ⟨p, subset_closure hp⟩
  obtain ⟨qmax, hqmax_cl, hqmax⟩ := hU_comp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨qmin, hqmin_cl, hqmin⟩ := hU_comp.exists_isMinOn hne hcont.continuousOn
  have hqmax_not_U : qmax ∉ U := by
    intro hqU
    apply paper_coordinate_no_local_max s j qmax
    filter_upwards [hU_open.mem_nhds hqU] with x hx
    exact hqmax (subset_closure hx)
  have hqmin_not_U : qmin ∉ U := by
    intro hqU
    apply paper_coordinate_no_local_min s j qmin
    filter_upwards [hU_open.mem_nhds hqU] with x hx
    exact hqmin (subset_closure hx)
  have hp_lt_max : s.position p j < s.position qmax j := by
    by_contra hle
    have heq : s.position p j = s.position qmax j :=
      le_antisymm (hqmax (subset_closure hp)) (not_lt.mp hle)
    apply paper_coordinate_no_local_max s j p
    filter_upwards [hU_open.mem_nhds hp] with x hx
    rw [heq]; exact hqmax (subset_closure hx)
  have hmin_lt_p : s.position qmin j < s.position p j := by
    by_contra hle
    have heq : s.position qmin j = s.position p j :=
      le_antisymm (hqmin (subset_closure hp)) (not_lt.mp hle)
    apply paper_coordinate_no_local_min s j p
    filter_upwards [hU_open.mem_nhds hp] with x hx
    rw [← heq]; exact hqmin (subset_closure hx)
  exact ⟨⟨qmax, ⟨hqmax_cl, by rwa [hU_open.interior_eq]⟩, hp_lt_max⟩,
         ⟨qmin, ⟨hqmin_cl, by rwa [hU_open.interior_eq]⟩, hmin_lt_p⟩⟩

/-- **No closed coordinate level loop bounding a relatively compact domain**: for any `PaperSurface`
(in particular on either open disk `D₁` or `D₂` of a two-axis surface), no nonempty open subset
`U ⊆ s.carrier` with compact closure can have `frontier U` contained in a single coordinate plane
`{q | s.position q j = c}` (such as `{x₃ = c}`). -/
theorem paper_no_closed_coordinate_level_domain (s : PaperSurface) (j : Fin 3) (c : ℝ)
    {U : Set s.carrier} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    (hU_ne : U.Nonempty) (hbd : ∀ q ∈ frontier U, s.position q j = c) : False := by
  obtain ⟨p, hp⟩ := hU_ne
  obtain ⟨⟨qmax, hqmax_f, hlt1⟩, ⟨qmin, hqmin_f, hlt2⟩⟩ :=
    paper_coordinate_strict_frontier_extremum s j hU_open hU_comp hp
  rw [hbd qmax hqmax_f] at hlt1
  rw [hbd qmin hqmin_f] at hlt2
  linarith

end TwoAxisHelicoid.Paper
