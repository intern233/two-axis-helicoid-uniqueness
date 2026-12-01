import TwoAxisHelicoid.ReferencePlaneMinimalGraph
import TwoAxisHelicoid.QuantitativeProjectedImmersionSection
import TwoAxisHelicoid.UniformTangentGraphComplex

/-!
# A nearly parallel curvature-scale sheet is a graph over the reference plane

For a `UniformTangentGraph` `g` whose center normal is close to `±V`, the
parametrization `complexPosition` satisfies the slope condition of
`quantitative_projected_immersion_section` over `V⊥`: its differential is
orthogonal to the normal field along the graph
(`UniformTangentGraph.complexPosition_tangent`), and the normal field stays
within `1/4` of `σ N p` on the graph. Hence the sheet is a graph over a disk of
`V⊥` (`uniformTangentGraph_section_over_plane`).

`UniformTangentGraph.slope_bound` bounds the slope over `V⊥` of any smooth
reparametrization of the sheet: `|⟨d(X ∘ h) d, V⟩| ≤ ‖d(X ∘ h) d‖ ‖V - σ N‖`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}

/-- The complex parametrization of the sheet is tangent to the normal field. -/
theorem complexPosition_tangent (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {z : ℂ} (hz : z ∈ ball 0 r) (v : ℂ) :
    ⟪fderiv ℝ (g.complexPosition unit) z v, N (g.complexParameter unit z)⟫ = 0 := by
  rw [g.complexPosition_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact g.tangent embedded regular perpendicular
    ((normalReferencePlaneCoordinates_ball unit).mpr hz) _

/-- Tangency of every smooth reparametrization of the sheet. -/
theorem reparametrization_tangent (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℂ} {w : E}
    (hh : DifferentiableAt ℝ h w) (hw : h w ∈ ball 0 r) (d : E) :
    ⟪fderiv ℝ (g.complexPosition unit ∘ h) w d, N (g.complexParameter unit (h w))⟫ = 0 := by
  have hX := ((g.complexPosition_smooth unit hw).differentiableAt (by simp)).hasFDerivAt
  rw [(hX.comp w hh.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  exact g.complexPosition_tangent unit embedded regular perpendicular hw _

/-- Slope of a reparametrized sheet over `V⊥`. -/
theorem slope_bound (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℂ} {w : E}
    (hh : DifferentiableAt ℝ h w) (hw : h w ∈ ball 0 r) (d : E)
    (V : SurfaceEuclideanSpace) (σ : ℝ) :
    |⟪fderiv ℝ (g.complexPosition unit ∘ h) w d, V⟫| ≤
      ‖fderiv ℝ (g.complexPosition unit ∘ h) w d‖ * ‖V - σ • N (g.complexParameter unit (h w))‖ := by
  have tan := g.reparametrization_tangent unit embedded regular perpendicular hh hw d
  have split : ⟪fderiv ℝ (g.complexPosition unit ∘ h) w d, V⟫ =
      ⟪fderiv ℝ (g.complexPosition unit ∘ h) w d, V - σ • N (g.complexParameter unit (h w))⟫ := by
    rw [inner_sub_right, inner_smul_right, tan, mul_zero, sub_zero]
  rw [split]
  exact abs_real_inner_le_norm _ _

/-- Distance of the normal field from `σ N p` along the sheet. -/
theorem normal_near (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1) (Bp : 0 ≤ B)
    {V : SurfaceEuclideanSpace} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : z ∈ ball 0 r) :
    ‖V - σ • N (g.complexParameter unit z)‖ ≤ ‖V - σ • N p‖ + 4 * B * r := by
  have hn := g.normal_change _ ((normalReferencePlaneCoordinates_ball unit).mpr hz)
  have hnorm : ‖normalReferencePlaneCoordinates unit z‖ < r := by
    have := (normalReferencePlaneCoordinates_ball unit (r := r)).mpr hz
    simpa using this
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with h | h <;> simp [h]
  have e : V - σ • N (g.complexParameter unit z) =
      (V - σ • N p) + σ • (N p - N (g.complexParameter unit z)) := by
    rw [smul_sub]; abel
  rw [e]
  have t := norm_add_le (V - σ • N p) (σ • (N p - N (g.complexParameter unit z)))
  rw [norm_smul, hσ1, one_mul, norm_sub_rev (N p)] at t
  have hn' : ‖N (g.complexParameter unit z) - N p‖ ≤ 4 * B * r := by
    have h1 : ‖N (g.parameter (normalReferencePlaneCoordinates unit z)) - N p‖ ≤
        4 * B * ‖normalReferencePlaneCoordinates unit z‖ := hn
    calc ‖N (g.complexParameter unit z) - N p‖ ≤
        4 * B * ‖normalReferencePlaneCoordinates unit z‖ := h1
      _ ≤ 4 * B * r := mul_le_mul_of_nonneg_left hnorm.le (by positivity)
  linarith

end UniformTangentGraph

/-- **A nearly parallel sheet is a graph over the reference plane.** -/
theorem uniformTangentGraph_section_over_plane {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
    (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1) (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (Bp : 0 ≤ B) {V : SurfaceEuclideanSpace} (unitV : ‖V‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (near : ‖V - σ • N p‖ ≤ 1 / 4) (small : 4 * B * r ≤ 1 / 4) {r' : ℝ} (hr' : 0 < r')
    (room : 2 * r' < r / 2) :
    ∃ s : normalReferencePlane V → ℂ, s 0 = 0 ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) r',
        s u ∈ ball (0 : ℂ) (r / 2) ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (g.complexPosition unit (s u) - g.complexPosition unit 0) = u ∧
        ContDiffAt ℝ ∞ s u ∧ ContDiffAt ℝ ∞ (g.complexPosition unit ∘ s) u ∧
        ∀ v, ‖fderiv ℝ (g.complexPosition unit ∘ s) u v‖ ≤ 2 * ‖v‖ := by
  have hr : 0 < r := by linarith
  refine quantitative_projected_immersion_section unitV hr zero_le_one hr' (by linarith)
    (fun z hz => (g.complexPosition_smooth unit hz).contDiffWithinAt)
    (fun z hz v => by rw [one_mul]; exact g.complexPosition_speed_lower unit hz v) ?_
  intro z hz v
  have hslope := g.slope_bound unit embedded regular perpendicular
    (h := id) differentiableAt_id (by simpa using hz) v V σ
  simp only [Function.comp_id, id] at hslope
  have hnear := g.normal_near unit Bp hσ (V := V) hz
  have hn : ‖V - σ • N (g.complexParameter unit z)‖ ≤ 1 / 2 := by linarith
  calc |⟪fderiv ℝ (g.complexPosition unit) z v, V⟫|
      ≤ ‖fderiv ℝ (g.complexPosition unit) z v‖ * ‖V - σ • N (g.complexParameter unit z)‖ := hslope
    _ ≤ ‖fderiv ℝ (g.complexPosition unit) z v‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖fderiv ℝ (g.complexPosition unit) z v‖ / 2 := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniformTangentGraph_section_over_plane
