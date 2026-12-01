import TwoAxisHelicoid.UniformTangentGraphControl
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
  (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)

/-- The constructed patches all have the same fixed Euclidean parameter plane. -/
noncomputable def complexParameter : ℂ → M :=
  g.parameter ∘ normalReferencePlaneCoordinates unit

noncomputable def complexPosition : ℂ → SurfaceEuclideanSpace :=
  (coordinateToEuclidean ∘ Y) ∘ g.complexParameter unit

theorem complexParameter_zero : g.complexParameter unit 0 = p := by
  simp only [complexParameter, Function.comp_apply, map_zero, g.center]

theorem complexPosition_zero : g.complexPosition unit 0 = coordinateToEuclidean (Y p) := by
  simp only [complexPosition, Function.comp_apply, g.complexParameter_zero]

theorem complexPosition_smooth {z : ℂ} (hz : z ∈ ball 0 r) :
    ContDiffAt ℝ ∞ (g.complexPosition unit) z := by
  exact (g.smooth _ ((normalReferencePlaneCoordinates_ball unit).mpr hz)).comp z
    (normalReferencePlaneCoordinates unit).toContinuousLinearEquiv.contDiff.contDiffAt

theorem complexPosition_fderiv (z : ℂ) :
    fderiv ℝ (g.complexPosition unit) z =
      (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter)
        (normalReferencePlaneCoordinates unit z)).comp
          (normalReferencePlaneCoordinates unit).toContinuousLinearEquiv.toContinuousLinearMap := by
  exact (normalReferencePlaneCoordinates unit).toContinuousLinearEquiv.comp_right_fderiv
    (f := (coordinateToEuclidean ∘ Y) ∘ g.parameter) (x := z)

theorem complexPosition_speed {z : ℂ} (hz : z ∈ ball 0 r) (v : ℂ) :
    ‖fderiv ℝ (g.complexPosition unit) z v‖ ≤ 2*‖v‖ := by
  rw [g.complexPosition_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
    g.speed _ ((normalReferencePlaneCoordinates_ball unit).mpr hz)
      (normalReferencePlaneCoordinates unit v)

theorem complexPosition_speed_lower {z : ℂ} (hz : z ∈ ball 0 r) (v : ℂ) :
    ‖v‖ ≤ ‖fderiv ℝ (g.complexPosition unit) z v‖ := by
  rw [g.complexPosition_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
    g.speed_lower ((normalReferencePlaneCoordinates_ball unit).mpr hz)
      (normalReferencePlaneCoordinates unit v)

theorem complexPosition_variation {z w : ℂ} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    ‖g.complexPosition unit w-g.complexPosition unit z‖ ≤ 2*‖w-z‖ := by
  have h := g.spatial_variation ((normalReferencePlaneCoordinates_ball unit).mpr hz)
    ((normalReferencePlaneCoordinates_ball unit).mpr hw)
  simpa only [complexPosition, complexParameter, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map] using h

theorem complexPosition_derivative_variation (Bp : 0 ≤ B) {z w : ℂ}
    (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    ‖fderiv ℝ (g.complexPosition unit) w-fderiv ℝ (g.complexPosition unit) z‖ ≤
      8*B*‖w-z‖ := by
  let e := normalReferencePlaneCoordinates unit
  have h := g.derivative_variation Bp ((normalReferencePlaneCoordinates_ball unit).mpr hz)
    ((normalReferencePlaneCoordinates_ball unit).mpr hw)
  have distance : ‖e w-e z‖ = ‖w-z‖ := by rw [← e.map_sub, e.norm_map]
  change _ ≤ 8*B*‖e w-e z‖ at h
  rw [distance] at h
  rw [g.complexPosition_fderiv, g.complexPosition_fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) (e w) -
    fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) (e z)) (e v)‖ ≤ _
  exact ((fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) (e w) -
    fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) (e z)).le_opNorm (e v)).trans
      (by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right h (norm_nonneg v))

end UniformTangentGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.UniformTangentGraph.complexPosition_smooth
#print axioms TwoAxisHelicoid.UniformTangentGraph.complexPosition_speed_lower
#print axioms TwoAxisHelicoid.UniformTangentGraph.complexPosition_derivative_variation
