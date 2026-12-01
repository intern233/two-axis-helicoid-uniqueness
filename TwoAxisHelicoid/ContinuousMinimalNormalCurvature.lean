import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.OriginalRegularChartNormals

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A continuous actual unit normal agrees near each point with one
sign of the normal computed in any regular chart. -/
theorem continuous_surface_unit_normal_chart_germ {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {e : OpenPartialHomeomorph M ℂ} (re : RegularImmersionChart Y e)
    {z : ℂ} (inside : z ∈ e.target) :
    (N ∘ e.symm =ᶠ[𝓝 z] euclideanUnitChartNormal (Y ∘ e.symm)) ∨
      (N ∘ e.symm =ᶠ[𝓝 z] fun w => -euclideanUnitChartNormal (Y ∘ e.symm) w) := by
  let n := euclideanUnitChartNormal (Y ∘ e.symm)
  have cn : ContDiffAt ℝ 1 n z :=
    euclideanUnitChartNormal_contDiffAt ((re z inside).1.of_le (by norm_num)) (re z inside).2
  have nonzero : n z ≠ 0 := by
    intro eq
    have one := euclideanUnitChartNormal_unit (re z inside).2
    change ‖n z‖ = 1 at one
    simp [eq] at one
  apply continuous_sign_choice_germ (continuous.continuousAt.comp (e.symm.continuousAt inside))
    cn.continuousAt nonzero
  filter_upwards [e.open_target.mem_nhds inside] with w hw
  let D := coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) w)
  have plane : chartEuclideanTangent Y e w = chartEuclideanTangent Y
      (chartAt ℂ (e.symm w)) ((chartAt ℂ (e.symm w)) (e.symm w)) := by
    simpa only [e.right_inv hw] using chartEuclideanTangent_eq re (regular (e.symm w))
      (e.map_target hw) (mem_chart_source ℂ (e.symm w))
  have orth (v : ℂ) : ⟪D v, N (e.symm w)⟫ = 0 := by
    have tangent : D v ∈ chartEuclideanTangent Y e w := ⟨v, rfl⟩
    rw [plane] at tangent
    obtain ⟨a, equal⟩ := tangent
    rw [← equal]
    exact perpendicular (e.symm w) a
  exact regular_plane_unit_normal_choices
    (surfaceCartesianEquiv.symm.injective.comp (re w hw).2)
    (euclideanUnitChartNormal_unit (re w hw).2) (unit (e.symm w))
    (fun v => (chartEuclideanTangent_iff_unitNormal (re w hw).2 (D v)).mp ⟨v, rfl⟩) orth

/-- The derivative of either continuous unit normal measures exactly
the actual principal-curvature scale of a minimal surface. -/
theorem continuous_minimal_normal_derivative_length {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (q : M) :
    ContDiffAt ℝ 1 (N ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) ∧
      ∀ v : ℂ, ‖fderiv ℝ (N ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v‖ =
        surfaceCurvatureScale Y q * ‖coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)‖ := by
  let e := chartAt ℂ q
  let z := e q
  have inside : z ∈ e.target := e.map_source (mem_chart_source ℂ q)
  have smooth := euclideanUnitChartNormal_contDiffAt ((regular q z inside).1.of_le (by norm_num))
    (regular q z inside).2
  have length := regular_minimal_chart_normal_derivative_length (regular q) inside (minimal q)
  rcases continuous_surface_unit_normal_chart_germ regular continuous unit perpendicular (regular q) inside with pos | neg
  · refine ⟨smooth.congr_of_eventuallyEq pos, ?_⟩
    intro v
    rw [pos.fderiv_eq]
    exact length v
  · refine ⟨smooth.neg.congr_of_eventuallyEq neg, ?_⟩
    intro v
    rw [neg.fderiv_eq, (smooth.differentiableAt_one.hasFDerivAt.fun_neg).fderiv]
    simpa only [neg_apply, norm_neg, surfaceCurvatureScale, z, e] using length v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_surface_unit_normal_chart_germ
#print axioms TwoAxisHelicoid.continuous_minimal_normal_derivative_length
