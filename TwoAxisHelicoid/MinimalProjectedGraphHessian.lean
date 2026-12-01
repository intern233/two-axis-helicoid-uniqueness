import TwoAxisHelicoid.ProjectedSurfaceSecondDerivative
import TwoAxisHelicoid.MinimalNormalParameterDerivative

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- In a genuine projected graph of the original minimal surface, a
curvature bound and a spatial speed bound control the actual Hessian.
No normal derivative bound is assumed: it is derived from curvature. -/
theorem minimal_projected_graph_hessian_bound {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {n₀ c : SurfaceEuclideanSpace} (unit₀ : ‖n₀‖ = 1)
    {s : normalReferencePlane n₀ → M} {u : normalReferencePlane n₀}
    (smooth : ContDiffAt ℝ 2 ((coordinateToEuclidean ∘ Y) ∘ s) u)
    (near : ‖N (s u) - n₀‖ ≤ 1/4)
    (projection : ∀ᶠ y in 𝓝 u, fixedNormalProjection n₀
      (coordinateToEuclidean (Y (s y))-c) = (y : SurfaceEuclideanSpace))
    {B C : ℝ} (Bp : 0 ≤ B) (Cp : 0 ≤ C)
    (curvature : surfaceCurvatureScale Y (s u) ≤ B)
    (speed : ∀ v, ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ s) u v‖ ≤ C*‖v‖) :
    ∀ v w, ‖fderiv ℝ (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ s)) u v w‖ ≤
      2*B*C^2*‖v‖*‖w‖ := by
  let F := (coordinateToEuclidean ∘ Y) ∘ s
  obtain ⟨A, normal, measures⟩ := minimal_normal_parameter_derivative embedded regular minimal
    continuous unit perpendicular (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have bound (v : normalReferencePlane n₀) : ‖A v‖ ≤ (B*C)*‖v‖ := by
    rw [(measures v).1]
    exact (mul_le_mul_of_nonneg_right curvature (norm_nonneg _)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (speed v) Bp)
  have tangent : ∀ᶠ y in 𝓝 u, ∀ v, ⟪fderiv ℝ F y v,(N ∘ s) y⟫ = 0 := by
    filter_upwards [smooth.eventually (by norm_num)] with y hy
    obtain ⟨_, _, data⟩ := minimal_normal_parameter_derivative embedded regular minimal
      continuous unit perpendicular (hy.differentiableAt (by norm_num)).hasFDerivAt
    exact fun v => (data v).2
  have result := projected_surface_second_derivative_bound unit₀ smooth normal near projection tangent
    (mul_nonneg Bp Cp) Cp bound speed
  intro v w
  convert result v w using 1; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_projected_graph_hessian_bound
