import TwoAxisHelicoid.MinimalCurvatureSmoothGraph
import TwoAxisHelicoid.MinimalProjectedGraphHessian

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A constructed graph in the actual surface, with quantitative
first and second derivative bounds. This is output data, not an extra
condition on the original class of surfaces. -/
structure UniformTangentGraph {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (N : M → SurfaceEuclideanSpace) (p : M) (B r : ℝ) where
  parameter : normalReferencePlane (N p) → M
  center : parameter 0 = p
  continuous : ContinuousOn parameter (ball 0 r)
  injective : InjOn parameter (ball 0 r)
  smooth : ∀ u ∈ ball 0 r, ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ parameter) u
  travel : ∀ u ∈ ball 0 r,
    dist (coordinateToEuclidean (Y (parameter u))) (coordinateToEuclidean (Y p)) ≤ 4*‖u‖
  normal_change : ∀ u ∈ ball 0 r, ‖N (parameter u) - N p‖ ≤ 4*B*‖u‖
  projection : ∀ u ∈ ball 0 r, (normalReferencePlane (N p)).orthogonalProjectionOnto
    (coordinateToEuclidean (Y (parameter u))-coordinateToEuclidean (Y p)) = u
  graph : ∀ u ∈ ball 0 r,
    coordinateToEuclidean (Y (parameter u)) = coordinateToEuclidean (Y p) +
      (u : SurfaceEuclideanSpace) +
      ⟪coordinateToEuclidean (Y (parameter u))-coordinateToEuclidean (Y p),N p⟫ • N p
  speed : ∀ u ∈ ball 0 r, ∀ v,
    ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ parameter) u v‖ ≤ 2*‖v‖
  normal_speed : ∀ u ∈ ball 0 r, ∀ v,
    ‖fderiv ℝ (N ∘ parameter) u v‖ ≤ 2*B*‖v‖
  hessian : ∀ u ∈ ball 0 r, ∀ v w,
    ‖fderiv ℝ (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ parameter)) u v w‖ ≤
      8*B*‖v‖*‖w‖

/-- Local control of the actual minimal curvature constructs a uniform
smooth graph and all its quantitative derivative bounds. -/
theorem minimal_curvature_ball_uniform_tangent_graph {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R →
      surfaceCurvatureScale Y q ≤ B) : Nonempty (UniformTangentGraph Y N p B r) := by
  obtain ⟨f, center, cf, inj, data⟩ := minimal_curvature_ball_smooth_graph embedded regular minimal
    continuous unit perpendicular p Bp rp room angle curvature
  let X := coordinateToEuclidean ∘ Y
  have speed (u : normalReferencePlane (N p)) (hu : u ∈ ball 0 r) (v) :
      ‖fderiv ℝ (X ∘ f) u v‖ ≤ 2*‖v‖ := by
    obtain ⟨D, derivative, bound⟩ := (data u hu).2.2.2.2.2
    rw [derivative.fderiv]
    exact bound v
  have localCurvature (u : normalReferencePlane (N p)) (hu : u ∈ ball 0 r) :
      surfaceCurvatureScale Y (f u) ≤ B := by
    apply curvature
    exact (data u hu).2.1.trans ((mul_le_mul_of_nonneg_left
      (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu))
      (by norm_num : (0 : ℝ) ≤ 4)).trans room)
  refine ⟨{
    parameter := f, center := center, continuous := cf, injective := inj
    smooth := fun u hu => (data u hu).1
    travel := fun u hu => (data u hu).2.1
    normal_change := fun u hu => (data u hu).2.2.1
    projection := fun u hu => (data u hu).2.2.2.1
    graph := fun u hu => (data u hu).2.2.2.2.1
    speed := speed
    normal_speed := ?_
    hessian := ?_ }⟩
  · intro u hu v
    obtain ⟨A, derivative, length⟩ := minimal_normal_parameter_derivative embedded.isEmbedding
      regular minimal continuous unit perpendicular ((data u hu).1.differentiableAt (by simp)).hasFDerivAt
    rw [derivative.fderiv, (length v).1]
    have bound := (mul_le_mul_of_nonneg_right (localCurvature u hu) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (speed u hu v) Bp)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using bound
  · intro u hu v w
    have near : ‖N (f u)-N p‖ ≤ 1/4 := (data u hu).2.2.1.trans
      ((mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu))
        (by positivity : 0 ≤ 4*B)).trans angle)
    have projection : ∀ᶠ y in 𝓝 u, fixedNormalProjection (N p) (X (f y)-X p) =
        (y : SurfaceEuclideanSpace) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with y hy
      rw [← normalReferencePlane_projection (unit p), (data y hy).2.2.2.1]
    have bound := minimal_projected_graph_hessian_bound embedded.isEmbedding regular minimal
      continuous unit perpendicular (unit p) ((data u hu).1.of_le (by norm_num)) near
      projection Bp (by norm_num : (0 : ℝ) ≤ 2) (localCurvature u hu) (speed u hu) v w
    convert bound using 1; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_curvature_ball_uniform_tangent_graph
