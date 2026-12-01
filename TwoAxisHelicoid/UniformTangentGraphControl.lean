import TwoAxisHelicoid.UniformMinimalTangentGraph

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
  (g : UniformTangentGraph Y N p B r)

theorem spatial_variation {u v : normalReferencePlane (N p)}
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    ‖coordinateToEuclidean (Y (g.parameter v))-coordinateToEuclidean (Y (g.parameter u))‖ ≤ 2*‖v-u‖ :=
  (convex_ball (0 : normalReferencePlane (N p)) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (g.smooth w hw).differentiableAt (by simp))
    (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (g.speed w hw)) hu hv

theorem derivative_variation (Bp : 0 ≤ B) {u v : normalReferencePlane (N p)}
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) v -
      fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) u‖ ≤ 8*B*‖v-u‖ := by
  apply (convex_ball (0 : normalReferencePlane (N p)) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((g.smooth w hw).fderiv_right (m := 1) (by simp)).differentiableAt_one) _ hu hv
  intro w hw
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact fun b => g.hessian w hw a b

/-- Projection back to the reference plane gives a lower bound for
the actual spatial differential, so the uniform patches cannot collapse
in any tangent direction. -/
theorem speed_lower {u : normalReferencePlane (N p)} (hu : u ∈ ball 0 r)
    (v : normalReferencePlane (N p)) :
    ‖v‖ ≤ ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) u v‖ := by
  let F := (coordinateToEuclidean ∘ Y) ∘ g.parameter
  let P := (normalReferencePlane (N p)).orthogonalProjectionOnto
  have equal : (fun y => P (F y-coordinateToEuclidean (Y p))) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds hu] with y hy
    exact g.projection y hy
  have d := (P.hasFDerivAt.comp u (((g.smooth u hu).differentiableAt (by simp)).hasFDerivAt.sub_const
    (coordinateToEuclidean (Y p)))).congr_of_eventuallyEq equal.symm
  have value : P (fderiv ℝ F u v) = v := DFunLike.congr_fun (d.unique (hasFDerivAt_id u)) v
  have bound := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le (fderiv ℝ F u v)
  rwa [value] at bound

end UniformTangentGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.UniformTangentGraph.spatial_variation
#print axioms TwoAxisHelicoid.UniformTangentGraph.derivative_variation
#print axioms TwoAxisHelicoid.UniformTangentGraph.speed_lower
