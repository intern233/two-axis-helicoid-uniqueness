import TwoAxisHelicoid.NormalPlaneLift
import TwoAxisHelicoid.ContinuousMinimalNormalCurvature
import TwoAxisHelicoid.EmbeddedSurfaceFieldExtension

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Extend the actual inverse-projection tangent operator to a bounded
ambient smooth operator field. Its values on the original surface are
unchanged. The extension is constructed, not supplied as an input. -/
theorem embedded_normal_plane_lift_extension {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {n₀ : SurfaceEuclideanSpace} (reference : ‖n₀‖ = 1) :
    ∃ A : (Fin 3 → ℝ) → SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ),
      ContDiff ℝ 1 A ∧ (∀ x, ‖A x‖ ≤ 4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖) ∧
      ∀ q, A (Y q) = surfaceCartesianEquiv.toContinuousLinearMap.comp (normalPlaneLift n₀ (N q)) := by
  classical
  let F := fun q => surfaceCartesianEquiv.toContinuousLinearMap.comp (normalPlaneLift n₀ (N q))
  let v := Function.extend Y F (fun _ => 0)
  have same (q : M) : v (Y q) = F q := embedded.injective.extend_apply _ _ q
  let C := 4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖
  have positive : 0 ≤ C := by positivity
  have bounded (q : M) : v (Y q) ∈ closedBall 0 C := by
    rw [mem_closedBall_zero_iff, same]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (normalPlaneLift_norm_le reference (unit q))
        (norm_nonneg surfaceCartesianEquiv.toContinuousLinearMap)).trans_eq (mul_comm _ 4))
  obtain ⟨A, smooth, bound, agrees⟩ := embedded_surface_field_extension Y embedded
    (convex_closedBall 0 C) (mem_closedBall_self positive) v bounded (by
      intro q
      let e := chartAt ℂ q
      have inside : e q ∈ e.target := e.map_source (mem_chart_source ℂ q)
      have normal := (continuous_minimal_normal_derivative_length regular minimal continuous unit perpendicular q).1
      have lift : ContDiffAt ℝ 1 (fun z => normalPlaneLift n₀ (N (e.symm z))) (e q) :=
        ((normalPlaneLift_smooth n₀).of_le (by simp)).contDiffAt.comp _ normal
      have field : ContDiffAt ℝ 1 (fun z => F (e.symm z)) (e q) :=
        contDiffAt_const.clm_comp lift
      refine ⟨e, mem_chart_source ℂ q, (regular q _ inside).1.of_le (by norm_num),
        (regular q _ inside).2, field.congr_of_eventuallyEq ?_⟩
      exact Filter.Eventually.of_forall (fun z => same (e.symm z)))
  exact ⟨A, smooth, fun x => mem_closedBall_zero_iff.mp (bound x),
    fun q => (agrees q).trans (same q)⟩

/-- The inverse-projection operator is tangent in every regular
parametrization of the actual surface, including charts different from
the preferred one at that point. -/
theorem normal_plane_lift_tangent_in_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (n₀ u : SurfaceEuclideanSpace) {e : OpenPartialHomeomorph M ℂ}
    (re : RegularImmersionChart Y e) {q : M} (inside : q ∈ e.source) :
    ∃ v : ℂ, fderiv ℝ (Y ∘ e.symm) (e q) v =
      surfaceCartesianEquiv (normalPlaneLift n₀ (N q) u) := by
  have orth := normalPlaneLift_tangent n₀ (N q) u
  have tangent : normalPlaneLift n₀ (N q) u ∈ chartEuclideanTangent Y e (e q) := by
    apply (chartEuclideanTangent_iff_unitNormal (re _ (e.map_source inside)).2 _).mpr
    rcases continuous_surface_unit_normal_chart_germ regular continuous unit perpendicular re
      (e.map_source inside) with pos | neg
    · have value : N q = euclideanUnitChartNormal (Y ∘ e.symm) (e q) := by
        simpa only [Function.comp_apply, e.left_inv inside] using pos.self_of_nhds
      rwa [← value]
    · have value : N q = -euclideanUnitChartNormal (Y ∘ e.symm) (e q) := by
        simpa only [Function.comp_apply, e.left_inv inside] using neg.self_of_nhds
      rw [value, inner_neg_right] at orth
      rw [value]
      exact neg_eq_zero.mp orth
  obtain ⟨v, value⟩ := tangent
  change coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) v) =
    normalPlaneLift n₀ (N q) u at value
  refine ⟨v, ?_⟩
  have equal := congrArg surfaceCartesianEquiv value
  simpa only [ContinuousLinearMap.comp_apply, surfaceCartesian_toEuclidean] using equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_normal_plane_lift_extension
#print axioms TwoAxisHelicoid.normal_plane_lift_tangent_in_chart
