import TwoAxisHelicoid.ChartGaussianShapeIdentity
import TwoAxisHelicoid.RegularChartShapeTransport

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- The unsigned principal-curvature scale of a minimal surface. This is
computed from its actual first and second fundamental forms. -/
noncomputable def chartCurvatureScale (Y : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (-chartGaussianCurvature Y z)

private theorem regular_chart_first_speed_pos {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target) :
    0 < ‖coordinateToEuclidean (fderiv ℝ (X ∘ e.symm) z 1)‖ := by
  apply norm_pos_iff.mpr
  intro zero
  have derivativeZero : fderiv ℝ (X ∘ e.symm) z 1 = fderiv ℝ (X ∘ e.symm) z 0 := by
    have h := congrArg surfaceCartesianEquiv zero
    rw [surfaceCartesian_toEuclidean, map_zero] at h
    simpa only [map_zero] using h
  exact one_ne_zero ((regular z inside).2 derivativeZero)

theorem regular_minimal_chart_gaussian_nonpositive {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target)
    (minimal : coordinateMeanCurvature (X ∘ e.symm) z = 0) :
    chartGaussianCurvature (X ∘ e.symm) z ≤ 0 := by
  have identity := minimal_chart_gaussian_shape_identity regular inside minimal (1 : ℂ)
  have speed := sq_pos_of_pos (regular_chart_first_speed_pos regular inside)
  have product : 0 ≤ -chartGaussianCurvature (X ∘ e.symm) z *
      ‖coordinateToEuclidean (fderiv ℝ (X ∘ e.symm) z 1)‖ ^ 2 := by
    rw [← identity]
    positivity
  have nonnegative := (mul_nonneg_iff_of_pos_right speed).mp product
  linarith

/-- On a minimal surface both principal curvatures have this magnitude.
Thus every tangent direction measures exactly the same normal-derivative
ratio, without selecting principal directions. -/
theorem regular_minimal_chart_normal_derivative_length {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target)
    (minimal : coordinateMeanCurvature (X ∘ e.symm) z = 0) (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal (X ∘ e.symm)) z v‖ =
      chartCurvatureScale (X ∘ e.symm) z *
        ‖coordinateToEuclidean (fderiv ℝ (X ∘ e.symm) z v)‖ := by
  have nonnegative : 0 ≤ -chartGaussianCurvature (X ∘ e.symm) z :=
    neg_nonneg.mpr (regular_minimal_chart_gaussian_nonpositive regular inside minimal)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt nonnegative]
  exact minimal_chart_gaussian_shape_identity regular inside minimal v

theorem regular_minimal_chart_scale_bound_iff {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target)
    (minimal : coordinateMeanCurvature (X ∘ e.symm) z = 0) {B : ℝ} :
    (∀ v : ℂ, ‖fderiv ℝ (euclideanUnitChartNormal (X ∘ e.symm)) z v‖ ≤
      B * ‖coordinateToEuclidean (fderiv ℝ (X ∘ e.symm) z v)‖) ↔
      chartCurvatureScale (X ∘ e.symm) z ≤ B := by
  constructor
  · intro bound
    have one := bound 1
    rw [regular_minimal_chart_normal_derivative_length regular inside minimal] at one
    exact le_of_mul_le_mul_right one (regular_chart_first_speed_pos regular inside)
  · intro bound v
    rw [regular_minimal_chart_normal_derivative_length regular inside minimal]
    exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

private theorem minimal_chart_scale_le_of_transition {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e d : OpenPartialHomeomorph M ℂ}
    (re : RegularImmersionChart X e) (rd : RegularImmersionChart X d)
    {q : M} (qe : q ∈ e.source) (qd : q ∈ d.source)
    (me : coordinateMeanCurvature (X ∘ e.symm) (e q) = 0)
    (md : coordinateMeanCurvature (X ∘ d.symm) (d q) = 0) :
    chartCurvatureScale (X ∘ e.symm) (e q) ≤ chartCurvatureScale (X ∘ d.symm) (d q) := by
  let k := e.symm.trans d
  have source : e q ∈ k.source := by
    refine ⟨e.map_source qe, ?_⟩
    change e.symm (e q) ∈ d.source
    rwa [e.left_inv qe]
  have center : k (e q) = d q := congrArg d (e.left_inv qe)
  have germ : X ∘ e.symm =ᶠ[𝓝 (e q)] (X ∘ d.symm) ∘ k := by
    filter_upwards [k.open_source.mem_nhds source] with w hw
    exact (congrArg X (d.left_inv hw.2)).symm
  apply (regular_minimal_chart_scale_bound_iff re (e.map_source qe) me).mp
  apply chart_normal_derivative_bound_of_change germ
    ((regularImmersionChart_transition re rd source).of_le (by norm_num))
  · filter_upwards [e.open_target.mem_nhds (e.map_source qe)] with w hw
    exact ⟨(re w hw).1.of_le (by norm_num), (re w hw).2⟩
  · rw [center]
    filter_upwards [d.open_target.mem_nhds (d.map_source qd)] with w hw
    exact ⟨(rd w hw).1.of_le (by norm_num), (rd w hw).2⟩
  · rw [center]
    exact (regular_minimal_chart_scale_bound_iff rd (d.map_source qd) md).mpr le_rfl

/-- The scalar used in point selection is independent of the chosen real
regular immersion chart, including changes reversing orientation. -/
theorem regular_minimal_chart_curvature_scale_eq {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e d : OpenPartialHomeomorph M ℂ}
    (re : RegularImmersionChart X e) (rd : RegularImmersionChart X d)
    {q : M} (qe : q ∈ e.source) (qd : q ∈ d.source)
    (me : coordinateMeanCurvature (X ∘ e.symm) (e q) = 0)
    (md : coordinateMeanCurvature (X ∘ d.symm) (d q) = 0) :
    chartCurvatureScale (X ∘ e.symm) (e q) = chartCurvatureScale (X ∘ d.symm) (d q) :=
  le_antisymm (minimal_chart_scale_le_of_transition re rd qe qd me md)
    (minimal_chart_scale_le_of_transition rd re qd qe md me)

/-- Continuity of the actual curvature scale in a fixed chart. The proof
uses its equal normal-derivative ratio; it does not assume continuity of
an abstract curvature quantity. -/
theorem regular_minimal_chart_curvature_scale_continuousAt {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e)
    (minimal : ∀ w ∈ e.target, coordinateMeanCurvature (X ∘ e.symm) w = 0)
    {z : ℂ} (inside : z ∈ e.target) :
    ContinuousAt (chartCurvatureScale (X ∘ e.symm)) z := by
  let Y := X ∘ e.symm
  let N := euclideanUnitChartNormal Y
  have smoothNormal : ContDiffAt ℝ 1 N z :=
    euclideanUnitChartNormal_contDiffAt ((regular z inside).1.of_le (by norm_num))
      (regular z inside).2
  have numerator : ContinuousAt (fun w => ‖fderiv ℝ N w (1 : ℂ)‖) z :=
    ((smoothNormal.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm
  have denominator : ContinuousAt (fun w => ‖coordinateToEuclidean (fderiv ℝ Y w (1 : ℂ))‖) z :=
    (coordinateToEuclidean.continuous.continuousAt.comp
      (((regular z inside).1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)).norm
  have quotient := numerator.div denominator (ne_of_gt (regular_chart_first_speed_pos regular inside))
  have equal : chartCurvatureScale Y =ᶠ[𝓝 z]
      (fun w => ‖fderiv ℝ N w (1 : ℂ)‖ / ‖coordinateToEuclidean (fderiv ℝ Y w (1 : ℂ))‖) := by
    filter_upwards [e.open_target.mem_nhds inside] with w hw
    apply (eq_div_iff (ne_of_gt (regular_chart_first_speed_pos regular hw))).mpr
    exact (regular_minimal_chart_normal_derivative_length regular hw (minimal w hw) 1).symm
  exact quotient.congr equal.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_minimal_chart_gaussian_nonpositive
#print axioms TwoAxisHelicoid.regular_minimal_chart_normal_derivative_length
#print axioms TwoAxisHelicoid.regular_minimal_chart_scale_bound_iff
#print axioms TwoAxisHelicoid.regular_minimal_chart_curvature_scale_eq
#print axioms TwoAxisHelicoid.regular_minimal_chart_curvature_scale_continuousAt
