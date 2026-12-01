import TwoAxisHelicoid.SurfaceCurveChartLift
import TwoAxisHelicoid.ContinuousMinimalNormalCurvature

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Along an actual image curve, the normal speed is precisely principal
curvature times spatial speed. The proof recovers the intrinsic chart
velocity from the embedding rather than assuming it for the curve. -/
theorem minimal_normal_curve_derivative {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {γ : ℝ → M} {t : ℝ} {u : SurfaceEuclideanSpace}
    (curve : HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ) u t) :
    ∃ n : SurfaceEuclideanSpace, HasDerivAt (N ∘ γ) n t ∧
      ‖n‖ = surfaceCurvatureScale Y (γ t) * ‖u‖ := by
  have position : HasDerivAt (Y ∘ γ) (surfaceCartesianEquiv u) t := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, surfaceCartesian_toEuclidean] using
      surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t curve
  let q := γ t
  let e := chartAt ℂ q
  have inside : γ t ∈ e.source := mem_chart_source ℂ q
  obtain ⟨v, velocity, tangent⟩ := embedded_surface_curve_chart_derivative embedded
    (regular q) inside position
  obtain ⟨smooth, length⟩ := continuous_minimal_normal_derivative_length
    regular minimal continuous unit perpendicular q
  let n := fderiv ℝ (N ∘ e.symm) (e q) v
  have cγ : ContinuousAt γ t := embedded.isInducing.continuousAt_iff.mpr position.continuousAt
  have equal : N ∘ γ =ᶠ[𝓝 t] (N ∘ e.symm) ∘ (e ∘ γ) := by
    filter_upwards [cγ.eventually (e.open_source.mem_nhds inside)] with s hs
    exact (congrArg N (e.left_inv hs)).symm
  refine ⟨n, (smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t velocity).congr_of_eventuallyEq equal, ?_⟩
  have bound := length v
  change ‖n‖ = surfaceCurvatureScale Y q *
    ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) v)‖ at bound
  rw [tangent, surfaceEuclidean_toCartesian] at bound
  exact bound

/-- Bounded actual curvature and speed control the change of unit
normal along every curve lying in the controlled region. -/
theorem minimal_normal_curve_variation {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {γ : ℝ → M} {w : ℝ → SurfaceEuclideanSpace} {T B V : ℝ} (Bp : 0 ≤ B)
    (curve : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ) (w t) t)
    (curvature : ∀ t ∈ Icc (0 : ℝ) T, surfaceCurvatureScale Y (γ t) ≤ B)
    (speed : ∀ t ∈ Icc (0 : ℝ) T, ‖w t‖ ≤ V) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖N (γ t) - N (γ 0)‖ ≤ B * V * t := by
  have derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivAt (N ∘ γ) (deriv (N ∘ γ) t) t ∧ ‖deriv (N ∘ γ) t‖ ≤ B * V := by
    obtain ⟨n, dn, length⟩ := minimal_normal_curve_derivative embedded regular minimal
      continuous unit perpendicular (curve t ht)
    refine ⟨dn.differentiableAt.hasDerivAt, ?_⟩
    rw [dn.deriv, length]
    exact (mul_le_mul_of_nonneg_right (curvature t ht) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (speed t ht) Bp)
  intro t ht
  simpa only [Function.comp_apply, sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (derivative s hs).1.hasDerivWithinAt)
    (fun s hs => (derivative s (Ico_subset_Icc_self hs)).2) t ht

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_normal_curve_derivative
#print axioms TwoAxisHelicoid.minimal_normal_curve_variation
