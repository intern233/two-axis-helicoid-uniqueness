import TwoAxisHelicoid.MinimalNormalParameterDerivative
import TwoAxisHelicoid.EmbeddedMinimalParametrization

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- The normal computed from any actual regular parametrization has
the original physical curvature scale. In particular, passing to the
constructed disk cannot change the normalized center curvature. -/
theorem embedded_minimal_parameter_chart_curvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {s : ℂ → M} {u : ℂ}
    (data : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (Y ∘ s) w ∧
      Function.Injective (fderiv ℝ (Y ∘ s) w)) (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ s)) u v‖ =
      surfaceCurvatureScale Y (s u) * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ s) u v)‖ := by
  let X := Y ∘ s
  let n := euclideanUnitChartNormal X
  have observed (w : ℂ) (hw : ContDiffAt ℝ ∞ X w) :=
    minimal_normal_parameter_derivative embedded regular minimal continuous unit perpendicular
      (coordinateToEuclidean.hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt)
  obtain ⟨A, derivative, lengths⟩ := observed u data.self_of_nhds.1
  have smooth : ContDiffAt ℝ 1 n u :=
    euclideanUnitChartNormal_contDiffAt (data.self_of_nhds.1.of_le (by norm_num)) data.self_of_nhds.2
  have nonzero : n u ≠ 0 := by
    intro zero
    have h := euclideanUnitChartNormal_unit data.self_of_nhds.2
    change ‖n u‖ = 1 at h
    simp [zero] at h
  have choice : ∀ᶠ w in 𝓝 u, (N ∘ s) w = n w ∨ (N ∘ s) w = -n w := by
    filter_upwards [data] with w hw
    obtain ⟨_, _, tangent⟩ := observed w hw.1
    let D := coordinateToEuclidean.comp (fderiv ℝ X w)
    have normal (z : ℂ) : ⟪D z, n w⟫ = 0 := by
      let e := (Homeomorph.refl ℂ).toOpenPartialHomeomorph
      exact (chartEuclideanTangent_iff_unitNormal (F := X) (e := e) hw.2 (D z)).mp ⟨z,rfl⟩
    exact regular_plane_unit_normal_choices
      (surfaceCartesianEquiv.symm.injective.comp hw.2)
      (euclideanUnitChartNormal_unit hw.2) (unit (s w)) normal (fun z => (tangent z).2)
  have length := (lengths v).1
  rw [← derivative.fderiv] at length
  rcases continuous_sign_choice_germ derivative.continuousAt smooth.continuousAt nonzero choice with pos | neg
  · rw [pos.fderiv_eq] at length
    exact length
  · rw [neg.fderiv_eq, smooth.differentiableAt_one.hasFDerivAt.fun_neg.fderiv] at length
    simpa only [neg_apply, norm_neg, ContinuousLinearMap.comp_apply] using length

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_minimal_parameter_chart_curvature
