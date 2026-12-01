import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.LocalMinimalCurvatureTransport

namespace TwoAxisHelicoid
open Set Function Filter Topology
open scoped ContDiff Topology

/-- A continuous regular parametrization of an actual minimal immersion
has precisely the original physical curvature. Ambient embeddedness is
unnecessary when the source parametrization is already continuous. -/
theorem continuous_minimal_parameter_curvature_scale
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {s : ℂ → M} {U : Set ℂ} {u : ℂ}
    (openU : IsOpen U) (inside : u∈U) (continuous : ContinuousAt s u)
    (data : ∀ w∈U,ContDiffAt ℝ ∞ (Y ∘ s) w ∧ Injective (fderiv ℝ (Y ∘ s) w)) :
    chartCurvatureScale (Y ∘ s) u=surfaceCurvatureScale Y (s u) := by
  have mean := continuous_minimal_surface_parameter regular minimal continuous (data u inside).1
  have intrinsic := local_minimal_normal_derivative_length openU data inside mean (1:ℂ)
  have physical := continuous_minimal_parameter_chart_curvature regular minimal continuous (by
    filter_upwards [openU.mem_nhds inside] with w hw
    exact data w hw) (1:ℂ)
  have nonzero : coordinateToEuclidean (fderiv ℝ (Y ∘ s) u 1)≠0 := by
    intro zero
    have derivativeZero : fderiv ℝ (Y ∘ s) u 1=fderiv ℝ (Y ∘ s) u 0 := by
      have recovered := congrArg surfaceCartesianEquiv zero
      rw [surfaceCartesian_toEuclidean,map_zero] at recovered
      simpa only [map_zero] using recovered
    exact one_ne_zero ((data u inside).2 derivativeZero)
  exact mul_right_cancel₀ (norm_pos_iff.mpr nonzero).ne' (intrinsic.symm.trans physical)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_minimal_parameter_curvature_scale
