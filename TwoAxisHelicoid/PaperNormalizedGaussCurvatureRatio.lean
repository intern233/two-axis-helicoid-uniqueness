import TwoAxisHelicoid.PaperCompactImmersedGaussCoordinate
import TwoAxisHelicoid.ActualFiniteGaussCurvature
import TwoAxisHelicoid.ImmersedParameterCurvatureScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology ContDiff Manifold

/-- The actual curvature of an immersed surface in a rescaled finite Gauss chart.
The source has only a continuous local parameter. -/
theorem normalized_gauss_chart_physical_curvature
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ}
    (regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {a:ℝ} (ap:0<a) (y:Fin 3→ℝ) {F:ℂ→M} {G:ℂ→ℂ} {U:Set ℂ}
    (op:IsOpen U) (continuous:ContinuousOn F U) (an:AnalyticOnNhd ℂ G U)
    (der:∀ z∈U,HasFDerivAt (fun w=>a • (Y (F w)-y))
      (nullRealDerivative (finiteGaussTriple (G z) 1)) z) {z:ℂ} (hz:z∈U) :
    (surfaceCurvatureScale Y (F z)/a)*(1+normSq (G z))^2=4*‖deriv G z‖ := by
  let Z:M→Fin 3→ℝ:=fun q=>a • (Y q-y)
  have re(q:M):RegularImmersionChart Z (chartAt ℂ q):=regular_chart_positive_dilation (regular q) ap _
  have mi(q:M):coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=
    coordinate_minimal_dilation_translation ap.ne' _ (minimal q)
  have data:=actual_finite_gauss_primitive_regular op an der
  have d:=continuous_minimal_parameter_chart_curvature re mi (s:=F) (continuous.continuousAt (op.mem_nhds hz)) (by
    filter_upwards [op.mem_nhds hz] with w hw
    exact ⟨(data.1 w hw).contDiffAt,(data.2.2 w hw).1⟩) 1
  change ‖fderiv ℝ (euclideanUnitChartNormal (fun w=>a • (Y (F w)-y))) z 1‖=
      surfaceCurvatureScale Z (F z)*‖coordinateToEuclidean (fderiv ℝ (fun w=>a • (Y (F w)-y)) z 1)‖ at d
  rw [actual_finite_gauss_normal_derivative op an der hz, (der z hz).fderiv,
    finite_gauss_differential_speed, norm_one, mul_one, mul_one,
    positive_surface_dilation_curvature regular minimal ap y] at d
  have pos:0<1+normSq (G z):=by linarith [normSq_nonneg (G z)]
  have h:=(div_eq_iff pos.ne').mp d
  linear_combination (-2:ℝ)*h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_gauss_chart_physical_curvature
