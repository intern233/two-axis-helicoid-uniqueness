import TwoAxisHelicoid.PaperAtAnyLocalMinimumOfTheSpatialDistanceToAnArbitraryPointTheActualMinimalChartHasRadiusTimesPrincipalCurvatureAtMostOne
import TwoAxisHelicoid.PaperRecenteredDiskScale

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

theorem local_minimum_of_distance_on_actual_dilated_surface_bounds_radius_times_principal_curvature
    (s : PaperSurface) {a : ℝ} (ap : 0<a) (b : E3) (w : s.carrier)
    (hm : IsLocalMin (fun p => dist (a • coordinateToEuclidean (s.position p)) b) w) :
    dist (a • coordinateToEuclidean (s.position w)) b *
      surfaceCurvatureScale (fun p => a • s.position p) w ≤ 1 := by
  let e := chartAt ℂ w
  let Y := fun p => a • s.position p
  have ws : w∈e.source := mem_chart_source ℂ w
  have wt := e.map_source ws
  have reg : RegularImmersionChart Y e := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) ap (0 : Fin 3 → ℝ)
  have mn : coordinateMeanCurvature (Y ∘ e.symm) (e w)=0 := by
    simpa only [sub_zero,Function.comp_def] using
      coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal w)
  have tends : Tendsto e.symm (𝓝 (e w)) (𝓝 w) := by
    simpa only [e.left_inv ws] using (e.symm.continuousAt wt).tendsto
  have minChart : IsLocalMin (fun z=>‖coordinateToEuclidean (Y (e.symm z))-b‖^2) (e w) := by
    filter_upwards [tends.eventually hm] with z hz
    change dist (a • coordinateToEuclidean (s.position w)) b ≤
      dist (a • coordinateToEuclidean (s.position (e.symm z))) b at hz
    simpa only [Y,map_smul,e.left_inv ws,dist_eq_norm] using
      (pow_le_pow_left₀ (dist_nonneg : 0≤dist (a • coordinateToEuclidean (s.position w)) b) hz 2)
  have h := local_minimum_of_spatial_distance_bounds_radius_times_true_chart_curvature reg wt mn b minChart
  simpa only [surfaceCurvatureScale,Y,e.left_inv ws,map_smul,dist_eq_norm] using h

/-- At a first positive-side crossing above one the genuine principal
curvature times the exact radius attains the threshold. -/
theorem first_spatial_crossing_above_one_attains_the_exact_true_curvature_threshold
    (s : PaperSurface) {a H radius : ℝ} (ap : 0<a) (above : 1<H)
    (b : E3) (w : s.carrier)
    (onSphere : dist (a • coordinateToEuclidean (s.position w)) b=radius)
    (bound : H≤radius*surfaceCurvatureScale (fun p => a • s.position p) w)
    (crossing : radius*surfaceCurvatureScale (fun p => a • s.position p) w=H ∨
      IsLocalMin (fun p => dist (a • coordinateToEuclidean (s.position p)) b) w) :
    radius*surfaceCurvatureScale (fun p => a • s.position p) w=H := by
  rcases crossing with exactValue | hm
  · exact exactValue
  · have h := local_minimum_of_distance_on_actual_dilated_surface_bounds_radius_times_principal_curvature s ap b w hm
    rw [onSphere] at h
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_minimum_of_distance_on_actual_dilated_surface_bounds_radius_times_principal_curvature
#print axioms TwoAxisHelicoid.Paper.first_spatial_crossing_above_one_attains_the_exact_true_curvature_threshold
