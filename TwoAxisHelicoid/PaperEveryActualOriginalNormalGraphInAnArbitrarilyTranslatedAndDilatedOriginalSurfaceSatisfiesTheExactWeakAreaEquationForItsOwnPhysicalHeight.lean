import TwoAxisHelicoid.PaperOriginalSheetWeakEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every regular moving normal graph marked in the positively rescaled original physical surface satisfies the exact weak area equation of its actual height. -/
theorem every_original_normal_sheet_of_a_moving_recentered_dilation_satisfies_the_exact_weak_minimal_area_equation {s:PaperSurface} (o:Fin 3→ℝ) {a:ℝ} (ap:0<a)
    {Y:ℂ→Fin 3→ℝ} {Ω:Set ℂ} (op:IsOpen Ω)
    (geom:∀ z∈Ω,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    {u:ℂ→ℝ} {f:ℂ→s.carrier} (sm:ContDiffOn ℝ ∞ u Ω) (cf:ContinuousOn f Ω)
    (mark:∀ w∈Ω,coordinateToEuclidean (a • (s.position (f w)-o)) =
      coordinateToEuclidean (Y w)+u w • euclideanUnitChartNormal Y w)
    (gram:∀ w∈Ω,0<coordinateGram (fun z=>Y z+u z • harmonicChartNormal Y z) w):
    PhysicalSheetWeakAreaEquation Y u Ω := by
  let Z:=fun p:s.carrier=>a • (s.position p-o)
  have regZ (p:s.carrier):RegularImmersionChart Z (chartAt ℂ p):=by
    exact regular_chart_positive_dilation (s.regular_charts p) ap o
  have minZ (p:s.carrier):coordinateMeanCurvature (Z ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=by
    simpa only [Z,Function.comp_def] using coordinate_minimal_dilation_translation ap.ne' o (s.minimal p)
  have ax (z:ℂ) (hz:z∈Ω):AnalyticAt ℝ Y z:=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom z hz).1 j)
  have ident (z:ℂ) (hz:z∈Ω):euclideanUnitChartNormal Y z=coordinateToEuclidean (harmonicChartNormal Y z):=by
    rw [euclidean_chart_normal_eq_unitCross]
    exact congrArg coordinateToEuclidean (harmonicChartNormal_data (ax z hz) (geom z hz).2.1 (geom z hz).2.2).2.2.2.2.1.symm
  have minimal (z:ℂ) (hz:z∈Ω):coordinateMeanCurvature (fun w=>Y w+u w • harmonicChartNormal Y w) z=0:=by
    have germ:Z ∘ f=ᶠ[𝓝 z] fun w=>Y w+u w • harmonicChartNormal Y w:=by
      filter_upwards [op.mem_nhds hz] with w hw
      apply surfaceCartesianEquiv.symm.injective
      change coordinateToEuclidean (a • (s.position (f w)-o))=coordinateToEuclidean (Y w+u w • harmonicChartNormal Y w)
      simpa only [map_smul,map_add,ident w hw] using mark w hw
    have graphSmooth:ContDiffAt ℝ ∞ (fun w=>Y w+u w • harmonicChartNormal Y w) z:=
      (ax z hz).contDiffAt.add ((sm.contDiffAt (op.mem_nhds hz)).smul
        (harmonicChartNormal_data (ax z hz) (geom z hz).2.1 (geom z hz).2.2).1.contDiffAt)
    rw [←coordinateMeanCurvature_congr germ]
    exact continuous_minimal_surface_parameter regZ minZ (cf.continuousAt (op.mem_nhds hz)) (graphSmooth.congr_of_eventuallyEq germ)
  intro φ aφ cφ tφ
  exact normal_graph_minimal_weak_equation op (fun z hz=>(geom z hz).1) (fun z hz=>(geom z hz).2.1)
    (fun z hz=>(geom z hz).2.2) sm gram minimal aφ cφ tφ

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.every_original_normal_sheet_of_a_moving_recentered_dilation_satisfies_the_exact_weak_minimal_area_equation
