import TwoAxisHelicoid.PaperDilatedDiskCutWindow
import TwoAxisHelicoid.CurvatureScaleDilation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Function Set Metric Topology
open scoped ContDiff Manifold Topology

/-- Recentring a previously dilated paper immersion and multiplying all its
lengths by a second positive factor divides its actual curvature by this factor. -/
theorem paper_recentered_dilation_curvature (s : PaperSurface) {a b : ℝ}
    (ap : 0<a) (bp : 0<b) (c : E3) (p : s.carrier) :
    surfaceCurvatureScale (fun q => b • (a • s.position q - surfaceCartesianEquiv c)) p =
      surfaceCurvatureScale (fun q => a • s.position q) p / b := by
  let e := chartAt ℂ p
  have reg : RegularImmersionChart (fun q => a • s.position q) e := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts p) ap (0 : Fin 3 → ℝ)
  have mini : coordinateMeanCurvature ((fun q=>a • s.position q) ∘ e.symm) (e p)=0 := by
    simpa only [sub_zero,Function.comp_def] using
      coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal p)
  exact minimal_chart_curvature_scale_positive_dilation reg (e.map_source (mem_chart_source ℂ p)) mini bp _

theorem paper_recentered_dilation_distance {a b : ℝ} (bp : 0<b)
    (w : Fin 3 → ℝ) (c : E3) :
    ‖coordinateToEuclidean (b • (a • w - surfaceCartesianEquiv c))‖ =
      b * dist (a • coordinateToEuclidean w) c := by
  rw [map_smul,map_sub,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos bp,dist_eq_norm]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_recentered_dilation_curvature
#print axioms TwoAxisHelicoid.Paper.paper_recentered_dilation_distance
