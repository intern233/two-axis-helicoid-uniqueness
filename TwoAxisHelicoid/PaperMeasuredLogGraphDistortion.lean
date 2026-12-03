import TwoAxisHelicoid.PaperLogGraphConformalDistortion
import TwoAxisHelicoid.PaperLogSheetLocalDiffeomorphism
import TwoAxisHelicoid.PaperSheetReciprocalDistortion
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology ContDiff

/-- Any nonconstant holomorphic physical measurement is locally open in genuine\nlog-sheet parameters, even at a putative critical point. -/
theorem holomorphic_measurement_on_actual_log_graph {Y : ℂ → Fin 3 → ℝ}
    {G H : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (sy : ContDiffAt ℝ ∞ Y (G z)) (iy : Injective (fderiv ℝ Y (G z)))
    (cg : ContinuousAt G z)
    (su : ContDiffAt ℝ ∞ u z) (same : Y ∘ G =ᶠ[𝓝 z] logarithmicGraph u)
    (hol : AnalyticAt ℂ H (G z)) :
    (¬(H ∘ G =ᶠ[𝓝 z] fun _ => H (G z))) → 𝓝 (H (G z)) ≤ map (H ∘ G) (𝓝 z) := by
  intro data
  have openG := (log_graph_change_maps_neighborhoods sy iy cg su same).2
  rcases hol.eventually_constant_or_nhds_le_map_nhds with localC|op
  · exact (data (cg.eventually localC)).elim
  · rw [←Filter.map_map,openG]
    exact op

/-- The quantitative part of the preceding open mapping argument holds
at every point including a locally constant measurement. -/
theorem holomorphic_log_graph_measured_distortion {Y : ℂ → Fin 3 → ℝ}
    {G H : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (sy : ContDiffAt ℝ ∞ Y (G z)) (iy : Injective (fderiv ℝ Y (G z)))
    (cy : ConformalCoordinateDerivatives Y (G z)) (cg : ContinuousAt G z)
    (su : ContDiffAt ℝ ∞ u z) (same : Y ∘ G =ᶠ[𝓝 z] logarithmicGraph u)
    (slope : ‖fderiv ℝ u z‖≤‖exp z‖) (hol : AnalyticAt ℂ H (G z)) :
    ContDiffAt ℝ ∞ (H ∘ G) z ∧ ‖fderiv ℝ (H ∘ G) z‖^2≤4*|(fderiv ℝ (H ∘ G) z).det| := by
  obtain ⟨sg,q⟩ := log_graph_conformal_chart_distortion sy iy cy cg su same slope
  exact ⟨(hol.contDiffAt.restrict_scalars ℝ).comp z sg,
    holomorphic_postcomp_real_distortion (sg.differentiableAt (by simp)) hol.differentiableAt q⟩

end TwoAxisHelicoid.Paper
