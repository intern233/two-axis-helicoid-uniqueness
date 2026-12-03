import TwoAxisHelicoid.PaperSeparatedLogGraph
import TwoAxisHelicoid.PaperSmoothLogSheetProjection
import TwoAxisHelicoid.PaperProperLogSheet
import TwoAxisHelicoid.LogarithmicGraphRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- A full, smooth, separated log sheet in a regular properly embedded
two-surface is a proper map on each radially buffered exterior. This
requires neither a bound on the slope nor a bound on the curvature. -/
theorem smooth_separated_log_sheet_is_proper {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [T2Space M] [LocallyPathConnectedSpace M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    {j : ℂ → M} {u : ℂ → ℝ} (a : ℝ)
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (graph : ∀ z:ℂ,a<z.re → Y (j z)=logarithmicGraph u z)
    (sep : (∀ z:ℂ, a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ, a<z.re → u (z+logarithmicGraphStep)<u z)) :
    IsProperMap (fun q : {z:ℂ // 0≤z.re} => j (insideLogHalfPlane a q)) := by
  let D := {q:ℂ | a<q.re}
  have op : IsOpen D := isOpen_lt continuous_const continuous_re
  have cj : ContinuousOn j D := by
    apply embedded.isEmbedding.continuousOn_iff.mpr
    exact (show ContinuousOn (logarithmicGraph u) D from fun w hw =>
      (logarithmicGraph_contDiffAt (smooth w hw)).continuousAt.continuousWithinAt).congr graph
  have inj : Injective (fun q:D => j q) := by
    intro x y same
    apply Subtype.ext
    apply (full_log_graph_injective_of_turn_separation sep) x.2 y.2
    exact (graph x x.2).symm.trans ((congrArg Y same).trans (graph y y.2))
  let π := spatialGraphProjection 0 1 ∘ Y
  have proj (q:D) : π (j q) = exp q := by
    dsimp only [π,comp_apply]
    rw [graph q q.2]
    simp [spatialGraphProjection,logarithmicGraph,Complex.equivRealProdCLM_symm_apply]
  exact log_sheet_truncation_is_proper a π ((spatialGraphProjection 0 1).continuous.comp embedded.continuous)
    (fun q:D => j q) (continuousOn_iff_continuous_domRestrict.mp cj) inj proj
    (fun q => horizontal_projection_regular_on_log_sheet embedded regular op cj smooth graph q.2)

end TwoAxisHelicoid.Paper
