import TwoAxisHelicoid.CompactMinimalBallHull
import TwoAxisHelicoid.PaperEndTopology
import TwoAxisHelicoid.PuncturedTorusRealOrientation

namespace TwoAxisHelicoid.Paper
open Set Metric Topology InnerProductSpace
open scoped ContDiff Manifold

/-- Isothermal charts for any paper surface, without axes or asymptotic assumptions, also supply regular
harmonic coordinates after a fixed invertible ambient linear map. -/
theorem paper_linear_frame_harmonic_charts (s : PaperSurface)
    (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    ∃ S : ChartedSpace ℂ s.carrier, ∀ p, let e := S.chartAt p
      let F := (coordinateToEuclidean ∘ R ∘ s.position) ∘ e.symm
      HarmonicAt F (e p) ∧ Function.Injective (fderiv ℝ F (e p)) := by
  obtain ⟨S,_,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  refine ⟨S,fun p => ?_⟩
  let e := S.chartAt p
  let T := coordinateToEuclidean.comp R.toContinuousLinearMap
  let Y := s.position ∘ e.symm
  obtain ⟨hh,_,hi⟩ := charts e (S.chart_mem_atlas p) (e p) (e.map_source (S.mem_chart_source p))
  have harm : HarmonicAt Y (e p) := spatial_harmonic_of_coordinates hh
  refine ⟨harm.comp_CLM T,?_⟩
  change Function.Injective (fderiv ℝ (T ∘ Y) (e p))
  rw [(T.hasFDerivAt.comp _ (harm.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp (R.injective.comp hi)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_linear_frame_harmonic_charts
