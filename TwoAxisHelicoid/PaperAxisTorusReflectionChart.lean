import TwoAxisHelicoid.PaperAxisLocalSides
import TwoAxisHelicoid.PaperAffineAxisCircles
import TwoAxisHelicoid.OnePointReflectionChart

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Complex
open scoped ComplexConjugate ContDiff Manifold

/-- A genuine finite-axis Schwarz chart transported into the actual
topological compactification. Only the ordinary point has analytic input. -/
theorem paper_axis_torus_reflection_chart (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (f : s.carrier ≃ₜ s.carrier)
    (move : ∀ p, s.position (f p)=halfTurnX (s.position p))
    (p : s.carrier) (t : ℝ) (position : s.position p=![t,0,0]) :
    ∃ d : OpenPartialHomeomorph (PeriodTorus s.modelTorus) ℂ,
      s.topologicalCompactification (p : OnePoint s.carrier)∈d.source ∧
      d (s.topologicalCompactification (p : OnePoint s.carrier))=0 ∧
      ∀ q∈d.source,
        (s.topologicalCompactification.symm.trans
          (f.onePointCongr.trans s.topologicalCompactification)) q∈d.source →
        d ((s.topologicalCompactification.symm.trans
          (f.onePointCongr.trans s.topologicalCompactification)) q)=conj (d q) := by
  obtain ⟨S,man,charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    s.topologicalType s.smooth s.immersion s.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := man
  let d := chartAt ℂ p
  have source : p∈d.source := mem_chart_source ℂ p
  have data := charts d (chart_mem_atlas ℂ p) (d p) (d.map_source source)
  have analytic : AnalyticAt ℝ (s.position ∘ d.symm) (d p) :=
    analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (data.1 j))
  obtain ⟨_,e,_,present,center,_,reflection⟩ := embedded_axis_projection_reflection_chart
    s.closedEmbedding.isEmbedding d source analytic data.2.2 axis position f move
  exact onePoint_conjugated_reflection_chart s.topologicalCompactification f p e present center reflection

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_torus_reflection_chart
