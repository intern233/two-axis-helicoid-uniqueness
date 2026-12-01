import TwoAxisHelicoid.ContinuousHolomorphicSquare
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

/-- The continuous square-root principle in the actual charts of an
arbitrary Riemann surface; it applies at zeros as well as away from zeros. -/
theorem contMDiffAt_of_continuous_square {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {f : M → ℂ} {q : M}
    (hc : ∀ᶠ b in 𝓝 q, ContinuousAt f b)
    (hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun b => f b^2) q) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f q := by
  let e := chartAt ℂ q
  have member : e q∈e.target := e.map_source (mem_chart_source ℂ q)
  have continuousInv : ContinuousAt e.symm (e q) := e.symm.continuousAt member
  have onChart : ∀ᶠ z in 𝓝 (e q), ContinuousAt f (e.symm z) :=
    continuousInv.eventually (by simpa only [e.left_inv (mem_chart_source ℂ q)] using hc)
  have chartContinuous : ∀ᶠ z in 𝓝 (e q), ContinuousAt (fun w => f (e.symm w)) z := by
    filter_upwards [onChart,e.open_target.mem_nhds member] with z hz hz'
    exact hz.comp (e.symm.continuousAt hz')
  have squareChart : ContDiffAt ℂ ω (fun z => f (e.symm z)^2) (e q) := by
    simpa only [mfld_simps,Function.comp_def,contDiffWithinAt_univ,e] using
      (contMDiffAt_iff.mp hs).2
  have analytic := analyticAt_of_continuous_square chartContinuous squareChart.analyticAt
  apply contMDiffAt_iff.mpr
  refine ⟨hc.self_of_nhds,?_⟩
  simpa only [mfld_simps,Function.comp_def,contDiffWithinAt_univ,e] using analytic.contDiffAt

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.contMDiffAt_of_continuous_square
