import TwoAxisHelicoid.RawPublishedConformalPoleReduction
import TwoAxisHelicoid.PlacedHelicoidFrame

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped Topology Manifold ContDiff

/-- The compactification and the two pole orders in Theorem 1.1 of
Bernstein–Breiner, measured in the spatial frame selected by that theorem. -/
structure CompactDoublePoleModel {M : Type*} [TopologicalSpace M] (X : M → Fin 3 → ℝ) where
  model : Type
  [topology : TopologicalSpace model]
  [separated : T2Space model]
  [compact : CompactSpace model]
  [charts : ChartedSpace ℂ model]
  [manifold : IsManifold 𝓘(ℂ,ℂ) ω model]
  point : model
  marking : M ≃ₜ {q : model // q≠point}
  spatial : model → Fin 3 → ℝ
  agrees : ∀ x, spatial (marking x).1=X x
  isothermal : IsothermalAwayFromPoint spatial point
  frame : HelicoidSpatialFrame
  chart : OpenPartialHomeomorph model ℂ
  holomorphic : chart∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω model
  end_mem : point∈chart.source
  centered : chart point=0
  height : MeromorphicAt (fun z => immersionComplexCoefficient (frame.homeo ∘ spatial ∘ chart.symm) z 2) 0
  heightOrder : meromorphicOrderAt (fun z => immersionComplexCoefficient (frame.homeo ∘ spatial ∘ chart.symm) z 2) 0= -2
  gauss : MeromorphicAt (immersionGaussLogDerivative (frame.homeo ∘ spatial ∘ chart.symm)) 0
  gaussOrder : meromorphicOrderAt (immersionGaussLogDerivative (frame.homeo ∘ spatial ∘ chart.symm)) 0= -2

attribute [instance] CompactDoublePoleModel.topology CompactDoublePoleModel.separated CompactDoublePoleModel.compact
  CompactDoublePoleModel.charts CompactDoublePoleModel.manifold

noncomputable def PublishedConformalPoleModel.compactDoublePoles {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (A : PublishedConformalPoleModel X) : CompactDoublePoleModel X where
  model := A.model
  point := A.point
  marking := A.marking
  spatial := A.spatial
  agrees := A.agrees
  isothermal := A.isothermal
  frame := ⟨A.frame.toContinuousLinearEquiv,A.orthogonal,A.offset⟩
  chart := A.chart
  holomorphic := A.holomorphic
  end_mem := A.end_mem
  centered := A.centered
  height := A.height
  heightOrder := A.heightOrder
  gauss := A.gauss
  gaussOrder := A.gaussOrder

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.PublishedConformalPoleModel.compactDoublePoles
