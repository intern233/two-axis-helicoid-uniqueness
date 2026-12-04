import TwoAxisHelicoid.PaperSpinMarkedChartChain
import TwoAxisHelicoid.PaperSpinCoordinateCoefficientUnit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Bundle Function
open scoped Topology ContDiff Manifold SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- Change of chart for the actual complex-linear pullback of a covector by a
smooth marking between the two surfaces. -/
theorem spinMark_pull_arbitrary_charts (f:Y→Z) (e:OpenPartialHomeomorph Y ℂ) (d:OpenPartialHomeomorph Z ℂ)
    (he:e∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Z)
    (z:ℂ) (hz:z∈e.target) (hy:f (e.symm z)∈d.source)
    (hf:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f (e.symm z)) (η:∀ y:Z,SurfaceCanonicalFiber y) :
    nativePunctureFormCoefficient (fun y=>spinMarkCotangentPull f y (η (f y))) e z =
      nativePunctureFormCoefficient η d (d (f (e.symm z))) *
        spinMarkDz (fderiv ℝ (d ∘ f ∘ e.symm) z) := by
  let x:=f (e.symm z)
  let V : ℂ:=mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z (1:ℂ)
  let U : ℂ:=mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (d x) (1:ℂ)
  let D:ℂ→L[ℂ]ℂ:=mfderiv 𝓘(ℂ) 𝓘(ℂ) d x
  let L:=spinMarkDerivative f (e.symm z)
  have back:d.symm (d x)=x:=d.left_inv hy
  have u:=spin_chart_inverse_unit hd (d.map_source hy)
  change (show ℂ→L[ℂ]ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm (d x))) U=1 at u
  rw [back] at u
  have inv:D 1*U=1:=(spinMark_line_scalar D U).symm.trans u
  have eq:=spinMark_arbitrary_charts f e d he hd z hz hy hf
  change spinMarkDz (fderiv ℝ (d ∘ f ∘ e.symm) z) =D 1*spinMarkDz L*V at eq
  change η x (spinMarkDz L*V)=η (d.symm (d x)) U * _
  rw [back,eq]
  let ξ:ℂ→L[ℂ]ℂ:=η x
  change ξ (spinMarkDz L*V)=ξ U*(D 1*spinMarkDz L*V)
  rw [spinMark_line_scalar ξ (spinMarkDz L*V),spinMark_line_scalar ξ U]
  linear_combination (norm:=ring) -(spinMarkDz L*V*ξ 1)*inv

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_pull_arbitrary_charts
