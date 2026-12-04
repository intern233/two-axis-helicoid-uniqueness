import TwoAxisHelicoid.PaperSpinMarkedTimeSquares
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff Manifold Topology SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem spin_real_smooth_via_charts (f:Y→Z) (d:OpenPartialHomeomorph Y ℂ) (e:OpenPartialHomeomorph Z ℂ)
    (hd:d∈IsManifold.maximalAtlas Cp ω Y) (he:e∈IsManifold.maximalAtlas Cp ω Z) {x:Y}
    (hx:x∈d.source) (hy:f x∈e.source) (hcont:ContinuousAt f x)
    (localRead:ContDiffAt ℝ ∞ (e ∘ f ∘ d.symm) (d x)) : ContMDiffAt Rp Rp ∞ f x := by
  let g:=e ∘ f ∘ d.symm
  have on:g (d x)=e (f x):=by dsimp [g];rw [d.left_inv hx]
  have read:=localRead.contMDiffAt.comp x (spinComplexChart_smoothReal (contMDiffAt_of_mem_maximalAtlas hd hx))
  have inv:=spinComplexChart_smoothReal (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy))
  have inv' : ContMDiffAt Rp Rp ∞ e.symm (g (d x)) := on ▸ inv
  apply (inv'.comp x read).congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds hx,hcont (e.open_source.mem_nhds hy)] with y yd ye
  change f y=e.symm (e (f (d.symm (d y))))
  rw [d.left_inv yd,e.left_inv ye]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_real_smooth_via_charts
