import TwoAxisHelicoid.PaperSpinPartialChartOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Y Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
structure SpinTwoPointChartSign (c:PartialDiffeomorph Rp Rp X Y ∞) (a b:X):Prop where
  first:a∈c.source
  second:b∈c.source
  product:0<spinPartialJac c a*spinPartialJac c b

theorem spinPartialJac_trans (c:PartialDiffeomorph Rp Rp X Y ∞) (d:PartialDiffeomorph Rp Rp Y Z ∞) {x:X} (cx:x∈c.source) (dx:c x∈d.source):
    spinPartialJac (c.trans d) x=spinPartialJac d (c x)*spinPartialJac c x:=
  spinPlaneDet_comp x ((d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds dx)).mdifferentiableAt (by simp))
    ((c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds cx)).mdifferentiableAt (by simp))

theorem SpinTwoPointChartSign.comp {c:PartialDiffeomorph Rp Rp X Y ∞} {d:PartialDiffeomorph Rp Rp Y Z ∞} {a b:X}
    (f:SpinTwoPointChartSign c a b) (g:SpinTwoPointChartSign d (c a) (c b)):SpinTwoPointChartSign (c.trans d) a b:=by
  refine ⟨⟨f.first,g.first⟩,⟨f.second,g.second⟩,?_⟩
  rw [spinPartialJac_trans c d f.first g.first,spinPartialJac_trans c d f.second g.second]
  calc 0 < (spinPartialJac d (c a)*spinPartialJac d (c b))*(spinPartialJac c a*spinPartialJac c b):=mul_pos g.product f.product
       _ = _ := by ring

theorem spinChartSignsInSet [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] {c:PartialDiffeomorph Rp Rp X Y ∞} {K:Set X}
    (conn:IsPreconnected K) (src:K⊆c.source) {a b:X} (ma:a∈K) (mb:b∈K):SpinTwoPointChartSign c a b:=
  ⟨src ma,src mb,spinPartialJac_product c conn src ma mb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoPointChartSign.comp
