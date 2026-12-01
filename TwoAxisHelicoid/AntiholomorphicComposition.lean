import TwoAxisHelicoid.OriginalSurfaceSchwarz

noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1400000

theorem AntiholomorphicInSurfaceCharts.comp_contMDiff {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ,ℂ) ω Y]
    {f g : Y → Y} (hf : AntiholomorphicInSurfaceCharts f)
    (hg : AntiholomorphicInSurfaceCharts g) (cf : Continuous f) (cg : Continuous g) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (f ∘ g) := by
  intro x
  let a:=chartAt ℂ x
  let b:=chartAt ℂ (g x)
  let c:=chartAt ℂ (f (g x))
  have hx : x∈a.source:=mem_chart_source ℂ x
  have hy : g x∈b.source:=mem_chart_source ℂ (g x)
  have hz : f (g x)∈c.source:=mem_chart_source ℂ (f (g x))
  have ha:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ x)
  have hb:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ (g x))
  have hc:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ (f (g x)))
  have ag:=hg a b ha hb x hx hy
  let u:=fun z : ℂ => conj (b (g (a.symm z)))
  have au : AnalyticAt ℂ u (a x) := by
    simpa only [Function.comp_def,starRingEnd_self_apply] using reflected_analytic_germ ag
  have ux : u (a x)=conj (b (g x)) := by dsimp only [u];rw [a.left_inv hx]
  have af : AnalyticAt ℂ (c ∘ f ∘ b.symm ∘ conj) (u (a x)) := by
    rw [ux]
    exact hf b c hb hc (g x) hy hz
  have combined:=af.comp au
  have eq : (c ∘ f ∘ b.symm ∘ conj) ∘ u=ᶠ[𝓝 (a x)] c ∘ (f ∘ g) ∘ a.symm := by
    have tx : Tendsto (g ∘ a.symm) (𝓝 (a x)) (𝓝 (g x)) := by
      simpa only [a.left_inv hx] using cg.continuousAt.tendsto.comp
        (a.symm.continuousAt (a.map_source hx)).tendsto
    filter_upwards [tx.eventually (b.open_source.mem_nhds hy)] with z hz
    change g (a.symm z)∈b.source at hz
    change c (f (b.symm (conj (conj (b (g (a.symm z)))))))=c (f (g (a.symm z)))
    rw [starRingEnd_self_apply,b.left_inv hz]
  have result:=combined.congr eq
  apply contMDiffAt_iff.mpr
  exact ⟨(cf.comp cg).continuousAt,result.contDiffAt.contDiffWithinAt⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.AntiholomorphicInSurfaceCharts.comp_contMDiff
