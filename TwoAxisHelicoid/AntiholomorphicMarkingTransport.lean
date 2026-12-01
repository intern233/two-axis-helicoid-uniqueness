import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.PointedTorusUniformization
import TwoAxisHelicoid.TorusAntiholomorphicLifts

/-! Antiholomorphic maps are transported through actual biholomorphisms;
the quotient-torus local lifts are derived from genuine manifold charts. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1600000

theorem biholomorphic_chart_pullback {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace ℂ Y] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ,ℂ) ω Y] [IsManifold 𝓘(ℂ,ℂ) ω Z]
    (J : Y ≃ₜ Z) (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J)
    (inv : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm)
    (d : OpenPartialHomeomorph Z ℂ) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω Z) :
    J.toOpenPartialHomeomorph.trans d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω Y := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    exact ((contMDiffAt_of_mem_maximalAtlas hd hx.2).comp x (hol x)).contMDiffWithinAt
  · intro z hz
    exact ((inv (d.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hd hz.1)).contMDiffWithinAt

theorem AntiholomorphicInSurfaceCharts.biholomorphic_conjugate {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace ℂ Y] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ,ℂ) ω Y] [IsManifold 𝓘(ℂ,ℂ) ω Z]
    {f : Y → Y} (hf : AntiholomorphicInSurfaceCharts f)
    (J : Y ≃ₜ Z) (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J)
    (inv : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm) :
    AntiholomorphicInSurfaceCharts (J ∘ f ∘ J.symm) := by
  intro a b ha hb x hx hfx
  let e:=J.toOpenPartialHomeomorph.trans a
  let d:=J.toOpenPartialHomeomorph.trans b
  have src : J.symm x∈e.source := ⟨mem_univ _,by
    change J (J.symm x)∈a.source
    rwa [J.apply_symm_apply]⟩
  have dst : f (J.symm x)∈d.source := ⟨mem_univ _,hfx⟩
  have h:=hf e d (biholomorphic_chart_pullback J hol inv a ha)
    (biholomorphic_chart_pullback J hol inv b hb) (J.symm x) src dst
  change AnalyticAt ℂ (b ∘ J ∘ f ∘ J.symm ∘ a.symm ∘ conj)
    (conj (a (J (J.symm x)))) at h
  rw [J.apply_symm_apply] at h
  exact h

theorem AntiholomorphicInSurfaceCharts.torusAntiholomorphic {L : PeriodPair}
    {f : PeriodTorus L → PeriodTorus L} (hf : AntiholomorphicInSurfaceCharts f)
    (cf : Continuous f) : TorusAntiholomorphic L L f := by
  intro z
  let π:=periodTorusProjection L
  let q:=π z
  let a:=chartAt ℂ q
  let b:=chartAt ℂ (f q)
  have qa : q∈a.source:=mem_chart_source ℂ q
  have qb : f q∈b.source:=mem_chart_source ℂ (f q)
  have ha:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ q)
  have hb:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ (f q))
  let v:=a ∘ π
  have av : AnalyticAt ℂ v z :=
    ((contMDiffAt_of_mem_maximalAtlas ha qa).comp z (periodTorusProjection_contMDiff L z)).contDiffAt.analyticAt
  let w:=conj ∘ v ∘ conj
  have wz : w (conj z)=conj (a q) := by dsimp only [w,v,Function.comp_apply];rw [starRingEnd_self_apply]
  let G:=(b ∘ f ∘ a.symm ∘ conj) ∘ w
  have ah : AnalyticAt ℂ (b ∘ f ∘ a.symm ∘ conj) (w (conj z)) := by
    rw [wz]
    exact hf a b ha hb q qa qb
  refine ⟨G,ah.comp (reflected_analytic_germ av),?_⟩
  have nearA:=((periodTorusProjection_contMDiff L).continuous.continuousAt (x:=z)).eventually (a.open_source.mem_nhds qa)
  have nearB:=(cf.comp (periodTorusProjection_contMDiff L).continuous).continuousAt.eventually (b.open_source.mem_nhds qb)
  filter_upwards [nearA,nearB] with u hu hv
  change π ((b ∘ f ∘ a.symm ∘ conj) (conj (a (π (conj (conj u))))))=f (π u)
  rw [starRingEnd_self_apply]
  change π (b (f (a.symm (conj (conj (a (π u)))))))=f (π u)
  rw [starRingEnd_self_apply,a.left_inv hu]
  calc π (b (f (π u)))=b.symm (b (f (π u))) :=
      (congrFun (periodTorus_chart_symm_eq_projection L (f q)) _).symm
    _ = f (π u) := b.left_inv hv

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.AntiholomorphicInSurfaceCharts.biholomorphic_conjugate
#print axioms TwoAxisHelicoid.AntiholomorphicInSurfaceCharts.torusAntiholomorphic
