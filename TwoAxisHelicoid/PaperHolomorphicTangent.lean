import TwoAxisHelicoid.PaperBiholomorphicImmersionCharts
import TwoAxisHelicoid.PaperHeightHodgeDifferential

/-! The complex structure of the actual normal field transports through
every holomorphic parametrization: multiplication by i is N cross v. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1600000

theorem paper_holomorphic_chart_tangent {M : Set E3} {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (unit : ∀ x∈M,‖N x‖=1)
    {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) ω T] :
    letI:=S
    ∀ X : T → M,ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X →
    ∀ c∈atlas ℂ T,∀ w∈c.target,∀ v : ℂ,
      cross3 (N (X (c.symm w)))
        (fderiv ℝ (fun y => (X (c.symm y):E3)) w v)=
        fderiv ℝ (fun y => (X (c.symm y):E3)) w (I*v) := by
  let _:=S
  let _:=hS.1
  intro X hX c hc w hw v
  let d:=chartAt ℂ (X (c.symm w))
  let u : ℂ → ℂ:=fun y => d (X (c.symm y))
  have hd : d∈atlas ℂ M := chart_mem_atlas ℂ _
  have src : X (c.symm w)∈d.source := mem_chart_source ℂ _
  have cm := IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) hc
  have dm := IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) hd
  have hu : AnalyticAt ℂ u w :=
    ((contMDiffAt_of_mem_maximalAtlas dm src).comp w
      (hX.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas cm hw))).contDiffAt.analyticAt
  have eq : (fun y => (X (c.symm y):E3)) =ᶠ[𝓝 w]
      (fun y => ((d.symm y:M):E3)) ∘ u := by
    have cont := hX.continuous.continuousAt.comp (c.continuousAt_symm hw)
    filter_upwards [cont.eventually (d.open_source.mem_nhds src)] with y hy
    exact congrArg (fun x : M => (x:E3)) (d.left_inv hy).symm
  obtain ⟨D,hD,_,orth,len,hor⟩ := hS.2 d hd (u w) (d.map_source src)
  have dn : d.symm (u w)=X (c.symm w) := d.left_inv src
  have hn : ‖N (d.symm (u w))‖=1 := unit _ (d.symm (u w)).2
  have hcomp := hD.comp w (hu.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [eq.fderiv_eq (𝕜:=ℝ),hcomp.fderiv]
  change cross3 (N (X (c.symm w))) (D (v*deriv u w))=D ((I*v)*deriv u w)
  rw [← dn,oriented_conformal_tangent_complex D hn orth len hor,mul_assoc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_holomorphic_chart_tangent
