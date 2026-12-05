import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.HarmonicTangentLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace Laplacian
open scoped ContDiff Manifold RealInnerProductSpace
/-- Each actual maximal holomorphic coordinate for the prescribed original
complex structure realizes the physical inclusion as a harmonic map into E³. -/
theorem original_holomorphic_parameter_has_harmonic_physical_position
    {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3}
    (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M):
    ∀z∈d.target,HarmonicAt (fun w:ℂ=>(d.symm w:E3)) z:=by
  let _:=S
  let _:=hS.1
  let F(q:M):Fin 3→ℝ:=WithLp.ofLp (q:E3)
  have ch:∀d∈atlas ℂ M,HarmonicImmersionChart F d:=by
    intro e he z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hM hS normal.continuous normal.unit e he
    exact ⟨fun b=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj b),(harm z hz).2,(reg z hz).2⟩
  have dom:=harmonic_immersion_chart_maximal ch hd
  intro z hz
  let Y:=F ∘ d.symm
  have all(w:ℂ)(hw:w∈d.target):∀j,HarmonicAt (fun p=>Y p j) w:=(dom w hw).1
  have ha(w:ℂ)(hw:w∈d.target):AnalyticAt ℝ Y w:=analyticAt_pi_iff.mpr fun j=>(_root_.HarmonicAt.analyticAt (all w hw j))
  have hY:HarmonicAt Y z:=⟨(ha z hz).contDiffAt,by
    filter_upwards [d.open_target.mem_nhds hz] with w hw
    exact harmonic_coordinate_laplacian_zero (all w hw)⟩
  exact hY.comp_CLM coordinateToEuclidean
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_holomorphic_parameter_has_harmonic_physical_position
