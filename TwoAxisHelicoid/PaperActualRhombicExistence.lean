import TwoAxisHelicoid.PaperPhysicalReflectionCircle
import TwoAxisHelicoid.PaperRhombicMarkingExistence

/-! Definition-Proposition6.1(1), with the actual surface, its arbitrary
normal/induced atlas, and its given holomorphic puncture compactification. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

theorem paper_actual_rhombic_marking_exists {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    (horizontal : x1Axis⊆M) (vertical : x3Axis⊆M) :
    letI:=S
    ∀ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∃ (t : ℝ) (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
      (f g : M ≃ₜ M),
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm ∧
      J OnePoint.infty=0 ∧
      (∀ x,J (f.onePointCongr x)=rhombicHorizontalReflection ht (J x)) ∧
      (∀ x,J (g.onePointCongr x)=rhombicVerticalReflection ht (J x)) := by
  let _:=S
  let _:=hS.1
  let _ : LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ M
  intro E hE
  obtain ⟨f,g,mf,mg,af,ag,ivf,ivg,fixF,fixG,comm,_,_,_,_⟩ :=
    paper_definition_lemma_5_1 hM hS normal unit horizontal vertical E hE
  have connected:=paper_horizontal_reflection_connected horizontal f mf
  have ne:=paper_physical_reflections_distinct horizontal f g mf mg
  obtain ⟨s,hs⟩ := hM
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top:=j.symm.trans s.topologicalType
  let barTop:=top.onePointCongr.trans (punctureCompactification (0:PeriodTorus s.modelTorus))
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  obtain ⟨t,ht,J,hol,inv,zero,refF,refG⟩ := paper_rhombic_marking_exists s.modelTorus barTop
    OnePoint.infty f.onePointCongr g.onePointCongr af ag fixF fixG ivf ivg comm ne connected
  exact ⟨t,ht,J,f,g,mf,mg,hol,inv,zero,refF,refG⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_actual_rhombic_marking_exists
