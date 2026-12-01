import TwoAxisHelicoid.PaperInducedConformalEnd
import TwoAxisHelicoid.PaperActualRhombicExistence

/-! The end used in5.1 and6.1 is constructed from the actual standard-position
surface and its given normal-induced complex structure. No holomorphic
compactification or model atlas is supplied as a hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

theorem paper_standard_compactified_schwarz {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∃ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
    letI:=compactifiedEndAtlas E
    ∃ f g : M ≃ₜ M,
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      let F:=f.onePointCongr
      let G:=g.onePointCongr
      AntiholomorphicInSurfaceCharts F ∧ AntiholomorphicInSurfaceCharts G ∧
      Function.Involutive F ∧ Function.Involutive G ∧
      F OnePoint.infty=OnePoint.infty ∧ G OnePoint.infty=OnePoint.infty ∧
      (∀ q,F (G q)=G (F q)) ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ G) ∧ Function.Involutive (F ∘ G) ∧
      (∀ q,F q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x1Axis) ∧
      (∀ q,G q=q ↔ q=OnePoint.infty ∨ ∃ x : M,q=(x:OnePoint M) ∧ (x:E3)∈x3Axis) := by
  let _:=S
  let _:=hS.1
  obtain ⟨E,hE,_,_⟩ := paper_standard_induced_conformal_end standard hS normal unit
  refine ⟨E,hE,?_⟩
  exact paper_definition_lemma_5_1 standard.1.1 hS normal unit standard.2.2.2.2 standard.2.2.2.1 E hE

theorem paper_standard_rhombic_marking_exists {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∃ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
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
  obtain ⟨E,hE,_,_⟩ := paper_standard_induced_conformal_end standard hS normal unit
  refine ⟨E,hE,?_⟩
  exact paper_actual_rhombic_marking_exists standard.1.1 hS normal unit standard.2.2.2.2 standard.2.2.2.1 E hE

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_standard_compactified_schwarz
#print axioms TwoAxisHelicoid.Paper.paper_standard_rhombic_marking_exists
