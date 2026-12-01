import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.OriginalSurfaceSchwarz

/-! Physical Schwarz reflections for EVERY specified unit normal and
its actual induced complex atlas, without assuming a normal form. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000

theorem paper_induced_schwarz {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    (horizontal : x1Axis⊆M) (vertical : x3Axis⊆M) :
    letI:=S
    ∃ f g : M ≃ₜ M, AntiholomorphicInSurfaceCharts f ∧ AntiholomorphicInSurfaceCharts g ∧
      Function.Involutive f ∧ Function.Involutive g ∧
      (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) ∧
      (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) ∧
      (∀ x,f (g x)=g (f x)) := by
  let _:=S
  let _:=hS.1
  obtain ⟨s,hs⟩ := hM
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : ConnectedSpace M:=j.surjective.connectedSpace j.continuous
  let F : M → Fin 3 → ℝ:=fun x => WithLp.ofLp (x:E3)
  have clM : IsClosed M := hs ▸ emb.isClosed_range
  have cl : IsClosedEmbedding F := C.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal unit d hd
    exact ⟨fun k => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have ax (r : ℝ) : (![r,0,0] : Fin 3 → ℝ)∈range F :=
    ⟨⟨coordinateToEuclidean ![r,0,0],horizontal ⟨r,rfl⟩⟩,rfl⟩
  have az (r : ℝ) : (![0,0,r] : Fin 3 → ℝ)∈range F :=
    ⟨⟨coordinateToEuclidean ![0,0,r],vertical ⟨r,rfl⟩⟩,rfl⟩
  obtain ⟨f,antiF,invF,moveF⟩ := horizontal_schwarz_on_original_surface cl charts ax
  obtain ⟨g,antiG,invG,moveG⟩ := vertical_schwarz_on_original_surface cl charts az
  refine ⟨f,g,antiF,antiG,invF,invG,moveF,moveG,?_⟩
  intro x
  apply cl.injective
  rw [moveF,moveG,moveG,moveF]
  ext k
  fin_cases k <;> rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_induced_schwarz
