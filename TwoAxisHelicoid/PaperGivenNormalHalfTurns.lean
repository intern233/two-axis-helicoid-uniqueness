import TwoAxisHelicoid.PaperNormalParameters

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Both actual Schwarz half-turns reverse every specified continuous
unit normal of the induced complex surface. -/
theorem paper_given_normal_half_turns {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    (horizontal:x1Axis⊆M) (vertical:x3Axis⊆M) :
    (∀ x∈M,∀ y∈M,WithLp.ofLp y=halfTurnX (WithLp.ofLp x) →
      WithLp.ofLp (N y)= -halfTurnX (WithLp.ofLp (N x))) ∧
    (∀ x∈M,∀ y∈M,WithLp.ofLp y=halfTurnZ (WithLp.ofLp x) →
      WithLp.ofLp (N y)= -halfTurnZ (WithLp.ofLp (N x))) := by
  let _:=S
  obtain ⟨s,hs⟩:=hM
  let C:=surfaceCartesianEquiv
  have emb:IsEmbedding (coordinateToEuclidean∘s.position):=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : ConnectedSpace M:=j.surjective.connectedSpace j.continuous
  let F:M → Fin 3 → ℝ:=fun x => WithLp.ofLp (x:E3)
  let n:M → Fin 3 → ℝ:=fun x => WithLp.ofLp (N x)
  have embedded:IsEmbedding F:=C.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have cn:Continuous n:=C.continuous.comp (continuousOn_iff_continuous_domRestrict.mp normal)
  have un (x:M):n x ⬝ᵥ n x=1 := by
    rw [← inner_eq_dot,real_inner_self_eq_norm_sq,unit _ x.property,one_pow]
  have reg (x:M):RegularImmersionChart F (chartAt ℂ x):=
    (paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal unit (chartAt ℂ x) (chart_mem_atlas ℂ x)).1
  have perp (x:M) (v:ℂ):fderiv ℝ (F∘(chartAt ℂ x).symm) (chartAt ℂ x x) v ⬝ᵥ n x=0 := by
    have h:=paper_induced_chart_normal_perpendicular hS (chartAt ℂ x) (chart_mem_atlas ℂ x)
      (chartAt ℂ x x) ((chartAt ℂ x).map_source (mem_chart_source ℂ x)) v
    simpa only [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using h
  obtain ⟨f,g,_,_,_,_,mf,mg,_⟩:=paper_induced_schwarz ⟨s,hs⟩ hS normal unit horizontal vertical
  have sym (x:M):halfTurnX (F x)∈range F ∧ halfTurnZ (F x)∈range F:=
    ⟨⟨f x,mf x⟩,⟨g x,mg x⟩⟩
  have hx (r:ℝ):(![r,0,0]:Fin 3 → ℝ)∈range F:=
    ⟨⟨coordinateToEuclidean ![r,0,0],horizontal ⟨r,rfl⟩⟩,rfl⟩
  have hz (r:ℝ):(![0,0,r]:Fin 3 → ℝ)∈range F:=
    ⟨⟨coordinateToEuclidean ![0,0,r],vertical ⟨r,rfl⟩⟩,rfl⟩
  obtain ⟨sx,sz⟩:=embedded_coordinate_half_turn_normal_signs embedded (chartAt ℂ)
    (mem_chart_source ℂ) (fun x => (reg x _ ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).1)
    (fun x => (reg x _ ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).2)
    cn un perp sym hx hz
  exact ⟨fun x hx y hy h => sx ⟨x,hx⟩ ⟨y,hy⟩ h,
    fun x hx y hy h => sz ⟨x,hx⟩ ⟨y,hy⟩ h⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_normal_half_turns
