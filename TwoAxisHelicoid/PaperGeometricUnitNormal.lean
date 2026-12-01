import TwoAxisHelicoid.PaperNormalParameters
import TwoAxisHelicoid.PaperImmersionComplexStructure
import TwoAxisHelicoid.PaperStandardPosition

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An actual continuous unit normal field of an embedded surface.
Normality is tested against genuine differentiable ambient parameters
whose images lie locally in the surface. No complex atlas, conformal
end, curvature estimate, or normal asymptotic is included. -/
structure IsGeometricUnitNormalField (M:Set E3) (N:E3 → E3) : Prop where
  continuous:ContinuousOn N M
  unit:∀ x∈M,‖N x‖=1
  perpendicular:∀ (X:ℂ → E3) (z:ℂ) (D:ℂ →L[ℝ] E3),HasFDerivAt X D z →
    (∀ᶠ w in 𝓝 z,X w∈M) → ∀ v:ℂ,⟪D v,N (X z)⟫=0

theorem geometricUnitNormal_of_induced {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (continuous:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    IsGeometricUnitNormalField M N :=
  ⟨continuous,unit,fun _ _ _ hd inside v=>paper_parameter_normal hM hS continuous unit hd inside v⟩

theorem isComplexStructureOf_congr_normal {M:Set E3} {N N':E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (same:∀ x∈M,N' x=N x) : IsComplexStructureOf M N' S := by
  refine ⟨hS.1,?_⟩
  intro c hc z hz
  obtain ⟨D,hd,h1,ho,hl,a,ha,hor⟩:=hS.2 c hc z hz
  exact ⟨D,hd,h1,ho,hl,a,ha,by rw [same _ (c.symm z).property];exact hor⟩

/-- On a connected actual surface, two given continuous unit normals
have one common global sign. The second field is assumed normal only
in the ordinary geometric sense; no atlas is presumed for it. -/
theorem geometric_unit_normal_global_sign {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N₀ N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N₀ S)
    (continuous:ContinuousOn N₀ M) (unit:∀ x∈M,‖N₀ x‖=1)
    (normal:IsGeometricUnitNormalField M N) :
    (∀ x∈M,N x=N₀ x) ∨ (∀ x∈M,N x= -N₀ x) := by
  let _:=S
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean∘s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let _ : ConnectedSpace M:=j.surjective.connectedSpace j.continuous
  have choices (x:M):N x=N₀ x ∨ N x= -N₀ x := by
    let c:=chartAt ℂ x
    let z:=c x
    have hz:z∈c.target:=c.map_source (mem_chart_source ℂ x)
    obtain ⟨D,hd,_,_,_,_⟩:=hS.2 c (chart_mem_atlas ℂ x) z hz
    have mapped:∀ᶠ w in 𝓝 z,(c.symm w:E3)∈M:=Eventually.of_forall fun w=>(c.symm w).property
    have pn:=normal.perpendicular (fun w=>(c.symm w:E3)) z D hd mapped
    have p₀:=fun v=>paper_parameter_normal ⟨s,hs⟩ hS continuous unit hd mapped v
    have center:c.symm z=x:=c.left_inv (mem_chart_source ℂ x)
    rw [center] at pn p₀
    have reg:=(paper_induced_atlas_harmonic ⟨s,hs⟩ hS continuous unit c (chart_mem_atlas ℂ x)).1 z hz
    have dc:=surfaceCartesianEquiv.hasFDerivAt.comp z hd
    change HasFDerivAt ((fun y:M=>WithLp.ofLp (y:E3))∘c.symm)
      (surfaceCartesianEquiv.toContinuousLinearMap.comp D) z at dc
    have inj:Function.Injective D := by
      intro v w eq
      apply reg.2
      rw [dc.fderiv]
      exact congrArg surfaceCartesianEquiv eq
    exact regular_plane_unit_normal_choices inj (unit _ x.property) (normal.unit _ x.property) p₀ pn
  let P:Set M:={x|N x=N₀ x}
  have cn:Continuous (fun x:M=>N x):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  have c₀:Continuous (fun x:M=>N₀ x):=continuousOn_iff_continuous_domRestrict.mp continuous
  have complement:Pᶜ={x:M|N x= -N₀ x} := by
    ext x
    change (¬ N x=N₀ x) ↔ N x= -N₀ x
    constructor
    · exact fun hn=>(choices x).resolve_left hn
    · intro neg pos
      have h:=congrArg (fun v:E3=>⟪N₀ x,v⟫) (pos.symm.trans neg)
      rw [inner_neg_right,real_inner_self_eq_norm_sq,unit _ x.property,one_pow] at h
      norm_num at h
  have clopen:IsClopen P:=⟨isClosed_eq cn c₀,isClosed_compl_iff.mp (by
    rw [complement];exact isClosed_eq cn c₀.neg)⟩
  by_cases some:P.Nonempty
  · have all:P=univ:=clopen.eq_univ some
    exact Or.inl (fun x hx=>show (⟨x,hx⟩:M)∈P from all ▸ mem_univ _)
  · right
    intro x hx
    exact (choices ⟨x,hx⟩).resolve_left (fun h=>some ⟨⟨x,hx⟩,h⟩)

/-- An actual geometric unit normal of a standard-position surface has
an induced complex atlas. One existing induced orientation is obtained
from the proved standard classification, then the normal's global sign
selects that atlas or its conjugate. This is the acyclic proof order
already used for the full normal-form existence theorem. -/
theorem standard_geometric_unit_normal_has_induced_atlas {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    (normal:IsGeometricUnitNormalField M N) :
    ∃ S:ChartedSpace ℂ M,IsComplexStructureOf M N S := by
  obtain ⟨κ,hκ,eq⟩:=standard_eq_scaled_model standard
  have marking:HasComplexMarking M:=eq.symm ▸ complexMarking_of_modelMarking (model_marking κ hκ)
  obtain ⟨N₀,S,continuous,unit,hS,_⟩:=marking
  rcases geometric_unit_normal_global_sign standard.1.1 hS continuous unit normal with pos|neg
  · exact ⟨S,isComplexStructureOf_congr_normal hS pos⟩
  · exact ⟨paperConjugateAtlas S,isComplexStructureOf_congr_normal (isComplexStructureOf_opposite hS) neg⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometric_unit_normal_global_sign
#print axioms TwoAxisHelicoid.Paper.standard_geometric_unit_normal_has_induced_atlas
