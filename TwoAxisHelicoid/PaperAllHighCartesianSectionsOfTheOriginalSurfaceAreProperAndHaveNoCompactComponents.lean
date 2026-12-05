import TwoAxisHelicoid.PaperEveryPlaneNoncompactComponent
import TwoAxisHelicoid.PaperProperRotation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology

/-- In each actual Cartesian coordinate every sufficiently high or low
plane section of the original surface is proper and all its components
are noncompact, including critical levels. -/
theorem every_sufficiently_high_original_cartesian_level_is_proper_with_no_compact_component
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M)(k:Fin 3):
    ∃D:ℝ,∀c:ℝ,D < |c| → let T:={p:M|(p:E3) k=c}
      IsProperMap (fun p:T=>(p.val:E3)) ∧ ∀p:T,¬IsCompact (connectedComponent p):=by
  obtain ⟨s,hs⟩:=raw
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let R:E3≃ₗᵢ[ℝ]E3:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k (2:Fin 3))
  have slot(v:E3):(R v) 2=v k:=by change v ((Equiv.swap k (2:Fin 3)).symm 2)=v k;simp
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  let h:=fun q:s.carrier=>F.homeo (s.position q) 2
  have same(q:s.carrier):h q=(j q:E3) k:=by
    change (0+paperRotationCoordinates R (s.position q)) 2=_
    rw [zero_add];exact slot (X q)
  have hc:Continuous h:=(continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨K,ck,core⟩:=s.compact_core_meets_all_compact_height_components
  obtain ⟨D,bd⟩:=isBounded_iff_forall_norm_le.mp (ck.image hc).isBounded
  refine ⟨D,?_⟩
  intro c high T
  have cl:IsClosed T:=isClosed_singleton.preimage ((_root_.PiLp.continuous_apply 2 _ k).comp continuous_subtype_val)
  have closedM:IsClosed M:=hs ▸ emb.isClosed_range
  refine ⟨(closedM.isClosedEmbedding_subtypeVal.comp cl.isClosedEmbedding_subtypeVal).isProperMap,?_⟩
  let A:=h ⁻¹' {c}
  let e:A≃ₜT:=j.subtype (fun q=>by change h q=c ↔ (j q:E3) k=c;rw [same])
  intro p cp
  have agree:e.symm '' connectedComponent p=connectedComponent (e.symm p):=by
    apply (e.symm.continuous.image_connectedComponent_subset p).antisymm
    intro q hq
    have eq:=e.continuous.mapsTo_connectedComponent (e.symm p) hq
    exact ⟨e q,by simpa only [e.apply_symm_apply] using eq,e.symm_apply_apply _⟩
  have compact:IsCompact (connectedComponent (e.symm p)):=agree ▸ cp.image e.symm.continuous
  obtain ⟨q,_,qK⟩:=core F c (e.symm p) compact
  have val:h q.val=c:=q.property
  have bound:=bd _ (mem_image_of_mem h qK)
  rw [val,Real.norm_eq_abs] at bound
  exact high.not_ge bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_high_original_cartesian_level_is_proper_with_no_compact_component
