import TwoAxisHelicoid.PaperAllHeightComponentsOpen
import TwoAxisHelicoid.PaperEachWholeActualGenericHighPlaneComponentIsAClosedEmbeddedProperLineInThreeSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology

/-- Every connected component of an exact physical plane section is
open in the section, including at critical heights of any multiplicity. -/
theorem each_actual_horizontal_plane_of_the_original_surface_has_open_connected_components
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M)(c:ℝ):
    let L:={p:M|(p:E3) 2=c}
    ∀p:L,IsOpen (connectedComponent p):=by
  obtain ⟨s,hs⟩:=raw
  let X:=coordinateToEuclidean ∘ s.position
  have ei:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let F:HelicoidSpatialFrame:=⟨ContinuousLinearEquiv.refl ℝ _,fun _ _=>rfl,0⟩
  let h:=fun q:s.carrier=>F.homeo (s.position q) 2
  have realq(q:s.carrier):h q=(j q:E3) 2:=by change 0+s.position q 2=s.position q 2; simp
  intro L p
  let A:=h ⁻¹' {c}
  let k:A ≃ₜL:=j.subtype (fun q=>by change h q=c ↔ (j q:E3) 2=c;rw [realq])
  let q:=k.symm p
  have eq:connectedComponent p=k.symm ⁻¹' connectedComponent q:=by
    ext z
    constructor
    · exact fun mem=>k.symm.continuous.mapsTo_connectedComponent p mem
    · intro mem
      have near:=k.continuous.mapsTo_connectedComponent q mem
      simpa only [q,Homeomorph.apply_symm_apply] using near
  rw [eq]
  exact (s.all_height_components_open F c q).preimage k.symm.continuous

/-- If a level has infinitely many components and each component is
open, all but finitely many components miss any one prescribed compact
set. The whole components escape, including their two ends. -/
theorem infinitely_many_whole_open_components_avoid_each_prescribed_compact_set
    {T:Type*}[TopologicalSpace T](op:∀p:T,IsOpen (connectedComponent p))
    (many:(range (connectedComponent:T→Set T)).Infinite)(K:Set T)(ck:IsCompact K):
    {C:Set T | C∈range (connectedComponent:T→Set T) ∧ Disjoint C K}.Infinite:=by
  classical
  obtain ⟨s,cv⟩:=ck.elim_finite_subcover connectedComponent op (fun x _=>mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  have fin:((connectedComponent:T→Set T) '' (s:Set T)).Finite:=s.finite_toSet.image _
  apply (many.sdiff fin).mono
  rintro C ⟨⟨p,rfl⟩,survives⟩
  refine ⟨mem_range_self p,Set.disjoint_left.mpr ?_⟩
  intro z member zk
  obtain ⟨q,bel⟩:=mem_iUnion.mp (cv zk)
  obtain ⟨qs,zq⟩:=mem_iUnion.mp bel
  exact survives ⟨q,qs,(connectedComponent_eq zq).trans (connectedComponent_eq member).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_horizontal_plane_of_the_original_surface_has_open_connected_components
#print axioms TwoAxisHelicoid.Paper.infinitely_many_whole_open_components_avoid_each_prescribed_compact_set
