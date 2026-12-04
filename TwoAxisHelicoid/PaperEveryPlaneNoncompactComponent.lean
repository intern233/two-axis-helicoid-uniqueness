import TwoAxisHelicoid.PaperCompactComponentOpenNeighborhood
import TwoAxisHelicoid.PaperRawAllHeightFrontiers
import TwoAxisHelicoid.PaperRawCofinalPlaneSections

namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold
noncomputable section

/-- A proper embedded level with spatial crossings off a compact core has
no compact component disjoint from the core. -/
theorem compact_component_meets_core_of_spatial_crossings {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (f : X → E3) (emb : Topology.IsClosedEmbedding f)
    {C : Set E3} (cc : IsCompact C)
    (cross : ∀ V : Set E3, IsCompact V → Disjoint V C → ∀ p : X, f p ∈ V →
      ∃ q : X, f q ∈ frontier V) (p : X) (compact : IsCompact (connectedComponent p)) :
    ∃ q ∈ connectedComponent p, f q ∈ C := by
  classical
  by_contra! missing
  obtain ⟨A,ac,cl,pa,avoid⟩ := compact_clopen_neighborhood_of_compact_component p compact
    ((cc.isClosed.isOpen_compl).preimage emb.continuous) (fun q hq => missing q hq)
  let K := f '' A
  have kc : IsCompact K := ac.image emb.continuous
  have closedB : IsClosed (f '' Aᶜ) := emb.isClosedMap _ cl.isOpen.isClosed_compl
  obtain ⟨B,bo,kb,bc⟩ := exists_isOpen_superset_and_isCompact_closure kc
  let O := B ∩ Cᶜ ∩ (f '' Aᶜ)ᶜ
  have op : IsOpen O := (bo.inter cc.isClosed.isOpen_compl).inter closedB.isOpen_compl
  have ko : K ⊆ O := by
    intro y h
    obtain ⟨q,qa,rfl⟩ := h
    refine ⟨⟨kb ⟨q,qa,rfl⟩,avoid qa⟩,?_⟩
    rintro ⟨v,va,eq⟩
    exact va (emb.injective eq ▸ qa)
  obtain ⟨U,uo,ku,clU⟩ := kc.exists_isOpen_closure_subset (op.mem_nhdsSet.mpr ko)
  have cu : IsCompact (closure U) := bc.of_isClosed_subset isClosed_closure
    (fun y hy => subset_closure (clU hy).1.1)
  obtain ⟨q,front⟩ := cross (closure U) cu (disjoint_left.mpr fun _ h => (clU h).1.2) p
    (subset_closure (ku ⟨p,pa,rfl⟩))
  have fy := isClosed_closure.frontier_subset front
  have qa : q ∈ A := by
    by_contra out
    exact (clU fy).2 ⟨q,out,rfl⟩
  exact front.2 (interior_mono subset_closure (uo.interior_eq.symm ▸ ku ⟨q,qa,rfl⟩))

/-- A single compact core controls all compact components in all actual
height levels of a raw once-punctured torus, in every spatial frame. -/
theorem PaperSurface.compact_core_meets_all_compact_height_components (s : PaperSurface) :
    ∃ C : Set s.carrier, IsCompact C ∧ ∀ F : HelicoidSpatialFrame, ∀ c : ℝ,
      ∀ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c},
        IsCompact (connectedComponent p) → ∃ q ∈ connectedComponent p, q.1 ∈ C := by
  obtain ⟨C,cc,all⟩ := raw_all_heights_cross_compact_region_frontiers s
  refine ⟨C,cc,?_⟩
  intro F c
  let Z := fun q : s.carrier => coordinateToEuclidean (s.position q)
  have embZ : Topology.IsClosedEmbedding Z :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let h := fun q : s.carrier => F.homeo (s.position q) 2
  have hc : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let L := h ⁻¹' {c}
  have lc : IsClosed L := isClosed_singleton.preimage hc
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let : LocallyCompactSpace L := lc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let f : L → E3 := Z ∘ Subtype.val
  have emb : Topology.IsClosedEmbedding f := embZ.comp lc.isClosedEmbedding_subtypeVal
  intro p cp
  obtain ⟨q,pq,qc⟩ := compact_component_meets_core_of_spatial_crossings f emb (cc.image embZ.continuous)
    (by
      intro V vc dis r rv
      have miss (q : s.carrier) (hq : (1:ℝ) • coordinateToEuclidean (s.position q) ∈ V) : q ∉ C := by
        intro cq
        exact disjoint_left.mp dis (by simpa only [f,Z,Function.comp_apply,one_smul] using hq) ⟨q,cq,rfl⟩
      obtain ⟨t,eq,front⟩ := all F 1 zero_lt_one V vc miss r (by simpa only [f,Z,Function.comp_apply,one_smul] using rv)
      exact ⟨⟨t,eq.trans (show h r = c from r.property)⟩,by simpa only [f,Z,Function.comp_apply,one_smul] using front⟩) p cp
  obtain ⟨x,xc,eq⟩ := qc
  exact ⟨q,pq,embZ.injective eq ▸ xc⟩

/-- Every affine plane direction and every level, including all critical
values, has a noncompact connected component on the original paper surface. -/
theorem PaperSurface.every_plane_has_noncompact_height_component (s : PaperSurface)
    (F : HelicoidSpatialFrame) (c : ℝ) :
    ∃ p : (fun q : s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}, ¬ IsCompact (connectedComponent p) := by
  let h := fun q : s.carrier => F.homeo (s.position q) 2
  have hc : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let L := h ⁻¹' {c}
  have lc : IsClosed L := isClosed_singleton.preimage hc
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let : LocallyCompactSpace L := lc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C,cc,detect⟩ := s.compact_core_meets_all_compact_height_components
  apply exists_noncompact_component_of_compact_core (X:=L) _ (lc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage cc)
  · exact detect F c
  · intro all
    have im := all.image (continuous_subtype_val (p:=fun q:s.carrier => q ∈ L))
    rw [image_univ,Subtype.range_val] at im
    exact s.height_fiber_not_compact F c im
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.compact_core_meets_all_compact_height_components
#print axioms TwoAxisHelicoid.Paper.PaperSurface.every_plane_has_noncompact_height_component

