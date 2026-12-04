import TwoAxisHelicoid.PaperRawGenericHeightCompactFrontier
import TwoAxisHelicoid.PaperHeightLevelDomains

namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology Manifold
noncomputable section

/-- The complement of a countable set of height values is attained in
every neighborhood of a point lacking a local height maximum. -/
theorem exists_regular_value_in_every_height_neighborhood {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {h : X → ℝ} (hc : Continuous h) {p : X}
    (maximum : ¬ IsLocalMax h p) {B : Set ℝ} (count : B.Countable)
    {V : Set X} (near : V ∈ 𝓝 p) : ∃ q ∈ V, h q ∉ B := by
  obtain ⟨U,⟨uo,pu,conn⟩,uv⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp near
  have inc : ∃ q ∈ U, h p < h q := by
    by_contra! all
    apply maximum
    filter_upwards [uo.mem_nhds pu] with q hq using all q hq
  obtain ⟨q,qu,lt⟩ := inc
  obtain ⟨t,ok,ht⟩ := (count.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr lt)
  obtain ⟨r,ru,hr⟩ := conn.isPreconnected.intermediate_value pu qu hc.continuousOn
    (show t ∈ Icc (h p) (h q) from ⟨ht.1.le,ht.2.le⟩)
  exact ⟨r,uv ru,hr ▸ ok⟩

/-- A single genuine compact core detects spatial frontier crossings for
every level, including critical values, in every orthogonal frame. -/
theorem raw_all_heights_cross_compact_region_frontiers (s : PaperSurface) :
    ∃ C : Set s.carrier, IsCompact C ∧ ∀ F : HelicoidSpatialFrame,
      ∀ b : ℝ, 0 < b → ∀ V : Set E3, IsCompact V →
        (∀ q : s.carrier, b • coordinateToEuclidean (s.position q) ∈ V → q ∉ C) →
        ∀ p : s.carrier, b • coordinateToEuclidean (s.position p) ∈ V →
          ∃ q : s.carrier, F.homeo (s.position q) 2 = F.homeo (s.position p) 2 ∧
            b • coordinateToEuclidean (s.position q) ∈ frontier V := by
  obtain ⟨C,cc,allF⟩ := raw_generic_heights_cross_compact_region_frontiers s
  refine ⟨C,cc,?_⟩
  intro F b bp V cv misses p pv
  obtain ⟨B,count,regular⟩ := allF F
  let h := fun q : s.carrier => F.homeo (s.position q) 2
  have hc : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let Y := fun q : s.carrier => b • coordinateToEuclidean (s.position q)
  have proper : IsProperMap Y := (Homeomorph.smulOfNeZero b bp.ne').isProperMap.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  let K := Y ⁻¹' frontier V
  have kc : IsCompact K := proper.isCompact_preimage (cv.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans_eq cv.isClosed.closure_eq))
  by_contra! absent
  have dis : h p ∉ h '' K := by
    rintro ⟨q,hq,eq⟩
    exact absent q eq hq
  have inside : Y p ∈ interior V := by
    by_contra no
    exact dis ⟨p,⟨subset_closure pv,no⟩,rfl⟩
  have near : Y ⁻¹' interior V ∩ h ⁻¹' (h '' K)ᶜ ∈ 𝓝 p :=
    inter_mem ((isOpen_interior.preimage proper.continuous).mem_nhds inside)
      (((kc.image hc).isClosed.isOpen_compl.preimage hc).mem_nhds dis)
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨r,hr,good⟩ := exists_regular_value_in_every_height_neighborhood hc
    (s.frame_height_no_local_max F p) count near
  obtain ⟨q,eq,hq⟩ := regular b bp V cv misses (h r) good r rfl (interior_subset hr.1)
  exact hr.2 ⟨q,hq,eq⟩
end
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.raw_all_heights_cross_compact_region_frontiers

