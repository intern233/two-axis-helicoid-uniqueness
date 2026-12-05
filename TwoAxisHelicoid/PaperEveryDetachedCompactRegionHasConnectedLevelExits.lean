import TwoAxisHelicoid.PaperEveryPlaneNoncompactComponent
import TwoAxisHelicoid.PaperCompactSliceComponentFrontier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- A single original compact core works for every linear height and every
disjoint compact material region. Even at a critical height the connected
slice of that very region through the prescribed point reaches its frontier. -/
theorem every_original_compact_region_off_one_fixed_core_has_connected_level_exits
    (s:PaperSurface):∃C:Set s.carrier,IsCompact C ∧ ∀F:HelicoidSpatialFrame,∀K:Set s.carrier,IsCompact K→Disjoint K C→
      ∀p∈K,let h:=fun q:s.carrier=>F.homeo (s.position q) 2
      ∃v∈frontier K,v∈connectedComponentIn ((h ⁻¹' {h p}) ∩ K) p:=by
  obtain ⟨C,cc,detect⟩:=s.compact_core_meets_all_compact_height_components
  refine ⟨C,cc,?_⟩
  intro F K ck away p pk h
  let _ : TopologicalSpace.MetrizableSpace s.carrier:=s.closedEmbedding.isEmbedding.metrizableSpace
  let _ : MetricSpace s.carrier:=TopologicalSpace.metrizableSpaceMetric s.carrier
  have hc:Continuous h:=(continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let S:=h ⁻¹' {h p}
  have ps:p∈S:=rfl
  obtain ⟨v,uv,front⟩:=compact_slice_component_reaches_frontier (isClosed_singleton.preimage hc) ck ps pk (by
    intro W cw sub near
    by_contra! no
    have skip:∀q:S,(q:s.carrier)∉frontier W:=fun q hit=>no _ hit q.property
    obtain ⟨small,within⟩:=compact_level_component_trapped_by_frontier id isProperMap_id h hc cw (⟨p,ps⟩:S)
      (mem_of_mem_nhds near) skip
    obtain ⟨q,hit,qc⟩:=detect F (h p) ⟨p,ps⟩ small
    exact Set.disjoint_left.mp away (sub (within q hit)) qc)
  refine ⟨v,front,?_⟩
  rw [connectedComponentIn_eq_image (show p∈S∩K from ⟨ps,pk⟩)]
  exact ⟨v,uv,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_compact_region_off_one_fixed_core_has_connected_level_exits

