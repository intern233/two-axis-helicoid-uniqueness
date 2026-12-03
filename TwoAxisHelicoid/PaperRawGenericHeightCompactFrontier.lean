import TwoAxisHelicoid.PaperHeightEndComponents
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A connected regular-level component entering a compact spatial region
must either hit its frontier or be trapped as a compact component therein. -/
theorem compact_level_component_trapped_by_frontier {M E:Type*} [TopologicalSpace M] [TopologicalSpace E]
    [T2Space E] (Y:M→E) (proper:IsProperMap Y) (h:M→ℝ) (hc:Continuous h)
    {V:Set E} (compact:IsCompact V) {c:ℝ} (p:h ⁻¹' {c}) (inside:Y p∈V)
    (noHit:∀ q:h ⁻¹' {c},Y q∉frontier V) :
    IsCompact (connectedComponent p) ∧ ∀ q∈connectedComponent p,Y q∈V := by
  let Z:=fun q:h ⁻¹' {c}=>Y q
  have cont:Continuous Z:=proper.continuous.comp continuous_subtype_val
  have closed:IsClosed V:=compact.isClosed
  have eq:Z ⁻¹' V=Z ⁻¹' interior V:=by
    ext q
    constructor
    · intro hq
      by_contra outside
      exact noHit q ⟨subset_closure hq,outside⟩
    · intro hq
      change Z q∈V
      exact interior_subset (show Z q∈interior V from hq)
  have cl:IsClopen (Z ⁻¹' V):=⟨closed.preimage cont,eq ▸ isOpen_interior.preimage cont⟩
  have clLevel:IsClosed (h ⁻¹' {c}):=isClosed_singleton.preimage hc
  have pr:IsProperMap Z:=proper.comp clLevel.isClosedEmbedding_subtypeVal.isProperMap
  have bounded:=cl.connectedComponent_subset inside
  exact ⟨(pr.isCompact_preimage compact).of_isClosed_subset isClosed_connectedComponent bounded,bounded⟩

/-- One fixed genuine core in a one-ended raw surface detects every
generic-level crossing inside a compact spatial region: if the region's
preimage avoids that core, the same height reaches its frontier. -/
theorem raw_generic_heights_cross_compact_region_frontiers (s:PaperSurface):
    ∃ C:Set s.carrier,IsCompact C ∧ ∀ F:HelicoidSpatialFrame,∃ B:Set ℝ,B.Countable ∧
      ∀ b:ℝ,0<b → ∀ V:Set E3,IsCompact V →
        (∀ q:s.carrier,b • coordinateToEuclidean (s.position q)∈V → q∉C) →
        ∀ c∉B,∀ p:s.carrier,F.homeo (s.position p) 2=c →
          b • coordinateToEuclidean (s.position p)∈V →
            ∃ q:s.carrier,F.homeo (s.position q) 2=c ∧ b • coordinateToEuclidean (s.position q)∈frontier V := by
  obtain ⟨C,cc,detect⟩:=s.compact_core_meets_compact_regular_height_components
  refine ⟨C,cc,?_⟩
  intro F
  obtain ⟨B,count,levels⟩:=detect F
  refine ⟨B,count,?_⟩
  intro b bp V vv misses c good p hp pv
  let Y:=fun q:s.carrier=>b • coordinateToEuclidean (s.position q)
  have proper:IsProperMap Y:=(Homeomorph.smulOfNeZero b bp.ne').isProperMap.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  let h:=fun q:s.carrier=>F.homeo (s.position q) 2
  have hc:Continuous h:=(continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let z:h ⁻¹' {c}:=⟨p,hp⟩
  by_contra absent
  have noHit:∀ q:h ⁻¹' {c},Y q∉frontier V:=fun q hq=>absent ⟨q,q.property,hq⟩
  obtain ⟨compact,all⟩:=compact_level_component_trapped_by_frontier Y proper h hc vv z pv noHit
  obtain ⟨q,hq,inq⟩:=levels c good z compact
  exact misses q (all q hq) inq
end
end TwoAxisHelicoid.Paper
