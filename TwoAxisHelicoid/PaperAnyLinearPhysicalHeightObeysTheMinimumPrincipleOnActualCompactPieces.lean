import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.AmbientHarmonicImmersion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Every real linear physical coordinate obeys the weak minimum principle
on an actual compact surface region with one height anchor. -/
theorem every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary
    (s:PaperSurface)(H:E3→L[ℝ]ℝ){K:Set s.carrier}(compact:IsCompact K)
    {b:ℝ}(anchor:∃p∈K,b≤H (coordinateToEuclidean (s.position p)))
    (bounded:∀p∈K,p∉interior K→b≤H (coordinateToEuclidean (s.position p))):
    ∀p∈K,b≤H (coordinateToEuclidean (s.position p)):=by
  let h:=fun p:s.carrier=> -(H (coordinateToEuclidean (s.position p)))
  have cont:Continuous h:=(H.continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).neg
  by_cases varies:∃p q:s.carrier,h p≠h q
  · let _:=punctured_torus_is_path_connected s.modelTorus
    let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
    obtain ⟨S,manifold,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
    let _ : ChartedSpace ℂ s.carrier:=S
    let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier:=manifold
    have harm(q:s.carrier):HarmonicAt (h ∘ (chartAt ℂ q).symm) (chartAt ℂ q q):=by
      let d:=chartAt ℂ q
      have hq:=charts d (chart_mem_atlas ℂ q) _ (d.map_source (mem_chart_source ℂ q))
      exact (((spatial_harmonic_of_coordinates hq.1).comp_CLM coordinateToEuclidean).comp_CLM H).neg
    have noMax(q:s.carrier):¬IsLocalMax h q:=surface_harmonic_nonconstant_no_local_max harm varies q
    intro p hp
    obtain ⟨z,kin,top⟩:=compact.exists_isMaxOn ⟨p,hp⟩ cont.continuousOn
    have rim:z∉interior K:=fun inside=>noMax z (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp inside) (fun q hq=>top hq))
    have comp:=top hp
    change -(H (coordinateToEuclidean (s.position p)))≤ -(H (coordinateToEuclidean (s.position z))) at comp
    exact (bounded z kin rim).trans (neg_le_neg_iff.mp comp)
  · obtain ⟨z,_,bz⟩:=anchor
    intro p _
    have eq:h p=h z:=not_ne_iff.mp (fun neq=>varies ⟨p,z,neq⟩)
    change -_ = -_ at eq
    rw [neg_inj.mp eq]
    exact bz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary
