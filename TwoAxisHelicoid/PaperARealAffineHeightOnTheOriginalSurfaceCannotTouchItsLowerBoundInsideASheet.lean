import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- On the original connected minimal surface, a nonconstant linear spatial
height is strictly above its lower bound at every interior point of an actual
surface region. This also applies when the boundary bound is zero. -/
theorem a_nonconstant_linear_physical_height_is_strictly_above_its_lower_bound_inside_any_material_region
    (s:PaperSurface)(L:E3→L[ℝ]ℝ){K:Set s.carrier}{b:ℝ}
    (varies:∃p q:s.carrier,L (coordinateToEuclidean (s.position p))≠L (coordinateToEuclidean (s.position q)))
    (lower:∀q∈K,b≤L (coordinateToEuclidean (s.position q))):
    ∀p∈interior K,b<L (coordinateToEuclidean (s.position p)):=by
  let h:=fun q:s.carrier=> -(L (coordinateToEuclidean (s.position q)))
  have nonconstant:∃p q:s.carrier,h p≠h q:=by
    obtain ⟨p,q,neq⟩:=varies
    exact ⟨p,q,fun eq=>neq (neg_inj.mp eq)⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,manifold,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ : ChartedSpace ℂ s.carrier:=S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier:=manifold
  have harm(q:s.carrier):HarmonicAt (h ∘ (chartAt ℂ q).symm) (chartAt ℂ q q):=by
    let d:=chartAt ℂ q
    have hq:=charts d (chart_mem_atlas ℂ q) _ (d.map_source (mem_chart_source ℂ q))
    exact (((spatial_harmonic_of_coordinates hq.1).comp_CLM coordinateToEuclidean).comp_CLM L).neg

  intro p hp
  have ge:=lower p (interior_subset hp)
  apply lt_of_le_of_ne ge
  intro eq
  apply surface_harmonic_nonconstant_no_local_max harm nonconstant p
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz
  change -(L (coordinateToEuclidean (s.position z)))≤ -(L (coordinateToEuclidean (s.position p)))
  exact neg_le_neg (eq ▸ lower z hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonconstant_linear_physical_height_is_strictly_above_its_lower_bound_inside_any_material_region
