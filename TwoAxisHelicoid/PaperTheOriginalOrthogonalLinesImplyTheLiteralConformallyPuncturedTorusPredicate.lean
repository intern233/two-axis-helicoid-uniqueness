import TwoAxisHelicoid.PaperTheActualUnnormalizedTwoAxisEndFillsForEveryPrescribedInducedComplexStructure
import TwoAxisHelicoid.MarkedPuncturedUniformization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology Manifold ContDiff
/-- The unrotated surface, with its initially specified normal and induced
complex structure, is biholomorphic to a punctured complex torus. -/
theorem an_original_surface_with_two_orthogonal_lines_is_biholomorphic_in_its_prescribed_complex_structure_to_a_punctured_torus
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M)(lines:ContainsOrthogonalLines M)
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∃(L:PeriodPair)(e:PuncturedPeriodTorus L≃ₜM),ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm:=by
  let _:=S
  let _:=hS.1
  let _ : LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ M
  obtain ⟨E,he⟩:=(the_original_two_orthogonal_lines_give_one_point_filling_and_a_true_puncture_in_every_given_induced_complex_structure hm lines normal hS).2
  obtain ⟨s,hs⟩:=hm
  have emb:IsEmbedding (coordinateToEuclidean∘s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top:=(j.symm.trans s.topologicalType).onePointCongr.trans (punctureCompactification (0:PeriodTorus s.modelTorus))
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E he
  obtain ⟨L,H,h0,_,_,hol,inv⟩:=compactified_uniformization_restricts E
    (compact_genus_one_uniformization_of_plane_dichotomy top topological_plane_uniformization_proved)
  exact ⟨L,(markedPuncturedUniformization H h0).symm,inv,hol⟩
/-- The literal conformal-torus condition used by the paper follows from its
geometric surface and line hypotheses in the original Euclidean placement. -/
theorem an_original_embedded_minimal_punctured_torus_with_orthogonal_lines_is_conformally_a_punctured_torus
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M)(lines:ContainsOrthogonalLines M):IsConformallyPuncturedTorus M:=by
  obtain ⟨N,n⟩:=raw_punctured_torus_has_geometric_unit_normal hm
  obtain ⟨S,hs⟩:=geometric_unit_normal_has_induced_atlas hm n
  obtain ⟨L,e,hol,inv⟩:=an_original_surface_with_two_orthogonal_lines_is_biholomorphic_in_its_prescribed_complex_structure_to_a_punctured_torus hm lines n hs
  exact ⟨N,S,L,n.continuous,n.unit,hs,e,hol,inv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_surface_with_two_orthogonal_lines_is_biholomorphic_in_its_prescribed_complex_structure_to_a_punctured_torus
#print axioms TwoAxisHelicoid.Paper.an_original_embedded_minimal_punctured_torus_with_orthogonal_lines_is_conformally_a_punctured_torus
