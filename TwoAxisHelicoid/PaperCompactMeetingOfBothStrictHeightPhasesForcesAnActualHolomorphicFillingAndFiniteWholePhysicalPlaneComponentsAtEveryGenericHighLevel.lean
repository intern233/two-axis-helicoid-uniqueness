import TwoAxisHelicoid.PaperInfinitelyManyWholeActualPlaneComponentsAtAnyGenericHighLevelOfAnOriginalGeometricHeightForceAStrictSignComponentMissingEveryCompactCore
import TwoAxisHelicoid.PaperFiniteActualComponentSetsDescendThroughAnyContinuousSurjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem compact_meeting_of_both_strict_phases_of_every_height_of_the_original_surface_forces_a_holomorphic_one_point_filling_and_finite_global_plane_sections_at_every_generic_high_level
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(m:E3)(mu:‖m‖=1)
    (meet:let h:=fun p:s.carrier=>inner ℝ (coordinateToEuclidean (s.position p)) m
      ∀c:ℝ,∃K:Set s.carrier,IsCompact K ∧
        (∀p:s.carrier,c<h p→(connectedComponentIn {q|c<h q} p ∩ K).Nonempty) ∧
        (∀p:s.carrier,h p<c→(connectedComponentIn {q|h q<c} p ∩ K).Nonempty)):
    letI:=S
    (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) ∧
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c| →c∉B→
      let L:=(fun p:M=>inner ℝ (p:E3) m) ⁻¹' {c}
      (range (connectedComponent:L→Set L)).Finite:=by
  let _:=S
  let h:=fun p:s.carrier=>inner ℝ (coordinateToEuclidean (s.position p)) m
  have exclude(c:ℝ):¬(∀K:Set s.carrier,IsCompact K→∃p:s.carrier,
      (c<h p ∧ Disjoint K (connectedComponentIn {q|c<h q} p)) ∨
      (h p<c ∧ Disjoint K (connectedComponentIn {q|h q<c} p))) :=by
    intro force
    obtain ⟨K,ck,up,dn⟩:=meet c
    obtain ⟨p,pos|neg⟩:=force K ck
    · obtain ⟨q,qc,qk⟩:=up p pos.1
      exact Set.disjoint_left.mp pos.2 qk qc
    · obtain ⟨q,qc,qk⟩:=dn p neg.1
      exact Set.disjoint_left.mp neg.2 qk qc
  constructor
  · by_contra no
    obtain ⟨E,ec,bad⟩:=every_nonfillable_original_end_has_a_whole_strict_positive_or_negative_height_component_missing_every_prescribed_compact_core_at_every_generic_physical_level s hs normal hS no m mu
    obtain ⟨c,_,out⟩:=Set.not_subset.mp (show ¬(univ:Set ℝ)⊆E from fun sub=>Set.not_countable_univ (ec.mono sub))
    exact exclude c (bad c out)
  · obtain ⟨B,bc,T,trap⟩:=in_every_unit_direction_infinitely_many_global_components_on_a_generic_high_physical_level_of_the_original_surface_force_a_whole_strict_sign_component_beyond_every_material_compact s m mu
    refine ⟨B,bc,T,?_⟩
    intro c high good L
    have fin:(range (connectedComponent:(h ⁻¹' {c})→Set (h ⁻¹' {c}))).Finite:=by
      by_contra many
      exact exclude c (trap c high good many)
    have xe:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
    let e:s.carrier≃ₜM:=xe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
    let f:(h ⁻¹' {c})≃ₜL:=e.subtype (fun _=>Iff.rfl)
    exact a_continuous_surjection_preserves_finiteness_of_the_set_of_actual_connected_components f f.continuous f.surjective fin
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_meeting_of_both_strict_phases_of_every_height_of_the_original_surface_forces_a_holomorphic_one_point_filling_and_finite_global_plane_sections_at_every_generic_high_level
