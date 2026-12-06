import TwoAxisHelicoid.PaperCompactMeetingOfBothStrictHeightPhasesForcesAnActualHolomorphicFillingAndFiniteWholePhysicalPlaneComponentsAtEveryGenericHighLevel
import TwoAxisHelicoid.PaperOneCompactCoreOfEveryUnmarkedOriginalSurfaceMeetsEveryWholePositiveAndNegativeComponentOfEachFixedPhysicalHeight
import TwoAxisHelicoid.PaperOnEveryGenuineConformallyFilledOriginalUnmarkedEmbeddedMinimalPuncturedTorusEveryNonzeroMeromorphicPhysicalHeightDifferentialInEveryActualOrientedChartHasExactlyADoublePole
import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import TwoAxisHelicoid.PaperTheOriginalFinitePartOfEveryGeometricComplexEndFillingIsBiholomorphicToThePuncturedCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem every_original_unmarked_embedded_minimal_punctured_torus_has_a_genus_one_holomorphic_filling_in_its_prescribed_complex_structure_and_an_actual_fixed_height_with_finitely_many_global_components_on_all_generic_high_levels
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    (∃(E:PuncturedComplexEnd M)(J:OnePoint M≃ₜPeriodTorus s.modelTorus),
      E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ J OnePoint.infty=0 ∧
      (letI:=compactifiedEndAtlas E
       IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
       IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M) ∧
       InjOn (OnePoint.some:M→OnePoint M) univ ∧ range (OnePoint.some:M→OnePoint M)={OnePoint.infty}ᶜ)) ∧
    ∃m:E3,‖m‖=1 ∧ originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m ∧
      ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c| →c∉B→
        let L:=(fun p:M=>inner ℝ (p:E3) m) ⁻¹' {c}
        (range (connectedComponent:L→Set L)).Finite:=by
  let _:=S
  let _:=hS.1
  have normS:IsGeometricUnitNormalField s.image N:=hs ▸ normal
  obtain ⟨_,pick⟩:=the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy s normS
  obtain ⟨m,unit,_,fixed⟩:=every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales s normS pick
  obtain ⟨fill,fin⟩:=compact_meeting_of_both_strict_phases_of_every_height_of_the_original_surface_forces_a_holomorphic_one_point_filling_and_finite_global_plane_sections_at_every_generic_high_level s hs normal hS m unit (one_compact_core_of_the_original_surface_meets_every_whole_positive_and_negative_component_of_each_fixed_physical_height s normS unit fixed)
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,hs⟩ hS fill
  have xe:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:=xe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let J:=(j.symm.trans s.topologicalType).onePointCongr.trans (punctureCompactification (0:PeriodTorus s.modelTorus))
  exact ⟨⟨E,J,he,rfl,compactifiedEndAtlas_isManifold E he,the_canonical_inclusion_of_a_geometrically_filled_end_is_a_biholomorphism_onto_the_finite_part E he⟩,m,unit,fixed,fin⟩

/-- Construction-Theorem 2.9(2), for the unit normal field and induced
complex structure in the paper. The filled compact surface is homeomorphic
to the actual model torus and the given surface is its full finite part. -/
theorem paper_construction_2_9_part_2
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∃(E:PuncturedComplexEnd M)(J:OnePoint M≃ₜPeriodTorus s.modelTorus),
      E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ J OnePoint.infty=0 ∧
      (letI:=compactifiedEndAtlas E
       IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
       IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M) ∧
       InjOn (OnePoint.some:M→OnePoint M) univ ∧ range (OnePoint.some:M→OnePoint M)={OnePoint.infty}ᶜ):=
  (every_original_unmarked_embedded_minimal_punctured_torus_has_a_genus_one_holomorphic_filling_in_its_prescribed_complex_structure_and_an_actual_fixed_height_with_finitely_many_global_components_on_all_generic_high_levels s hs normal hS).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_unmarked_embedded_minimal_punctured_torus_has_a_genus_one_holomorphic_filling_in_its_prescribed_complex_structure_and_an_actual_fixed_height_with_finitely_many_global_components_on_all_generic_high_levels
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2
