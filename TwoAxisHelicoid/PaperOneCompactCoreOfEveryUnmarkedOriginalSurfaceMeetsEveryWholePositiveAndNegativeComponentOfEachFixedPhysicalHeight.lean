import TwoAxisHelicoid.PaperTheOneSidedExclusionOfRemoteWholeOriginalPositiveComponentsInEitherOrientationProducesACompactSetMeetingEveryWholePositiveAndNegativeOriginalPhase
import TwoAxisHelicoid.PaperEveryNonprincipalWholePositiveSuperlevelComponentOfEveryUnmarkedOriginalMinimalPuncturedTorusMeetsOneFixedPhysicalCylinderAroundItsActualSampledSpiralAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- On the actual surface, one compact material set sees every connected
component of both strict height signs at the specified floor. -/
theorem one_compact_core_of_the_original_surface_meets_every_whole_positive_and_negative_component_of_each_fixed_physical_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    ∃K:Set s.carrier,IsCompact K ∧
    (∀p:s.carrier,c<H p→(connectedComponentIn {q:s.carrier|c<H q} p∩K).Nonempty) ∧
    (∀p:s.carrier,H p<c→(connectedComponentIn {q:s.carrier|H q<c} p∩K).Nonempty):=by
  have marked{n:E3}(unit:‖n‖=1)(fix:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n)(b:ℝ):WholePositiveComponentsCannotEscapeEveryInnerCylinder s unit b:=by
    obtain ⟨o,_,_,R,_,meets⟩:=at_each_height_of_every_unmarked_original_minimal_punctured_torus_every_nonprincipal_whole_superlevel_component_meets_one_fixed_physical_projection_cylinder s normal unit fix b
    exact one_true_material_mark_inside_a_fixed_cylinder_in_each_nonprincipal_positive_component_excludes_every_whole_positive_component_avoiding_that_cylinder_and_the_primary_seed s unit b o R meets
  have minus:‖-m‖=1:=by rw [norm_neg,mu]
  exact one_sided_exclusion_of_remote_whole_positive_components_in_both_orientations_forces_one_compact_core_to_meet_every_original_positive_and_negative_height_phase s normal mu fixed c minus (marked mu fixed c) (marked minus (reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit fixed) (-c))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_compact_core_of_the_original_surface_meets_every_whole_positive_and_negative_component_of_each_fixed_physical_height
