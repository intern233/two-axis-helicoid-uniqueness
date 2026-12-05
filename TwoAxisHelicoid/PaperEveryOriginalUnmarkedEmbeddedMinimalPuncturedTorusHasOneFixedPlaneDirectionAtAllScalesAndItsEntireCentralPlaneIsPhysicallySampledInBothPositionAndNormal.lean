import TwoAxisHelicoid.PaperAnImprovementBetweenTwoMaterialMarksSeparatedFromTheRadialEdgesByFixedMultiplicativeCollarsForcesASingleAllScalePlaneOnTheUnmarkedOriginalSurface
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusTheActualSampledPlanesAtTheTwoUniformlyTrimmedRadiiOfEveryTrackedFiniteAnnulusImproveTheTrackingToleranceByAFactorOfEight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- The physical central plane of an arbitrary original surface has an
all-scales limit. No axes, conformal end, helicoidal asymptote or curvature
bound appear among the hypotheses. -/
theorem every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){u:ℝ→E3}
    (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    ∃n:E3,‖n‖=1 ∧ Tendsto (fun r=>coreNormalDistance (u r) n) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n:=by
  obtain ⟨L,lg,improve⟩:=on_every_original_unmarked_embedded_minimal_punctured_torus_a_physical_fixed_frame_tracks_all_finite_annuli_with_a_strict_eighth_tolerance_improvement_between_their_two_uniformly_trimmed_sampled_planes
  obtain ⟨η₀,h₀,work⟩:=improve s normal choice
  apply control_of_the_two_true_sampled_normals_at_the_interior_radial_marks_of_each_tracked_annulus_forces_a_unit_plane_physically_sampled_on_the_entire_original_end s normal choice
  intro η hp
  let ε:=min η η₀
  have epos:0<ε:=lt_min hp h₀
  obtain ⟨d,dp,field⟩:=work ε ⟨epos,min_le_right ..⟩
  refine ⟨ε,⟨epos,min_le_left ..⟩,L,lg.le,d,dp,?_⟩
  intro a ha
  obtain ⟨m,_,near,shell⟩:=field a ha
  exact ⟨m,(min_le_left ..).trans (by simpa only [norm_sub_rev (u a) m] using near.le),shell⟩

theorem every_original_embedded_minimal_punctured_torus_has_an_actual_geometric_unit_normal_and_a_fixed_central_plane_sampled_at_all_scales_in_position_and_normal
    (s:PaperSurface):∃(N:E3→E3)(n:E3),IsGeometricUnitNormalField s.image N ∧ ‖n‖=1 ∧
      originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) n:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨u,choice⟩:=the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy s normal
  obtain ⟨n,unit,_,plane⟩:=every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales s normal choice
  exact ⟨N,n,normal,unit,plane⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_embedded_minimal_punctured_torus_has_an_actual_geometric_unit_normal_and_a_fixed_central_plane_sampled_at_all_scales_in_position_and_normal
