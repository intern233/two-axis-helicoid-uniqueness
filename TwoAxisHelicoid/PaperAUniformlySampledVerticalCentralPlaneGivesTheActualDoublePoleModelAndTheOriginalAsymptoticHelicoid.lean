import TwoAxisHelicoid.PaperTheVerticalFoliationBranchOfTheRawTwoAxisProblemHasAGenuineCompactDoublePoleModelWithoutChoosingAnEndChart
import TwoAxisHelicoid.PaperAllOriginalTwoAxisBlowdownsHaveTheSameCentralCoordinatePlaneWithoutAnyEndHypotheses
import TwoAxisHelicoid.PaperTwistingConeReductionToTheorem12
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Matrix InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace
/-- Sampling the physical vertical normal at all scales of the two-axis
surface forces its actual compact double-pole model, in its own coordinates. -/
theorem the_two_original_axes_and_vertical_normal_samples_force_the_actual_compact_double_pole_model
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (lim:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position)
      (N ∘ coordinateToEuclidean ∘ s.position) e3):
    Nonempty (CompactDoublePoleModel s.position):=by
  obtain ⟨T,hT⟩:=geometric_unit_normal_has_induced_atlas (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩) normal
  obtain ⟨M⟩:=the_raw_vertical_two_axis_foliation_branch_has_a_compact_double_pole_model_without_any_end_chart_input s rfl normal hT horizontal vertical (by
    intro a sh l finer S L A org blow reg hits out
    have unit:‖e3‖=1:=by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [e3,norm_coord_sq];norm_num
    have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a sh finer A blow reg hits out).1
    obtain ⟨x,lev,free⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit 0
    obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
    exact A.flat_plane_of_original_normal_approximations finer reg hits out (N ∘ coordinateToEuclidean ∘ s.position)
      un orth unit ⟨x,free,(real_inner_comm _ _).trans lev⟩ (lim.on_filter A.positive (sh.mono_left finer)))
  exact s.compactDoublePoles_of_image_model M

/-- Pull the actual distance asymptote back through an arbitrary rigid frame. -/
theorem a_true_helicoidal_distance_asymptote_descends_through_any_rigid_frame (s:PaperSurface)(F:HelicoidSpatialFrame)
    (near:∃H,IsHelicoid H ∧ DistTendsToZero (s.transport F).image H):
    ∃H,IsHelicoid H ∧ DistTendsToZero s.image H:=by
  obtain ⟨H,⟨Z,axis⟩,dist⟩:=near
  have eq:(s.transport F).image=F.isometry '' s.image:=by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨coordinateToEuclidean (s.position p),⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
  rw [eq] at dist
  exact ⟨F.isometry.symm '' H,⟨F.isometry.symm '' Z,helicoidAxis_isometry F.isometry.symm axis⟩,dist_isometry_image F.isometry dist⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_original_axes_and_vertical_normal_samples_force_the_actual_compact_double_pole_model
#print axioms TwoAxisHelicoid.Paper.a_true_helicoidal_distance_asymptote_descends_through_any_rigid_frame
