import TwoAxisHelicoid.PaperAtItsUniqueSingularUnitContactEveryGenuineFirstMergerForcesArbitrarilyLongOriginalMaterialDetoursAndDefeatsEveryOneWindowWeakChordArcBound
import TwoAxisHelicoid.PaperTheCompactSphereBoundedDiskWeakChordArcEstimateGivesOneUniformBoundedPhysicalPathWindowAtEveryNonzeroLocationOfEveryOriginalScalingSequence
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Compact-disk weak chord-arc gives uniform proportional access to the
actual fixed core on the unmarked surface. The contradiction uses only one
path window at the true unit singularity of a possible first merger. -/
theorem weak_chord_arc_on_centered_compact_original_disks_excludes_every_actual_first_merger_and_forces_uniform_proportional_core_access_at_all_large_scales
    (s:PaperSurface)(ca:WeakChordArcOnCenteredCompactOriginalDisks s)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∀a:ℕ→ℝ,IsEmpty (FirstMergerRawBlowdown s core a)) ∧
      ∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core := by
  intro X
  have exclude(a:ℕ→ℝ):IsEmpty (FirstMergerRawBlowdown s core a):=by
    refine ⟨?_⟩
    intro D
    obtain ⟨m,flat,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
    obtain ⟨w,wu,wl,level,_,_,_⟩:=on_every_central_plane_of_every_actual_first_merger_the_singular_set_is_exactly_the_origin_and_one_unit_point_approached_by_every_critical_material_bridge D flat
    have ws:w∈D.P:=((Set.ext_iff.mp level w).mpr (mem_insert_of_mem _ (mem_singleton w))).1
    have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
    exact (each_first_merger_forces_unbounded_local_material_detours_and_has_no_frequent_bounded_component_path_window_at_its_unique_singular_unit_contact D flat ws wl wu).2 (weak_chord_arc_on_centered_compact_original_disks_gives_a_bounded_component_path_window_at_every_nonzero_spatial_location_of_any_original_scaling_sequence s ca D.marks.positive D.marks.shrinks D.finer wn)
  refine ⟨exclude,?_⟩
  rcases original_core_access_or_real_first_merger_raw_blowdown s core with yes|⟨a,⟨D⟩⟩
  · exact yes
  · exact (exclude a).false D |>.elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weak_chord_arc_on_centered_compact_original_disks_excludes_every_actual_first_merger_and_forces_uniform_proportional_core_access_at_all_large_scales
