import TwoAxisHelicoid.PaperEveryFirstMergerWithIsolatedCentralSingularityExcludesSmallTransverseSectionsThroughItsDesignatedSeedWhoseBoundaryHeightVanish
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights

import TwoAxisHelicoid.PaperEveryFirstMergerSeedHasItsOwnActualPlanarHarmonicDiskAndTransverseSmallMaterialSectionsRelativeToEveryCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At the material scale of a first merger, an unmarked surface has a real
spatial point of curvature concentration away from the collapsed core. -/
theorem every_actual_first_merger_raw_blowdown_has_a_nonzero_curvature_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃x∈D.P,x≠0:=by
  by_contra! allzero
  have isolated:D.P⊆{(0:E3)}:=fun x hx=>allzero x hx
  obtain ⟨m,flat,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨r,rp,ro,f,sectionOn,low⟩:=every_actual_first_merger_has_a_uniform_transverse_central_material_disk_through_its_designated_seed_for_each_central_plane D normal flat
  exact an_isolated_central_singularity_of_a_first_merger_excludes_every_small_transverse_material_disk_through_its_seed_with_vanishing_boundary_height
    D normal flat isolated rp ro f sectionOn low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_first_merger_raw_blowdown_has_a_nonzero_curvature_singularity
