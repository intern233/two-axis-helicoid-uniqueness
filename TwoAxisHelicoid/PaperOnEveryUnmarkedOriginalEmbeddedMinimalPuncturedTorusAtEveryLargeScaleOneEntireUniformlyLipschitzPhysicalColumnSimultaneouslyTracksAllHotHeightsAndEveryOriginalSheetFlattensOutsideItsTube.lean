import TwoAxisHelicoid.PaperIfAllOrdinaryBlowdownsOfAnUnmarkedOriginalSurfaceAreGenuineParallelFoliationsThenAtEveryLargePhysicalScaleOneUniformlyLipschitzCurveTracksAllHotOriginalHeightsAndAllOtherSheetsFlatten
import TwoAxisHelicoid.PaperEveryGenuineBlowdownOfEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusFoliatesAllOfSpaceByParallelPlanesWithOneProperSingularColumn

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Unconditional original-surface form of the complete spatial column:
every bounded-height segment is sampled by arbitrarily high rescaled
curvature on the original immersion, at the same scale on which all material
outside its tube becomes flat. -/
theorem every_unmarked_original_surface_at_all_sufficiently_large_physical_scales_has_a_uniformly_lipschitz_entire_spatial_column_sampled_at_every_height_by_hot_original_material_with_all_sheets_flattening_outside_its_tube
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃C:ℝ,1≤C ∧ ∀R B:ℝ,∀ρ>0,∀ε>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,
      ∃(m:E3)(β:ℝ→E3), ‖m‖=1 ∧ ‖m-u a‖<ε ∧ β 0=0 ∧ (∀t:ℝ,inner ℝ (β t) m=t) ∧
      (∀t v:ℝ,dist (β t) (β v)≤C*|t-v|) ∧ Continuous β ∧
      (∀t∈Icc (-R) R,∃q:s.carrier,B*a<surfaceCurvatureScale s.position q ∧ dist (a • X q) (β t)<ρ) ∧
      (∀p:s.carrier,‖a • X p‖≤R → ρ≤dist (a • X p) (β (inner ℝ (a • X p) m)) →
        surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) := by
  exact if_all_raw_limits_are_genuine_parallel_foliations_then_at_every_sufficiently_far_physical_scale_one_uniformly_lipschitz_spine_tracks_all_bounded_hot_heights_and_all_original_material_outside_its_tube_is_flat s normal choice
    (by intro a D m central; exact D.every_real_height_of_every_genuine_blowdown_of_every_unmarked_original_surface_carries_an_entire_flat_plane central)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_surface_at_all_sufficiently_large_physical_scales_has_a_uniformly_lipschitz_entire_spatial_column_sampled_at_every_height_by_hot_original_material_with_all_sheets_flattening_outside_its_tube
