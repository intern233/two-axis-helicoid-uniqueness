import TwoAxisHelicoid.PaperExcludingPositivePrimaryGapsAtTheNonzeroBasalSingularityExcludesEveryFirstMergerAndGivesUniformAccessToEveryActualOriginalCore
import TwoAxisHelicoid.PaperAtEveryNonzeroBasalSingularityOfAnyFirstMergerNoPositivePrimaryLeafCanLieInAHeightGapWithoutAFlatLevelByTheActualPhysicalHorizontalConjugateAndSignedHerglotzEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∀a:ℕ→ℝ,IsEmpty (FirstMergerRawBlowdown s core a)) ∧
    (∃ε>0,∃B>0,∀R:ℝ,B≤R → ∀q:s.carrier,‖X q‖<ε*R → q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∧
    ∀C R:ℝ,∃q:s.carrier,R≤‖X q‖ ∧ C<‖X q‖*surfaceCurvatureScale s.position q:=by
  apply excluding_the_positive_primary_gap_at_the_nonzero_contact_excludes_every_actual_first_merger_and_allows_every_material_point_in_a_fixed_proportional_ball_to_reach_the_original_core s _ core
  intro o a D n w x plane ws wn wh xr xp gap
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  exact at_any_nonzero_basal_singularity_of_a_first_merger_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate D plane normal ws wn wh xr xp (fun b i=>gap b i.1 i.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball
