import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedSurfaceWithUniformCoreConnectivityHasUnboundedRadiusTimesCurvatureAtInfinity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Pointwise physical obstruction on the original first-merger scale. -/
def OriginalFirstMergerPositiveGapExclusion (s : PaperSurface) : Prop :=
  ∀ {core : s.carrier} {a : ℕ → ℝ} (D : FirstMergerRawBlowdown s core a) {n w x : E3},
    IsFlatBlowdownPlane D.atlas n 0 → w ∈ D.P → w ≠ 0 → inner ℝ w n = 0 →
    x ∈ D.L \ D.P → 0 < inner ℝ x n →
    (∀ c : ℝ, 0 < c → c ≤ inner ℝ x n → ¬ IsFlatBlowdownPlane D.atlas n c) → False

/-- Every actual first merger supplies its own central plane, singular unit
contact, regular positive leaf and a plane-free interval containing the leaf's
height. Excluding this configuration forces linear access to any actual fixed
core, at every sufficiently large original scale. -/
theorem excluding_the_positive_primary_gap_at_the_nonzero_contact_excludes_every_actual_first_merger_and_allows_every_material_point_in_a_fixed_proportional_ball_to_reach_the_original_core
    (s : PaperSurface) (exclude : OriginalFirstMergerPositiveGapExclusion s) (core : s.carrier) :
    let X := coordinateToEuclidean ∘ s.position
    (∀ a : ℕ → ℝ, IsEmpty (FirstMergerRawBlowdown s core a)) ∧
      (∃ ε > 0, ∃ B > 0, ∀ R : ℝ, B ≤ R → ∀ q : s.carrier, ‖X q‖ < ε * R →
        q ∈ connectedComponentIn (X ⁻¹' ball 0 R) core) ∧
      ∀ C R : ℝ, ∃ q : s.carrier, R ≤ ‖X q‖ ∧ C < ‖X q‖ * surfaceCurvatureScale s.position q := by
  intro X
  have empty (a : ℕ → ℝ) : IsEmpty (FirstMergerRawBlowdown s core a) := by
    refine ⟨?_⟩
    intro D
    obtain ⟨m, central, _⟩ := every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
      s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
    obtain ⟨n, _, flat, w, ws, wh, wu, H, _, clear, _, points⟩ :=
      every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact D central
    obtain ⟨d, dp, dh, hit⟩ := points 1 zero_lt_one
    obtain ⟨x, reg, _, height⟩ := hit (d/2) ⟨by linarith, by linarith⟩
    have wn : w ≠ 0 := by rintro rfl; rw [norm_zero] at wu; norm_num at wu
    apply exclude D flat ws wn wh reg (height ▸ (by linarith : 0 < d/2))
    intro c cp ch
    exact clear c ⟨cp, by rw [height] at ch; linarith⟩
  have access : ∃ ε > 0, ∃ B > 0, ∀ R : ℝ, B ≤ R → ∀ q : s.carrier,
      ‖X q‖ < ε * R → q ∈ connectedComponentIn (X ⁻¹' ball 0 R) core := by
    rcases original_core_access_or_real_first_merger_raw_blowdown s core with h | ⟨a,⟨D⟩⟩
    · exact h
    · exact (empty a).false D |>.elim
  exact ⟨empty, access, original_uniform_access_to_a_fixed_core_forces_unbounded_radius_times_curvature_at_infinity s core access⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.excluding_the_positive_primary_gap_at_the_nonzero_contact_excludes_every_actual_first_merger_and_allows_every_material_point_in_a_fixed_proportional_ball_to_reach_the_original_core
