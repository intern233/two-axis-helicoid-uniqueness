import TwoAxisHelicoid.PaperTheFlatPlaneHeightsOfEveryUnmarkedOriginalBlowdownFormAClosedSetAndCaptureEachLimitOfNearbyAffinePlanes
import TwoAxisHelicoid.PaperEveryPositiveSphereHasAGenuineParallelAffinePlaneOfTheSameUnmarkedBlowdownAndItsPlaneHeightsAccumulateAtZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For every unmarked original surface and each specified actual
blowdown, the same atlas contains an entire plane through the collapsed
core. All genuine affine planes of this atlas are parallel to it. The
corresponding closed height set contains the height of each nonzero
singularity and every regular double sheet. -/
theorem every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    :
    ∃ m : E3, IsFlatBlowdownPlane A m 0 ∧ IsClosed {h : ℝ | IsFlatBlowdownPlane A m h} ∧
      (∀ n : E3, ∀ c : ℝ, IsFlatBlowdownPlane A n c → n = m ∨ n = -m) ∧
      (∀ z ∈ S, z ≠ 0 → IsFlatBlowdownPlane A m (inner ℝ z m)) ∧
      ∀ (N : s.carrier → E3), Continuous N → (∀ q, ‖N q‖ = 1) →
        (∀ q v, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0) →
        ∀ x : E3, HasDoubleNormalSheets s N a l S L x → IsFlatBlowdownPlane A m (inner ℝ x m) := by
  obtain ⟨m,central⟩ := arbitrarily_near_genuine_affine_flat_planes_force_a_genuine_flat_plane_through_the_same_spatial_point
    s finer shrinks A blowup regular hits outside 0
    (arbitrarily_near_the_origin_of_every_actual_unmarked_blowdown_are_genuine_affine_flat_planes_of_that_same_atlas
      s finer shrinks A blowup regular hits outside)
  rw [inner_zero_left] at central
  refine ⟨m,central,the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line
    s finer shrinks A blowup regular hits outside central.1,?_,?_,?_⟩
  · intro n c flat
    exact flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A
      blowup regular hits outside flat central
  · exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
      s finer shrinks A blowup regular hits outside A.closedL central
  · intro N cont unit orth x double
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer shrinks A blowup regular hits outside cont unit orth central double

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
