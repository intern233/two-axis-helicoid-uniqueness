import TwoAxisHelicoid.PaperEveryOriginalUnmarkedSurfaceWithUniformCoreConnectivityHasUnboundedRadiusTimesCurvatureAtInfinity
import TwoAxisHelicoid.PaperTheMarkedUnitSphereNeckOfAnyIsolatedFirstMergerLiesOnAnUnboundedLeafOnTheCentralSideWithoutFlatLevels
import TwoAxisHelicoid.PaperTheActualFirstMergerEitherHitsASingularUnitPointOrCutsItsSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On the quadratic-decay branch every chosen core has a genuine first
reconnection. Its designated regular neck is simultaneously a sphere-crossing
saddle and a point on a half-space leaf of unbounded height. -/
theorem quadratic_curvature_decay_on_an_unmarked_original_forces_a_real_first_merger_whose_neck_crosses_its_sphere_and_runs_to_unbounded_height
    (s : PaperSurface) (core : s.carrier) {C R : ℝ} (cp : 0 < C)
    (quad : ∀ q : s.carrier, R ≤ ‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C) :
    ∃ (a : ℕ → ℝ) (D : FirstMergerRawBlowdown s core a), D.P = {0} ∧
      (∀ Q : ActualRegularLimitPatch s a D.l D.L D.x, ∀ U ∈ 𝓝 (0:ℂ),
        (∃ z ∈ U, ‖coordinateToEuclidean (Q.position z)‖ < 1) ∧
        (∃ z ∈ U, 1 < ‖coordinateToEuclidean (Q.position z)‖)) ∧
      ∃ n : E3, IsFlatBlowdownPlane D.atlas n 0 ∧ (∀ h > 0, ¬ IsFlatBlowdownPlane D.atlas n h) ∧
        (∀ y ∈ D.atlas.leaf D.x, 0 < inner ℝ y n) ∧
        (∀ T : ℝ, ∃ y ∈ D.atlas.leaf D.x, T < inner ℝ y n) := by
  rcases original_core_access_or_real_first_merger_raw_blowdown s core with access | ⟨a,⟨D⟩⟩
  · obtain ⟨q,far,large⟩ := original_uniform_access_to_a_fixed_core_forces_unbounded_radius_times_curvature_at_infinity s core access C R
    exact (large.not_ge (quad q far)).elim
  · have iso := quadratic_decay_implies_blowdown_S_subset_origin s cp quad D.atlas.positive D.marks.shrinks D.singular
    have none : ¬ ∃ y ∈ connectedComponentIn (closedBall (0:E3) 1 ∩ D.L) 0, ‖y‖ = 1 ∧ y ∈ D.P := by
      rintro ⟨y,_,unit,hs⟩
      rw [show y = 0 from iso hs,norm_zero] at unit
      norm_num at unit
    have contact := D.singular_sphere_contact_or_true_two_sided_nonplanar_contact.resolve_left none
    exact ⟨a,D,Subset.antisymm iso (singleton_subset_iff.mpr D.origin),contact.2.2.2,
      D.isolated_attachment_leaf_runs_to_unbounded_height_on_the_side_without_any_flat_plane (fun _ hs => iso hs)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_an_unmarked_original_forces_a_real_first_merger_whose_neck_crosses_its_sphere_and_runs_to_unbounded_height
