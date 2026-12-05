import TwoAxisHelicoid.PaperAnIsolatedCoreBlowdownAlwaysHasAWholeOpenHalfspaceWithoutAnyGenuineFlatPlaneAndCoreMaterialReachingThatSide
import TwoAxisHelicoid.PaperFirstMergerRegularNeckBelongsToCoreImmediatelyAboveThreshold
import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnyUnmarkedOriginalBlowdownHasANonzeroGenuineFaceSingularityWhereTheEntireRealLineOfTrueMaterialCompanionDifferencesIsAttained

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The actual marked first merger, not just an unspecified leaf of its blowdown,
is on the flat-level-free side of the central plane. The very same leaf on which
the two physical material sides first meet reaches arbitrarily large heights. -/
theorem FirstMergerRawBlowdown.isolated_attachment_leaf_runs_to_unbounded_height_on_the_side_without_any_flat_plane
    {s : PaperSurface} {core : s.carrier} {a : ℕ → ℝ}
    (D : FirstMergerRawBlowdown s core a) (isolated : ∀ z ∈ D.P, z = 0) :
    ∃ n : E3, IsFlatBlowdownPlane D.atlas n 0 ∧ (∀ h > 0, ¬ IsFlatBlowdownPlane D.atlas n h) ∧
      (∀ y ∈ D.atlas.leaf D.x, 0 < inner ℝ y n) ∧
      (∀ T : ℝ, ∃ y ∈ D.atlas.leaf D.x, T < inner ℝ y n) := by
  have off : D.x ∉ D.P := by
    intro hs
    have eq := D.xunit
    rw [isolated D.x hs,norm_zero] at eq
    norm_num at eq
  have xr : D.x ∈ D.L \ D.P := ⟨D.supported,off⟩
  obtain ⟨m,cm,_⟩ := every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  have nonflat := (D.regular_attachment_tangent_and_nonplanar off).2
  have nonzero : inner ℝ D.x m ≠ 0 := fun eq =>
    nonflat ⟨m,cm.1,cm.2.2.2 D.x xr eq⟩
  obtain ⟨n,cn,pos⟩ : ∃ n : E3, IsFlatBlowdownPlane D.atlas n 0 ∧ 0 < inner ℝ D.x n := by
    rcases lt_or_gt_of_ne nonzero with neg | pos
    · refine ⟨-m,?_,?_⟩
      · simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr cm
      · simpa only [inner_neg_right,neg_pos] using neg
    · exact ⟨m,cm,pos⟩
  have gap : ¬ IsFlatBlowdownPlane D.atlas n (inner ℝ D.x n) :=
    fun f => nonflat ⟨n,f.1,f.2.2.2 D.x xr rfl⟩
  have side := (a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn xr pos.ne').resolve_right
      (fun neg => pos.not_ge (neg _ (D.atlas.mem_leaf_self _)).le)
  refine ⟨n,cn,?_,side,?_⟩
  · intro h hp plane
    obtain ⟨r,rp,joined⟩ := D.regular_neck_locally_enters_genus_component_immediately off (by norm_num : (1:ℝ)<2)
    have cv := D.converges.mono_left D.finer
    have inside := cv.eventually (ball_mem_nhds D.x rp)
    have high := (cv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))).eventually_const_lt (half_lt_self pos)
    have trap := a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
      s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside core isolated cn hp plane 2 _ (half_pos pos)
    obtain ⟨i,⟨⟨hi,neigh⟩,join⟩,bound⟩ := (((high.and inside).and joined).and trap).exists
    exact hi.not_ge (bound _ (join _ neigh)).le
  · intro T
    by_contra! ht
    have bounded : ∃ H : ℝ, ∀ z ∈ D.atlas.leaf D.x, |inner ℝ z n| ≤ H :=
      ⟨T,fun z hz => by simpa only [abs_of_pos (side z hz)] using ht z hz⟩
    obtain ⟨z,zs,_,ne,_⟩ := a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity
      s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn xr gap bounded
    exact ne (isolated z zs)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.isolated_attachment_leaf_runs_to_unbounded_height_on_the_side_without_any_flat_plane
