import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHorizontalNormalization
import TwoAxisHelicoid.PaperEveryContinuousPhysicalObservableOnAnyRawBlowdownLimitAttainsAllIntermediateValuesBetweenItsBoundedSupportMarksInOneFixedLargerCompactWindow
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAllGenuineFlatHeightsOfEveryActualBlowdownAreExactlyItsSingularHeightsWithAUniqueTrueCurvatureSingularityOnEveryNoncentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace
theorem any_positive_support_point_of_an_unmarked_original_blowdown_forces_genuine_positive_singular_flat_heights_arbitrarily_close_to_zero {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    {x:E3}(xl:x∈D.L)(xp:0< inner ℝ x n):
    ∀δ>0,∃b∈Ioo (0:ℝ) δ,IsFlatBlowdownPlane D.atlas n b ∧ ∃w∈D.P,inner ℝ w n=b:=by
  obtain ⟨core,_⟩:=paper_has_positive_curvature s
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  intro δ dp
  let t:=min δ (inner ℝ x n)/2
  have tp:0<t:=half_pos (lt_min dp xp)
  have td:t<δ:=(half_lt_self (lt_min dp xp)).trans_le (min_le_left _ _)
  have tx:t< inner ℝ x n:=(half_lt_self (lt_min dp xp)).trans_le (min_le_right _ _)
  obtain ⟨T,_,reach⟩:=D.all_intermediate_values_of_every_continuous_spatial_observable_between_bounded_true_blowdown_support_points_are_attained_in_one_common_compact_window (K:=‖x‖+1) (by positivity)
  have yo:(0:E3)∈D.L∩ball 0 (‖x‖+1):=⟨D.inside D.origin,mem_ball_zero_iff.mpr (by simpa using (show 0<‖x‖+1 by positivity))⟩
  have yx:x∈D.L∩ball 0 (‖x‖+1):=⟨xl,mem_ball_zero_iff.mpr (by linarith)⟩
  obtain ⟨y,⟨yl,_⟩,yh⟩:=reach 0 yo x yx (fun q=>inner ℝ q n) (continuous_id.inner continuous_const) (show t∈Ioo (inner ℝ (0:E3) n) (inner ℝ x n) by rw [inner_zero_left];exact ⟨tp,tx⟩)
  change inner ℝ y n=t at yh
  have existsFace:∃b∈Ioc (0:ℝ) t,IsFlatBlowdownPlane D.atlas n b:=by
    by_cases ys:y∈D.P
    · have nonzero:y≠0:=by intro eq;rw [eq,inner_zero_left] at yh;linarith
      exact ⟨t,⟨tp,le_rfl⟩,yh ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat y ys nonzero⟩
    · by_contra missing
      exact D.at_any_basal_singularity_of_a_raw_blowdown_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate flat normal D.origin (inner_zero_left _) ⟨yl,ys⟩ (yh ▸ tp) (fun b hb flatb=>missing ⟨b,by simpa only [yh] using hb,flatb⟩)
  obtain ⟨b,bi,bf⟩:=existsFace
  exact ⟨b,⟨bi.1,bi.2.trans_lt td⟩,bf,each_positive_flat_plane_of_every_genuine_unmarked_original_blowdown_contains_an_actual_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core bi.1 bf⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.any_positive_support_point_of_an_unmarked_original_blowdown_forces_genuine_positive_singular_flat_heights_arbitrarily_close_to_zero
