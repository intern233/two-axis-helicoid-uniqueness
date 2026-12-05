import TwoAxisHelicoid.PaperFarAboveTheProjectionCylinderTheEntireNonflatRegularFirstMergerSupportHasLocallyInjectiveProjectionAtAllPointsInABoundedHeightWindowWithoutBoundingAnyLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    ∃R>0,∃δ>0,∀x∈D.L\D.P,R<‖x‖ → |inner ℝ x n|<δ*‖x‖ →
      ∀v∈D.atlas.tangentPlane x,|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4 := by
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by
    rcases parallel with rfl|neg
    · rfl
    · rw [neg,inner_neg_right,abs_neg]
  refine ⟨B,bp,min η ((1/4)/K),lt_min ep (div_pos (by norm_num) kp),?_⟩
  intro x reg far height v vt
  rw [←equiv] at height ⊢
  have xp:=bp.trans far
  have small:=height.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)
  have scaled:=height.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) xp.le)
  have eq:=tilt x reg far small 0 fm v vt
  rw [sub_zero] at eq
  have hK:K*|inner ℝ x m|≤(1/4)*‖x‖:=calc
    _ ≤ K*(((1/4)/K)*‖x‖) := mul_le_mul_of_nonneg_left scaled kp.le
    _ = _ := by field_simp
  apply le_of_mul_le_mul_left (a:=‖x‖) _ xp
  exact eq.trans ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level
