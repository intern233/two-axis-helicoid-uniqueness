import TwoAxisHelicoid.PaperThroughEveryNonflatHeightMarkOfAnyFirstMergerOneConnectedHorizontalSubsetOfItsOwnLeafMeetsEveryLargerProjectedCylinderAtExactlyThatHeight
import TwoAxisHelicoid.PaperEveryShallowPositivePointOfANonflatPrimaryLeafNearANonzeroTrueCentralSingularityForcesAnActualContactOfThatSameLeafWithEveryAdmissibleConicalWallAtAControlledProjectedRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem through_an_actual_nonflat_height_mark_one_connected_physical_horizontal_slice_meets_every_larger_cylinder_about_every_spatial_center
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    {x:E3}(xr:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    let P:=concentrationPlaneProjection flat.1
    ∃C:Set E3,IsConnected C ∧ x∈C ∧ C⊆D.atlas.leaf x ∧ (∀z∈C,inner ℝ z n=inner ℝ x n) ∧
      ∀w:E3,∀b≥‖P (x-w)‖,∃z∈C,‖P (z-w)‖=b:=by
  intro P
  have raw:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal raw
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    have h:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v 0
    change dist v 0≤dist (P v) (P 0)+|inner ℝ n v-inner ℝ n 0| at h
    simpa only [map_zero,inner_zero_right,sub_zero,dist_zero_right,real_inner_comm n v] using h
  obtain ⟨C,conn,seed,inside,level,far⟩:=through_each_nonflat_primary_mark_one_connected_actual_horizontal_slice_of_its_leaf_crosses_every_larger_projected_cylinder D flat normal xr gap P split
  refine ⟨C,conn,seed,inside,level,?_⟩
  intro w b small
  obtain ⟨y,mem,rad⟩:=far (max (‖P x‖) (b+‖P w‖)) (le_max_left _ _)
  have d:=norm_sub_norm_le (P y) (P w)
  rw [rad,←map_sub] at d
  have big:b≤‖P (y-w)‖:=by linarith only [d,le_max_right ‖P x‖ (b+‖P w‖)]
  exact conn.isPreconnected.intermediate_value seed mem ((P.continuous.comp (continuous_id.sub continuous_const)).norm.continuousOn) ⟨small,big⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.through_an_actual_nonflat_height_mark_one_connected_physical_horizontal_slice_meets_every_larger_cylinder_about_every_spatial_center
