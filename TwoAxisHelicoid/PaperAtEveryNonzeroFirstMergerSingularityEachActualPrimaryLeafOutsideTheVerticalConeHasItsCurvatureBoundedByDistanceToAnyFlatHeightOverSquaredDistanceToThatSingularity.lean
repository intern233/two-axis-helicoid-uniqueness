import TwoAxisHelicoid.PaperTheIntrinsicPrincipalCurvatureOfAPrimaryLeafInAScaleInvariantOriginalWindowAboveASupportingPlaneIsBoundedByItsHeightOverSquaredPhysicalWindowLength
import TwoAxisHelicoid.PaperAtEveryNonzeroSingularityOfOneSpecifiedOriginalBlowdownTheSameFullFilterHasUniformCurvatureOnAllProportionalWindowsAboutItsActualEquatorialCone
import TwoAxisHelicoid.PaperEveryFiniteHeightGapAboveANonzeroSingularEndpointContainsEntireOutwardLogarithmicSingleLeafSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem at_any_nonzero_flat_singularity_each_regular_primary_leaf_in_its_equatorial_wedge_has_curvature_times_squared_radius_bounded_by_its_actual_distance_to_every_distinct_parallel_flat_level
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∃C>0,∀{n o:E3},o∈D.P → o≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ o n) →
      ∀x:E3,∀xr:x∈D.L\D.P,x≠o → dist x o<‖o‖/4 → |inner ℝ (x-o) n|<η*dist x o →
      ∀b:ℝ,IsFlatBlowdownPlane D.atlas n b → inner ℝ x n≠b →
        letI:=D.atlas.intrinsicLeafTopology xr
        letI:=D.atlas.intrinsicLeafChartedSpace xr
        (dist x o)^2*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩
          ≤ C*|inner ℝ x n-b|:=by
  obtain ⟨η,ep,wedge⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨C,cp,estimate⟩:=for_any_regular_primary_leaf_a_proportional_original_curvature_window_and_a_true_supporting_affine_plane_bound_its_actual_principal_curvature_by_height_over_squared_window_length D ep 48
  refine ⟨η,ep,C,cp,?_⟩
  intro n o os onz plane x xr xo small low b flat different
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  obtain ⟨_,window⟩:=wedge os onz plane x xo small low
  have run:=estimate x xr (dist x o) (dist_pos.mpr xo) window
  rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr different with pos|neg
  · have value:=run n flat.1 b (fun v hv=>by rw [real_inner_comm v n];exact pos v hv)
    rwa [real_inner_comm x n,←abs_of_pos (sub_pos.mpr (pos _ (D.atlas.mem_leaf_self x)))] at value
  · have value:=run (-n) (by simpa only [norm_neg] using flat.1) (-b) (fun v hv=>by
      rw [inner_neg_left,real_inner_comm];exact neg_lt_neg (neg v hv))
    rw [inner_neg_left,real_inner_comm x n,sub_neg_eq_add,add_comm (-(inner ℝ x n)) b,←sub_eq_add_neg b _] at value
    rw [abs_of_neg (sub_neg.mpr (neg _ (D.atlas.mem_leaf_self x))),neg_sub]
    exact value
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_nonzero_flat_singularity_each_regular_primary_leaf_in_its_equatorial_wedge_has_curvature_times_squared_radius_bounded_by_its_actual_distance_to_every_distinct_parallel_flat_level
