import TwoAxisHelicoid.PaperEverySpatiallyConvergingOriginalMaterialSequenceAtARegularFirstMergerPointHasExactCurvatureConvergenceToThePrincipalCurvatureOfItsTrueIntrinsicLeaf
import TwoAxisHelicoid.PaperAtEveryNonzeroSingularityOfOneSpecifiedOriginalBlowdownTheSameFullFilterHasUniformCurvatureOnAllProportionalWindowsAboutItsActualEquatorialCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- The estimate is for the first fundamental form of the primary leaf at the specified
regular point. The aperture is common to all its nonzero flat singularities. -/
theorem in_the_equatorial_wedge_about_any_nonzero_first_merger_singularity_the_true_intrinsic_leaf_principal_curvature_times_distance_is_at_most_forty_eight
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀{n o:E3},o∈D.P → o≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ o n) → 
      ∀x:E3,∀ xr : x ∈ D.L\D.P,x≠o → dist x o<‖o‖/4 → |inner ℝ (x-o) n|<η*dist x o → 
        letI:=D.atlas.intrinsicLeafTopology xr
        letI:=D.atlas.intrinsicLeafChartedSpace xr
        dist x o*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩≤48:=by
  obtain ⟨η,ep,wedge⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  refine ⟨η,ep,?_⟩
  intro n o os no flat x xr xo close narrow
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  obtain ⟨p,approach⟩:=local_set_hits_have_full_converging_selection
    (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (D.hits x xr.1)
  have conv:=approach.mono_left D.finer
  have cur:=every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf D xr p conv
  obtain ⟨_,bound⟩:=wedge os no flat x xo close narrow
  apply le_of_tendsto (cur.const_mul (dist x o))
  filter_upwards [bound,Metric.tendsto_nhds.mp conv (η*dist x o) (mul_pos ep (dist_pos.mpr xo))] with i all near
  exact all (p i) near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_the_equatorial_wedge_about_any_nonzero_first_merger_singularity_the_true_intrinsic_leaf_principal_curvature_times_distance_is_at_most_forty_eight
