import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerSingularityEachActualPrimaryLeafOutsideTheVerticalConeHasItsCurvatureBoundedByDistanceToAnyFlatHeightOverSquaredDistanceToThatSingularity
import TwoAxisHelicoid.PaperThePrincipalCurvatureOfAnyPrimaryLeafAtItsRealSpatialPointEqualsTheCurvatureOfTheCanonicalAtlasPatchIndependentlyOfTheLeafBasePoint
import TwoAxisHelicoid.PaperLocalPhysicalGeodesicAcceleration
import TwoAxisHelicoid.PaperSquaredRadiusCurveConvexity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem for_every_primary_leaf_geodesic_close_to_any_nonzero_flat_singularity_in_the_shallow_equatorial_cone_the_second_derivative_of_squared_spatial_radius_dominates_its_squared_physical_speed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀{n w:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ w n) →
      ∀{y:E3},∀yr:y∈D.L\D.P,
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      letI:=D.atlas.intrinsicLeaf_isManifold yr
      let g:=D.atlas.intrinsicLeafInducedMetric yr
      ∀u:ℝ→IntrinsicBlowdownLeaf D.atlas y,∀t:ℝ,
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 u t → HasGeodesicEquationAt g u t →
      let Z:=fun b => (u b).position
      inner ℝ (Z t) n≠ inner ℝ w n → dist (Z t) w<‖w‖/4 →
      |inner ℝ (Z t-w) n|<η*dist (Z t) w →
      ‖deriv Z t‖^2≤deriv (deriv (fun b=>‖Z b-w‖^2)) t:=by
  obtain ⟨η,ep,C,cp,bd⟩:=at_any_nonzero_flat_singularity_each_regular_primary_leaf_in_its_equatorial_wedge_has_curvature_times_squared_radius_bounded_by_its_actual_distance_to_every_distinct_parallel_flat_level D
  let δ:=min η ((2*C)⁻¹)
  have dp:0<δ:=lt_min ep (inv_pos.mpr (by positivity))
  refine ⟨δ,dp,?_⟩
  intro n w ws nz flat y yr
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_isManifold yr
  intro g u t smooth geod Z diff near wedge
  let x:=(u t).position
  let xr:=D.atlas.leaf_subset_regular yr (u t).mem_leaf
  let Y:=IntrinsicBlowdownLeaf.cartesian D.atlas (x:=y)
  have ne:x≠w:=fun eq=>diff (congrArg (fun v:E3=>inner ℝ v n) eq)
  let d:=dist x w
  have pos:0<d:=dist_pos.mpr ne
  have orig:=bd ws nz flat x xr ne near (wedge.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le)) _ flat diff
  have eq:=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr (u t)
  have eq':=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas xr ⟨x,D.atlas.mem_leaf_self x⟩
  have trueK:surfaceCurvatureScale Y (u t)=_:=eq.trans eq'.symm
  change d^2*_≤C*|inner ℝ x n-inner ℝ w n| at orig
  rw [←trueK] at orig
  have cmp:|inner ℝ (x-w) n|<((2*C)⁻¹)*d:=wedge.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le)
  rw [inner_sub_left] at cmp
  have ksmall:d*surfaceCurvatureScale Y (u t)≤1/2:=by
    have up:=mul_le_mul_of_nonneg_left cmp.le cp.le
    have inv:C*((2*C)⁻¹*d)=d/2:=by field_simp
    rw [inv] at up
    nlinarith only [orig.trans up,pos]
  obtain ⟨sm,iso,reg,mn⟩:=D.atlas.intrinsicLeaf_minimal_data yr
  have acc:=actual_minimal_geodesic_ambient_acceleration_bound g Y sm iso u t smooth geod (reg _) (mn _)
  have ident:(coordinateToEuclidean ∘ Y ∘ u)=Z:=funext fun b=>surfaceEuclidean_toCartesian _
  rw [ident] at acc
  have cZ:ContDiffAt ℝ 2 Z t:=by
    have h:=((D.atlas.intrinsicLeaf_position_immersion yr).1.of_le (show (2:WithTop ℕ∞)≤∞ by simp)).contMDiffAt.comp t smooth
    exact (contMDiffAt_iff_contDiffAt.mp h)
  have val:=physical_curve_squared_radius_acceleration_error cZ w acc
  have metric:‖Z t-w‖=d:=rfl
  rw [metric] at val
  have bound:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ksmall (by norm_num:0≤(2:ℝ))) (sq_nonneg ‖deriv Z t‖)
  linarith only [(abs_le.mp val).1,bound]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_every_primary_leaf_geodesic_close_to_any_nonzero_flat_singularity_in_the_shallow_equatorial_cone_the_second_derivative_of_squared_spatial_radius_dominates_its_squared_physical_speed
