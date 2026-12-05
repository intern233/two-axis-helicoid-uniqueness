import TwoAxisHelicoid.PaperOnTheShallowEquatorialPartOfEachPositivePrimaryLeafTheTrueSquaredSpatialRadiusAboutAnyNonzeroCentralSingularityIsUniformlyStrictlyConvexAlongEveryIntrinsicGeodesic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem elapsed_unit_speed_time_of_a_physically_strictly_radially_convex_curve_is_bounded_by_twice_the_sum_of_its_endpoint_distances
    {Z:ℝ→E3}{w:E3}{a b:ℝ}(ab:a<b)(sm:∀t∈Icc a b,ContDiffAt ℝ 2 Z t)
    (unit:∀t∈Icc a b,‖deriv Z t‖=1)
    (conv:∀t∈Ioo a b,1≤deriv (deriv (fun u=>‖Z u-w‖^2)) t):
    b-a≤2*(dist (Z a) w+dist (Z b) w):=by
  let f:=fun u=>‖Z u-w‖^2
  have cs:∀t∈Icc a b, ContDiffAt ℝ 2 f t:=fun t ht=>((sm t ht).sub contDiffAt_const).norm_sq ℝ
  have ds:∀t∈Icc a b,ContDiffAt ℝ 1 (deriv f) t:=fun t ht=>(cs t ht).derivWithin (m:=1) (by norm_num)
  obtain ⟨c,hc,slope⟩:=exists_deriv_eq_slope (deriv f) ab
    (fun t ht=>(ds t ht).continuousAt.continuousWithinAt)
    (fun t ht=>((ds t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by norm_num)).differentiableWithinAt)
  have lo:=conv c hc
  change 1≤deriv (deriv f) c at lo
  rw [slope,le_div_iff₀ (sub_pos.mpr ab)] at lo
  have bd:∀t∈Icc a b,|deriv f t|≤2*dist (Z t) w:=by
    intro t ht
    have v:=(((sm t ht).differentiableAt (by norm_num)).hasDerivAt.sub_const w).norm_sq
    have e:deriv f t=2*inner ℝ (Z t-w) (deriv Z t):=v.deriv
    rw [e,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),dist_eq_norm]
    have m:=abs_real_inner_le_norm (Z t-w) (deriv Z t)
    rw [unit t ht,mul_one] at m
    linarith
  have za:=(abs_le.mp (bd a ⟨le_rfl,ab.le⟩)).1
  have zb:=(abs_le.mp (bd b ⟨ab.le,le_rfl⟩)).2
  linarith

theorem shallow_equatorial_true_unit_speed_primary_leaf_geodesics_have_elapsed_time_bounded_by_twice_the_sum_of_their_true_endpoint_distances_to_the_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀{n w:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ w n) →
      ∀{y:E3},∀yr:y∈D.L\D.P,
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      letI:=D.atlas.intrinsicLeaf_isManifold yr
      let g:=D.atlas.intrinsicLeafInducedMetric yr
      ∀u:ℝ→IntrinsicBlowdownLeaf D.atlas y,∀a b:ℝ,a<b →
      let Z:=fun t=>(u t).position
      (∀t∈Icc a b,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 u t ∧ ‖deriv Z t‖=1) →
      (∀t∈Ioo a b,HasGeodesicEquationAt g u t ∧ inner ℝ (Z t) n≠inner ℝ w n ∧
        dist (Z t) w<‖w‖/4 ∧ |inner ℝ (Z t-w) n|<η*dist (Z t) w) →
      b-a≤2*(dist (Z a) w+dist (Z b) w):=by
  obtain ⟨η,ep,second⟩:=for_every_primary_leaf_geodesic_close_to_any_nonzero_flat_singularity_in_the_shallow_equatorial_cone_the_second_derivative_of_squared_spatial_radius_dominates_its_squared_physical_speed D
  refine ⟨η,ep,?_⟩
  intro n w ws nz flat y yr
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_isManifold yr
  intro g u a b ab Z sm good
  refine elapsed_unit_speed_time_of_a_physically_strictly_radially_convex_curve_is_bounded_by_twice_the_sum_of_its_endpoint_distances ab ?_ (fun t ht=>(sm t ht).2) ?_
  · intro t ht
    have h:=((D.atlas.intrinsicLeaf_position_immersion yr).1.of_le (show (2:WithTop ℕ∞)≤∞ by simp)).contMDiffAt.comp t (sm t ht).1
    exact contMDiffAt_iff_contDiffAt.mp h
  · intro t ht
    have e:=good t ht
    have q:=second ws nz flat yr u t (sm t ⟨ht.1.le,ht.2.le⟩).1 e.1 e.2.1 e.2.2.1 e.2.2.2
    change ‖deriv Z t‖^2≤_ at q
    simpa only [(sm t ⟨ht.1.le,ht.2.le⟩).2,one_pow] using q
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.elapsed_unit_speed_time_of_a_physically_strictly_radially_convex_curve_is_bounded_by_twice_the_sum_of_its_endpoint_distances
#print axioms TwoAxisHelicoid.Paper.shallow_equatorial_true_unit_speed_primary_leaf_geodesics_have_elapsed_time_bounded_by_twice_the_sum_of_their_true_endpoint_distances_to_the_singularity
