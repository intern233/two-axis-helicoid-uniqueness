import TwoAxisHelicoid.PaperAnyTrueUnitSpeedPrimaryLeafGeodesicRemainingInTheShallowEquatorialConeHasItsTravelTimeControlledByTheSumOfItsActualEndpointDistancesFromTheCentralSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem the_true_remaining_length_of_a_shallow_equatorial_unit_speed_primary_geodesic_ending_at_the_nonzero_singularity_is_between_its_spatial_distance_and_twice_that_distance
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀{n w:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ w n) →
      ∀{y:E3},∀yr:y∈D.L\D.P,
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      letI:=D.atlas.intrinsicLeaf_isManifold yr
      let g:=D.atlas.intrinsicLeafInducedMetric yr
      ∀u:ℝ→IntrinsicBlowdownLeaf D.atlas y,∀a T:ℝ,a<T →
      let Z:=fun t=>(u t).position
      (∀t∈Ico a T,ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 u t ∧ ‖deriv Z t‖=1) →
      (∀t∈Ioo a T,HasGeodesicEquationAt g u t ∧ inner ℝ (Z t) n≠inner ℝ w n ∧
        dist (Z t) w<‖w‖/4 ∧ |inner ℝ (Z t-w) n|<η*dist (Z t) w) →
      Tendsto Z (𝓝[<] T) (𝓝 w) →
      ∀t∈Ico a T, dist (Z t) w≤T-t ∧ T-t≤2*dist (Z t) w:=by
  obtain ⟨η,ep,bound⟩:=shallow_equatorial_true_unit_speed_primary_leaf_geodesics_have_elapsed_time_bounded_by_twice_the_sum_of_their_true_endpoint_distances_to_the_singularity D
  refine ⟨η,ep,?_⟩
  intro n w ws nz flat y yr
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_isManifold yr
  intro g u a T _ Z sm good tend t ht
  have later:∀ᶠ b in 𝓝[<] T,b∈Ioo t T:=Ioo_mem_nhdsLT ht.2
  have tim:Tendsto (fun b:ℝ=>b-t) (𝓝[<] T) (𝓝 (T-t)):=tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.sub continuous_const).continuousAt
  have geom:Tendsto (fun b=>dist (Z b) w) (𝓝[<] T) (𝓝 0):=by simpa using tend.dist (tendsto_const_nhds (x:=w))
  constructor
  · have lt:Tendsto (fun b=>dist (Z b) (Z t)) (𝓝[<] T) (𝓝 (dist w (Z t))):=tend.dist tendsto_const_nhds
    rw [dist_comm]
    apply le_of_tendsto_of_tendsto lt tim
    filter_upwards [later] with b hb
    have inc:∀c∈Icc t b,c∈Ico a T:=fun c hc=>⟨ht.1.trans hc.1,hc.2.trans_lt hb.2⟩
    have ds:∀c∈Icc t b,DifferentiableAt ℝ Z c:=by
      intro c hc
      have m:=((D.atlas.intrinsicLeaf_position_immersion yr).1.of_le (show (2:WithTop ℕ∞)≤∞ by simp)).contMDiffAt.comp c (sm c (inc c hc)).1
      exact (contMDiffAt_iff_contDiffAt.mp m).differentiableAt (by norm_num)
    have e:‖Z b-Z t‖≤1*‖b-t‖:=(convex_Icc t b).norm_image_sub_le_of_norm_deriv_le ds (fun c hc=>(sm c (inc c hc)).2.le) (left_mem_Icc.mpr hb.1.le) (right_mem_Icc.mpr hb.1.le)
    simpa only [dist_eq_norm,one_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb.1.le)] using e
  · have upp:Tendsto (fun b=>2*(dist (Z t) w+dist (Z b) w)) (𝓝[<] T) (𝓝 (2*dist (Z t) w)):=by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=dist (Z t) w)).add geom)
    apply le_of_tendsto_of_tendsto tim upp
    filter_upwards [later] with b hb
    exact bound ws nz flat yr u t b hb.1
      (fun c hc=>sm c ⟨ht.1.trans hc.1,hc.2.trans_lt hb.2⟩)
      (fun c hc=>good c ⟨ht.1.trans_lt hc.1,hc.2.trans hb.2⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_remaining_length_of_a_shallow_equatorial_unit_speed_primary_geodesic_ending_at_the_nonzero_singularity_is_between_its_spatial_distance_and_twice_that_distance
