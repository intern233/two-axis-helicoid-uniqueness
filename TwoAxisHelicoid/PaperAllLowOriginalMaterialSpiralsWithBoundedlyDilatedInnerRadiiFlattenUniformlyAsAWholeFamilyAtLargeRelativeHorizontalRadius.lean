import TwoAxisHelicoid.PaperOnEachActualInfiniteOriginalMaterialSpiralAllFiveInteriorTurnsHaveThreeQuarterPowerAbsoluteCartesianSlopeDecayAndFourthRootGrowthOfTheTrueAngularHeightVelocity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

theorem the_actual_cartesian_slopes_read_from_all_low_material_in_one_fixed_equatorial_cone_flatten_together_at_infinite_radius_uniformly_over_every_bounded_range_of_inner_dilations
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(un:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection un
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀A>0,∀v>0,∃T≥1,∀a∈Ioc (0:ℝ) A,∀r≥T,∀q:s.carrier,
      ‖P (a • X q)‖=r→|inner ℝ (a • X q) m|≤8*ε*r→‖cartesianSlopeFromPhysicalNormal un (N (X q))‖≤v:=by
  intro X P
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ un fixed
  obtain ⟨η,ηp,all⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  refine ⟨η,ηp,?_⟩
  intro ε eb A ap v vp
  let τ:=min (v/2) (1/2)
  have tp:0<τ:=lt_min (by positivity) (by norm_num)
  obtain ⟨d,dp,flat⟩:=all ε eb τ tp
  refine ⟨max 1 (A/d+1),le_max_left ..,?_⟩
  intro a ha r hr q base low
  have rp:0<r:=zero_lt_one.trans_le ((le_max_left ..).trans hr)
  let c:=a/r
  have cp:0<c:=div_pos ha.1 rp
  have cd:c<d:=by
    apply (div_lt_iff₀ rp).mpr
    have t:A/d<r:=by linarith only [(le_max_right 1 (A/d+1)).trans hr]
    have raw:=(div_lt_iff₀ dp).mp t
    linarith only [raw,ha.2,mul_comm r d]
  have res:a • X q=r • (c • X q):=by rw [smul_smul]; dsimp only [c]; rw [mul_div_cancel₀ _ rp.ne']
  have proj:‖P (c • X q)‖=1:=by
    rw [res,map_smul,norm_smul,Real.norm_of_nonneg rp.le] at base
    exact (mul_left_cancel₀ rp.ne' (by simpa only [mul_one] using base : r*‖P (c • X q)‖=r*1))
  have height:|inner ℝ (c • X q) m|≤8*ε:=by
    rw [res,real_inner_smul_left,abs_mul,abs_of_pos rp] at low
    exact le_of_mul_le_mul_left (low.trans_eq (mul_comm _ _)) rp
  have nd:=(flat c ⟨cp,cd⟩ 1 le_rfl m un (Or.inl (by rw [sub_self,norm_zero];exact eb.1.le)) q proj (by simpa only [mul_one] using height)).2
  exact (the_true_cartesian_slope_read_from_either_normal_pole_has_norm_at_most_twice_the_unoriented_normal_error un tp.le (min_le_right ..) (nd.imp le_of_lt le_of_lt)).trans (by dsimp [τ];linarith only [min_le_left (v/2) (1/2:ℝ)])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_cartesian_slopes_read_from_all_low_material_in_one_fixed_equatorial_cone_flatten_together_at_infinite_radius_uniformly_over_every_bounded_range_of_inner_dilations
