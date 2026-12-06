import TwoAxisHelicoid.PaperOutsideASufficientlyLargeOriginalCylinderEveryNonprincipalPositiveHeightComponentLiesInAnyAssignedEquatorialConeAndItsMeasuredMaterialNormalIsUniformlyTransverseToTheProjectionPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem in_one_fixed_physical_equatorial_cone_of_the_original_surface_the_material_polar_normal_error_and_radius_weighted_curvature_simultaneously_tend_uniformly_to_zero
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    ∃η>0,∀τ>0,∃R>0,∀p:s.carrier,R≤‖P (X p)‖→|H p|≤η*‖P (X p)‖→
       ‖P (X p)‖*surfaceCurvatureScale s.position p<τ ∧ (‖N (X p)-m‖<τ ∨ ‖N (X p)+m‖<τ):=by
  intro X P H
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨η,ηp,get⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  refine ⟨η,ηp,?_⟩
  intro τ tp
  obtain ⟨δ,δp,all⟩:=get η ⟨ηp,le_rfl⟩ τ tp
  let a:=δ/2
  have ap:0<a:=half_pos δp
  refine ⟨1/a,one_div_pos.mpr ap,?_⟩
  intro p far low
  let r:=‖P (X p)‖
  have rp:0<r:=(one_div_pos.mpr ap).trans_le far
  have scale:1≤a*r:=by rw [mul_comm a r];exact (div_le_iff₀ ap).mp far
  have nr:‖P (a • X p)‖=a*r:=by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
  have hw:|inner ℝ (a • X p) m|≤8*η*(a*r):=by
    rw [real_inner_smul_left,abs_mul,abs_of_pos ap]
    change a*|H p|≤_
    have t:=mul_le_mul_of_nonneg_left low ap.le
    change a*|H p|≤a*(η*r) at t
    nlinarith only [t,show 0≤a*(η*r) from mul_nonneg ap.le (mul_nonneg ηp.le rp.le)]
  obtain ⟨curv,pole⟩:=all a ⟨ap,half_lt_self δp⟩ (a*r) scale m mu (Or.inl (by rw [sub_self,norm_zero];exact ηp.le)) p nr hw
  have rate:a/(a*r)=1/r:=by field_simp
  rw [rate,←div_eq_mul_one_div] at curv
  exact ⟨mul_comm _ r ▸ (lt_div_iff₀ rp).mp curv,pole⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_one_fixed_physical_equatorial_cone_of_the_original_surface_the_material_polar_normal_error_and_radius_weighted_curvature_simultaneously_tend_uniformly_to_zero
