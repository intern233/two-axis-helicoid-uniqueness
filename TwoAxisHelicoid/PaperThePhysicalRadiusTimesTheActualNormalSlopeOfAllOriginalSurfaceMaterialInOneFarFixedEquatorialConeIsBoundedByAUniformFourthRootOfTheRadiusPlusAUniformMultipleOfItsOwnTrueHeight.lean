import TwoAxisHelicoid.PaperOnEachOriginalUnmarkedSurfaceOneFixedInfiniteReferenceSpiralSuppliesAtEveryFarPhysicalRadiusAndAzimuthARealMaterialPointWithItsActualHeightAndRadiusTimesNormalSlopeOfAtMostFourthRootGrowth
import TwoAxisHelicoid.PaperOnEveryGenuineFarVerticalFiberInsideOneFixedEquatorialConeAllOriginalMaterialNormalSlopesAreUniformlyLipschitzAsFunctionsOfTheirActualHeightsWithExactInverseRadiusFactor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem one_pair_of_surface_constants_bounds_the_true_logarithmic_speed_at_every_far_original_material_mark_of_one_fixed_equatorial_cone_by_the_fourth_root_of_its_physical_radius_plus_the_absolute_physical_height_without_any_individual_spiral_cost
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H(p:s.carrier):=inner ℝ (X p) m
    let S(p:s.carrier):=cartesianSlopeFromPhysicalNormal mu (N (X p))
    ∃d>0,∃R₀>0,∃C>0,∃K>0,∀p:s.carrier,
      let R:=‖P (X p)‖
      R₀<R → |H p|≤d*R → R*‖S p‖≤C*R^(1/4:ℝ)+K*|H p|:=by
  intro X P H S
  obtain ⟨d,dp,R₀,Rp,K,kp,pairs⟩:=in_one_fixed_positive_equatorial_cone_on_every_far_original_fiber_the_difference_of_any_two_physical_normal_slopes_times_their_common_projected_radius_is_uniformly_bounded_by_their_actual_vertical_height_difference s normal mu fixed
  obtain ⟨R₁,R₁p,C,cp,refs⟩:=on_every_far_original_vertical_fiber_one_fixed_real_infinite_spiral_supplies_a_material_reference_whose_absolute_physical_height_and_radius_times_physical_normal_slope_grow_by_at_most_the_fourth_root_of_the_unscaled_radius s normal mu fixed
  let T:=4*(|Real.log (C/d)|+1)
  let B:=max R₀ (max R₁ (Real.exp T))
  refine ⟨d,dp,B,Rp.trans_le (le_max_left ..),C+K*C,by positivity,K,kp,?_⟩
  intro p R far low
  have r0:R₀<R:=(le_max_left ..).trans_lt far
  have rp:0<R:=Rp.trans r0
  have r1:R₁≤R:=((le_max_left ..).trans (le_max_right ..)).trans far.le
  have rt:Real.exp T≤R:=((le_max_right ..).trans (le_max_right ..)).trans far.le
  have tt:T≤Real.log R:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) rt
  let E:=Real.exp (Real.log R/4)
  have epos:0<E:=Real.exp_pos _
  have eqRpow:E=R^(1/4:ℝ):=by rw [Real.rpow_def_of_pos rp];dsimp only [E];congr 1;ring
  have cheap:C*E≤d*R:=by
    have d1:Real.log (C/d)≤(3/4)*Real.log R:=by dsimp only [T] at tt;linarith only [tt,le_abs_self (Real.log (C/d)),abs_nonneg (Real.log (C/d))]
    have cmp:=Real.exp_le_exp.mpr d1
    rw [Real.exp_log (div_pos cp dp)] at cmp
    have product:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cmp epos.le) dp.le
    have id:Real.exp ((3/4)*Real.log R)*E=R:=by dsimp only [E];rw [←Real.exp_add,show (3/4)*Real.log R+Real.log R/4=Real.log R by ring,Real.exp_log rp]
    rwa [id,show d*(C/d*E)=C*E by field_simp] at product
  let ray:Circle:=⟨R⁻¹ • P (X p),by change R⁻¹ • P (X p)∈sphere (0:ℂ) 1;rw [mem_sphere_zero_iff_norm];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)];exact inv_mul_cancel₀ rp.ne'⟩
  let t:=orientationCircleHomeomorph.symm ray
  let v:=AddCircle.equivIco (1:ℝ) 0 t
  let u:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
  have foot:R • orientationRay (u.val:OrientationCircle)=P (X p):=by
    have mcast:((u.val:ℝ):OrientationCircle)=t:=by change ((AddCircle.equivIco (1:ℝ) 0 t).val:OrientationCircle)=t;exact AddCircle.coe_equivIco
    rw [mcast]
    change R • ((orientationCircleHomeomorph (orientationCircleHomeomorph.symm ray):Circle):ℂ)=_
    rw [Homeomorph.apply_symm_apply]
    change R • R⁻¹ • P (X p)=_
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  obtain ⟨q,proj,height,vel⟩:=refs R r1 u
  change |H q|≤C*E at height
  change R*‖S q‖≤C*E at vel
  have diff:=pairs p q r0 (proj.trans foot) low (height.trans cheap)
  have tri:=norm_add_le (S p-S q) (S q)
  rw [sub_add_cancel,norm_sub_rev] at tri
  have pay:=mul_le_mul_of_nonneg_left tri rp.le
  rw [mul_add] at pay
  rw [←eqRpow]
  have ht:=abs_sub (H q) (H p)
  nlinarith only [pay,diff,vel,mul_le_mul_of_nonneg_left ht kp.le,mul_le_mul_of_nonneg_left height kp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_pair_of_surface_constants_bounds_the_true_logarithmic_speed_at_every_far_original_material_mark_of_one_fixed_equatorial_cone_by_the_fourth_root_of_its_physical_radius_plus_the_absolute_physical_height_without_any_individual_spiral_cost
