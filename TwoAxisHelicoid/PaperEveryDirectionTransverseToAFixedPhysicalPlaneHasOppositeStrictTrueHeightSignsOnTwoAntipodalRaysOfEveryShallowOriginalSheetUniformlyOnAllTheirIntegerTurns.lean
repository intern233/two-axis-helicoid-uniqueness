import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace

theorem the_actual_orthogonal_plane_coordinates_pair_with_any_spatial_direction_by_their_true_complex_real_inner_product
    {m:E3}(unit:‖m‖=1)(z:ℂ)(v:E3):
    inner ℝ (concentrationPlaneInclusion unit z) v=inner ℝ z (concentrationPlaneProjection unit v):=by
  let E:=normalReferencePlaneCoordinates unit
  change inner ℝ ((E z):E3) v=inner ℝ z (E.symm ((normalReferencePlane m).orthogonalProjectionOnto v))
  rw [←(normalReferencePlane m).inner_orthogonalProjectionOnto_eq_of_mem_left (E z) v]
  simpa only [E.apply_symm_apply] using E.inner_map_map z (E.symm ((normalReferencePlane m).orthogonalProjectionOnto v))

theorem the_angular_rays_in_the_fixed_physical_projection_are_periodic_in_turns_and_reverse_after_a_half_turn
    (t:ℝ)(j:ℕ):
    orientationRay ((t+j:ℝ):OrientationCircle)=orientationRay (t:OrientationCircle) ∧
    orientationRay ((t+j+1/2:ℝ):OrientationCircle)= -orientationRay (t:OrientationCircle):=by
  have ray(x:ℝ):orientationRay (x:OrientationCircle)=exp (((2*Real.pi*x:ℝ):ℂ)*I):=by
    simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have turn:exp (((2*Real.pi*(t+j):ℝ):ℂ)*I)=exp (((2*Real.pi*t:ℝ):ℂ)*I):=by
    rw [show (((2*Real.pi*(t+j):ℝ):ℂ)*I)=(((2*Real.pi*t:ℝ):ℂ)*I)+(j:ℂ)*(2*Real.pi*I) by push_cast;ring,exp_add,exp_nat_mul,exp_two_pi_mul_I,one_pow,mul_one]
  constructor
  · simpa only [ray] using turn
  · rw [ray,ray,show (((2*Real.pi*(t+j+1/2):ℝ):ℂ)*I)=(((2*Real.pi*(t+j):ℝ):ℂ)*I)+(Real.pi:ℂ)*I by push_cast;ring,exp_add,turn,exp_pi_mul_I,mul_neg_one]

/-- The lateral faces on each of arbitrarily many disjoint half-turn wedges
have strict opposite signs for any direction transverse to the sampled
normal, even with the true original sheet's cone error. -/
theorem a_nonaxial_physical_direction_has_strict_opposite_material_height_signs_on_two_antipodal_rays_on_every_turn_of_every_sufficiently_shallow_spiral
    {m:E3}(unit:‖m‖=1)(v:E3)(trans:concentrationPlaneProjection unit v≠0):
    ∃t≥0,∃η>0,∀(j:ℕ)(r:ℝ),0<r→∀x:E3,|inner ℝ x m|≤η*r →
      (concentrationPlaneProjection unit x=r • orientationRay ((t+j:ℝ):OrientationCircle) → inner ℝ x v<0) ∧
      (concentrationPlaneProjection unit x=r • orientationRay ((t+j+1/2:ℝ):OrientationCircle) → 0 < inner ℝ x v):=by
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let y:=P v
  have yp:0<‖y‖:=norm_pos_iff.mpr trans
  obtain ⟨b,hb⟩:=QuotientAddGroup.mk_surjective (planeOrientationDirection (-y))
  obtain ⟨k,kg⟩:=exists_nat_gt (-b)
  let t:ℝ:=b+k
  have tp:0≤t:=by dsimp [t];linarith
  have base:orientationRay (t:OrientationCircle)= ‖y‖⁻¹ • (-y):=by
    rw [show orientationRay (t:OrientationCircle)=orientationRay (b:OrientationCircle) from (the_angular_rays_in_the_fixed_physical_projection_are_periodic_in_turns_and_reverse_after_a_half_turn b k).1,hb,orientationRay_direction (neg_ne_zero.mpr trans),norm_neg]
  let η:=‖y‖/(2*(1+|inner ℝ m v|))
  have pos:0<2*(1+|inner ℝ m v|):=by positivity
  have hp:0<η:=div_pos yp pos
  have small:η*|inner ℝ m v| < ‖y‖:=by
    have eq:η*(2*(1+|inner ℝ m v|))=‖y‖:=div_mul_cancel₀ _ pos.ne'
    nlinarith only [eq,hp,mul_nonneg hp.le (abs_nonneg (inner ℝ m v))]
  refine ⟨t,tp,η,hp,?_⟩
  intro j r rp x thin
  obtain ⟨θ₀,θ₁⟩:=the_angular_rays_in_the_fixed_physical_projection_are_periodic_in_turns_and_reverse_after_a_half_turn t j
  have side:inner ℝ (orientationRay (t:OrientationCircle)) y= -‖y‖:=by
    rw [base,real_inner_smul_left,inner_neg_left,real_inner_self_eq_norm_sq];field_simp
  have law:= (the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1 x
  have height:inner ℝ x v=inner ℝ (P x) y+inner ℝ x m*inner ℝ m v:=by
    conv_lhs=>rw [←law]
    rw [inner_add_left,real_inner_smul_left,the_actual_orthogonal_plane_coordinates_pair_with_any_spatial_direction_by_their_true_complex_real_inner_product]
  have err:|inner ℝ x m*inner ℝ m v|<r*‖y‖:=by
    rw [abs_mul]
    calc |inner ℝ x m| * |inner ℝ m v|≤(η*r)*|inner ℝ m v|:=mul_le_mul_of_nonneg_right thin (abs_nonneg _)
         _=r*(η*|inner ℝ m v|):=by ring
         _<r*‖y‖:=mul_lt_mul_of_pos_left small rp
  constructor
  · intro pr
    rw [height,show P x=_ from pr,θ₀,real_inner_smul_left,side]
    linarith [(abs_lt.mp err).2]
  · intro pr
    rw [height,show P x=_ from pr,θ₁,real_inner_smul_left,inner_neg_left,side]
    linarith [(abs_lt.mp err).1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_orthogonal_plane_coordinates_pair_with_any_spatial_direction_by_their_true_complex_real_inner_product
#print axioms TwoAxisHelicoid.Paper.the_angular_rays_in_the_fixed_physical_projection_are_periodic_in_turns_and_reverse_after_a_half_turn
#print axioms TwoAxisHelicoid.Paper.a_nonaxial_physical_direction_has_strict_opposite_material_height_signs_on_two_antipodal_rays_on_every_turn_of_every_sufficiently_shallow_spiral
