import TwoAxisHelicoid.PaperACanonicalLogarithmAtEveryMaterialProjectionPointHasGenuineLocalInverseDerivativesAndPreservesTheSignOfEveryActualDiskTransitionJacobian
import TwoAxisHelicoid.SublinearSeparationLogFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem genuine_material_slope_coordinate_formula {h:ℂ→ℝ}{R:ℝ}(rp:0<R)(z:ℂ)(dh:DifferentiableAt ℝ h z):
    let q:=materialHorizontalLogProjection R z
    materialCartesianSlopeOfLogHeight h R z=⟨fderiv ℝ h z q⁻¹,fderiv ℝ h z (I*q⁻¹)⟩:=by
  intro q
  obtain ⟨_,atZ,_,inv,_,_⟩:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative rp z
  let A:=fderiv ℝ h z
  have hh:HasFDerivAt h A (materialHorizontalLogInverse R z q):=by rw [show materialHorizontalLogInverse R z q=z from atZ];exact dh.hasFDerivAt
  have app(v:ℂ):fderiv ℝ (h ∘ materialHorizontalLogInverse R z) q v=A (v*q⁻¹):=by rw [(hh.comp q (inv.hasFDerivAt.restrictScalars ℝ)).fderiv];rfl
  apply Complex.ext
  · change fderiv ℝ (h ∘ materialHorizontalLogInverse R z) q 1=A q⁻¹
    rw [app,one_mul]
  · exact app I
theorem the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius {h:ℂ→ℝ}{R:ℝ}(rp:0<R)(z:ℂ)(dh:DifferentiableAt ℝ h z):
    ‖materialCartesianSlopeOfLogHeight h R z‖^2=sublinearSepGradSq (fun w=>h w/R) z/(Real.exp z.re)^2:=by
  let q:=materialHorizontalLogProjection R z
  let A:=fderiv ℝ h z
  have de(v:ℂ):(A v)^2+(A (I*v))^2=‖v‖^2*((A 1)^2+(A I)^2):=by
    rw [real_linear_complex_expansion A v,real_linear_complex_expansion A (I*v),Complex.I_mul_re,Complex.I_mul_im,Complex.sq_norm,Complex.normSq_apply]
    simp only [smul_eq_mul];ring
  have df:fderiv ℝ (fun w=>h w/R) z=R⁻¹ • A:=by
    have eq:(fun w=>h w/R)=R⁻¹ • h:=by funext w;change h w/R=R⁻¹*h w;ring
    rw [eq];exact (dh.hasFDerivAt.const_smul R⁻¹).fderiv
  have nq:‖q‖=Real.exp z.re*R:=by rw [show q=Complex.exp z*(R:ℂ) from rfl,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
  have form:=genuine_material_slope_coordinate_formula rp z dh
  rw [form,Complex.sq_norm,Complex.normSq_apply]
  change A q⁻¹*A q⁻¹+A (I*q⁻¹)*A (I*q⁻¹)=_
  rw [←sq,←sq,de,norm_inv,nq]
  unfold sublinearSepGradSq
  rw [df]
  simp only [smul_apply,smul_eq_mul]
  field_simp
theorem the_genuine_material_cartesian_slope_of_a_height_difference_is_the_difference_of_the_two_genuine_cartesian_slopes {h g:ℂ→ℝ}{R:ℝ}(rp:0<R)(z:ℂ)(dh:DifferentiableAt ℝ h z)(dg:DifferentiableAt ℝ g z):
    materialCartesianSlopeOfLogHeight (fun w=>h w-g w) R z=materialCartesianSlopeOfLogHeight h R z-materialCartesianSlopeOfLogHeight g R z:=by
  change materialCartesianSlopeOfLogHeight (h-g) R z=_
  rw [genuine_material_slope_coordinate_formula rp z (dh.sub dg),genuine_material_slope_coordinate_formula rp z dh,genuine_material_slope_coordinate_formula rp z dg]
  rw [(dh.hasFDerivAt.sub dg.hasFDerivAt).fderiv]
  apply Complex.ext <;> rfl
theorem the_genuine_material_cartesian_slope_of_an_integral_turn_translate_is_the_slope_at_the_translated_point {h:ℂ→ℝ}{R k:ℝ}(rp:0<R)(period:Complex.exp ((k:ℂ)*I)=1)(z:ℂ)(dh:DifferentiableAt ℝ h (z+k • I)):
    materialCartesianSlopeOfLogHeight (fun w=>h (w+k • I)) R z=materialCartesianSlopeOfLogHeight h R (z+k • I):=by
  have d:DifferentiableAt ℝ (fun w=>h (w+k • I)) z:=dh.comp z (differentiableAt_id.add_const _)
  rw [genuine_material_slope_coordinate_formula rp z d,genuine_material_slope_coordinate_formula rp _ dh,fderiv_comp_add_right]
  have q:materialHorizontalLogProjection R (z+k • I)=materialHorizontalLogProjection R z:=by simp only [materialHorizontalLogProjection,Complex.exp_add,Complex.real_smul,period,mul_one]
  rw [q]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_material_slope_coordinate_formula
#print axioms TwoAxisHelicoid.Paper.the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius
#print axioms TwoAxisHelicoid.Paper.the_genuine_material_cartesian_slope_of_an_integral_turn_translate_is_the_slope_at_the_translated_point
