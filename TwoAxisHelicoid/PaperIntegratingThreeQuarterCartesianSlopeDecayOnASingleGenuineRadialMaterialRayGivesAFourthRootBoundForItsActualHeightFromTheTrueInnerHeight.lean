import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfTheLogarithmicMaterialHeightControlsItsEntireRealDerivativeInEveryDirectionWithOnlyItsPhysicalRadiusFactor
import TwoAxisHelicoid.PaperOnAFinitePhysicalRectangleTheActualDominantHorizontalGraphDifferentialGivesUniformQuadraticRelativePositionErrorFromTheSlopeBoundAlone
import TwoAxisHelicoid.PaperRadialExponentialFluxBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem three_quarter_absolute_cartesian_slope_decay_on_a_true_logarithmic_ray_controls_its_actual_height_displacement_by_four_times_the_true_inner_radius_and_slope_charge_times_the_fourth_root_growth
    (h:ℂ→ℝ)(x t C:ℝ)(ray:∀y≥0,let z:=physicalSpiralLogPoint (x+y) t
      DifferentiableAt ℝ h z ∧ ‖materialCartesianSlopeOfLogHeight h 1 z‖≤C*Real.exp (-(3/4)*y))
    {y:ℝ}(yp:0≤y):|h (physicalSpiralLogPoint (x+y) t)-h (physicalSpiralLogPoint x t)|≤4*C*Real.exp x*(Real.exp (y/4)-1):=by
  let z(s:ℝ):=physicalSpiralLogPoint (x+4*s) t
  let f(s:ℝ):=h (z s)
  have jet(s:ℝ)(sp:0≤ s):HasDerivAt f ((4:ℝ)*fderiv ℝ h (z s) 1) s:=by
    have d0:HasDerivAt (fun v:ℝ=>x+4*v) 4 s:=by simpa using (((hasDerivAt_id s).const_mul (4:ℝ)).const_add x)
    have d1:HasDerivAt z (4:ℂ) s:=by simpa only [z,Function.comp_def,smul_eq_mul,mul_one,Complex.real_smul,Complex.ofReal_ofNat] using (physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives (x+4*s) t).1.scomp s d0
    have now:=(ray (4*s) (by linarith)).1.hasFDerivAt.comp_hasDerivAt s d1
    have eq:(4:ℂ)=(4:ℝ) • (1:ℂ):=by simp
    change HasDerivAt f (4*fderiv ℝ h (z s) 1) s
    simpa only [z,f,Function.comp_def,eq,map_smul,smul_eq_mul] using now
  have cont:ContinuousOn f (Ici 0):=fun s hs=>(jet s hs).continuousAt.continuousWithinAt
  have bound(s:ℝ)(sp:0<s):|deriv f s|≤4*C*Real.exp x*Real.exp s:=by
    rw [(jet s sp.le).deriv,abs_mul,abs_of_pos (by norm_num:0<(4:ℝ))]
    have d0:=(ray (4*s) (by linarith)).1
    have est:=the_operator_norm_of_the_actual_log_height_differential_is_bounded_by_its_genuine_cartesian_slope_times_its_true_radius h zero_lt_one (z s) d0
    have direct:|fderiv ℝ h (z s) 1|≤‖fderiv ℝ h (z s)‖:=by simpa only [Real.norm_eq_abs,norm_one,mul_one] using (fderiv ℝ h (z s)).le_opNorm 1
    have radius:‖materialHorizontalLogProjection 1 (z s)‖=Real.exp (x+4*s):=by simp only [materialHorizontalLogProjection,Complex.ofReal_one,mul_one,Complex.norm_exp,z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    rw [radius] at est
    have bd:=direct.trans (est.trans (mul_le_mul_of_nonneg_right (ray (4*s) (by linarith)).2 (Real.exp_pos _).le))
    apply (mul_le_mul_of_nonneg_left bd (by norm_num:0≤(4:ℝ))).trans_eq
    rw [show 4*(C*Real.exp (-(3/4)*(4*s))*Real.exp (x+4*s))=4*C*(Real.exp (-(3/4)*(4*s))*Real.exp (x+4*s)) by ring,←Real.exp_add,show -(3/4)*(4*s)+(x+4*s)=x+s by ring,Real.exp_add]
    ring
  have valid:=radial_exponential_flux_difference f (4*C*Real.exp x) cont (fun s sp=>⟨(jet s sp.le).differentiableAt,bound s sp⟩) (t:=y/4) (by positivity)
  simpa only [f,z,show 4*(y/4)=y by ring,mul_zero,add_zero] using valid
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.three_quarter_absolute_cartesian_slope_decay_on_a_true_logarithmic_ray_controls_its_actual_height_displacement_by_four_times_the_true_inner_radius_and_slope_charge_times_the_fourth_root_growth
