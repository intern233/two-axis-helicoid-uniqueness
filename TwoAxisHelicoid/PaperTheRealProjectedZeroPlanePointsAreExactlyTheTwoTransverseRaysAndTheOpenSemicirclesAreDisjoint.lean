import TwoAxisHelicoid.PaperEveryOffAxisZeroHeightPointIsAnInteriorPolarPointOfOneOfTheTwoTrueHalfPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval

/-- A real projected point of the actual zero plane is precisely a
point on one of the two transverse material rays. -/
theorem a_real_projected_zero_height_point_is_on_the_positive_or_negative_transverse_ray
    {m u:E3}(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (perp:inner ℝ m u=0)(pu:P u=1)(x:E3)(zero:inner ℝ m x=0)(real:(P x).im=0):
    x=‖x‖ • u ∨ x= -(‖x‖ • u):=by
  have fix(v:E3)(hv:inner ℝ m v=0):fixedNormalProjection m v=v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,real_inner_comm,hv,zero_smul,sub_zero]
  let c:ℝ:=(P x).re
  have cx:(c:ℂ)=P x:=Complex.ext (by rfl) (by simpa only [Complex.ofReal_im] using real.symm)
  have cn:‖x‖=|c|:=by rw [←Real.norm_eq_abs,←Complex.norm_real,cx,←iso,fix x zero]
  have same:x=c • u:=by
    have eq0:=iso (x-c • u)
    rw [map_sub,fix x zero,fix _ (by rw [real_inner_smul_right,perp,mul_zero]),map_sub,map_smul,pu,Complex.real_smul,mul_one,cx,sub_self,norm_zero] at eq0
    exact sub_eq_zero.mp (norm_eq_zero.mp eq0)
  rw [cn]
  rcases le_total 0 c with pos|neg
  · left;rw [abs_of_nonneg pos];exact same
  · right;rw [abs_of_nonpos neg,neg_smul,neg_neg];exact same

/-- Opposite open semicircles of a genuine complex polar projection
have opposite nonzero imaginary parts at every positive radial size. -/
theorem positive_and_negative_semicircular_physical_projection_points_cannot_coincide
    (t u:unitInterval)(t0:0<(t:ℝ))(t1:(t:ℝ)<1)(u0:0<(u:ℝ))(u1:(u:ℝ)<1)
    {r q:ℝ}(rp:0<r)(qp:0<q):
    (r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)≠ -((q:ℂ)*Complex.exp (((Real.pi*(u:ℝ):ℝ):ℂ)*Complex.I)):=by
  have pos(z:unitInterval)(lo:0<(z:ℝ))(hi:(z:ℝ)<1)(a:ℝ)(pa:0<a):
      0<((a:ℂ)*Complex.exp (((Real.pi*(z:ℝ):ℝ):ℂ)*Complex.I)).im:=by
    have tr:=Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos lo) (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hi)])
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_im,Complex.mul_I_re,Complex.mul_I_im,Complex.I_im,mul_one,neg_zero,Real.exp_zero,one_mul] using mul_pos pa tr
  intro eq
  have bad:=congrArg Complex.im eq
  rw [Complex.neg_im] at bad
  linarith only [pos t t0 t1 r rp,pos u u0 u1 q qp,bad]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_real_projected_zero_height_point_is_on_the_positive_or_negative_transverse_ray
#print axioms TwoAxisHelicoid.Paper.positive_and_negative_semicircular_physical_projection_points_cannot_coincide
