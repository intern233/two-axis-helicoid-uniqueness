import TwoAxisHelicoid.PaperTheTwoGenuineExteriorHalfPlaneWallsTrapTheEntireMiddleHorizontalPlaneOfTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- At zero height the physical norm is the true polar radius. Off the real
projection axis, the actual point lies at an interior angle on precisely the
side of the plane determined by the sign of its projected imaginary part. -/
theorem any_off_axis_central_plane_point_has_a_genuine_interior_polar_parameter_on_its_signed_physical_half_plane
    {m:E3}(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (β:C(unitInterval,E3))(geom:∀t,inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    (v:E3)(plane:inner ℝ m v=0)(off:(P v).im≠0):
    ∃t:unitInterval,0<(t:ℝ) ∧ (t:ℝ)<1 ∧
    ((0<(P v).im ∧ v=‖v‖ • β t) ∨ ((P v).im<0 ∧ v= -(‖v‖ • β t))):=by
  have fix(x:E3)(hx:inner ℝ m x=0):fixedNormalProjection m x=x:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ x m=0 by rw [real_inner_comm];exact hx,zero_smul,sub_zero]
  have sep(x z:E3)(hx:inner ℝ m x=0)(hz:inner ℝ m z=0)(proj:P x=P z):x=z:=by
    have zero:=iso (x-z)
    rw [map_sub,fix x hx,fix z hz,map_sub,proj,sub_self,norm_zero] at zero
    exact sub_eq_zero.mp (norm_eq_zero.mp zero)
  have upper(x:E3)(hx:inner ℝ m x=0)(up:0<(P x).im):
      ∃t:unitInterval,0<(t:ℝ) ∧ (t:ℝ)<1 ∧ x=‖x‖ • β t:=by
    let w:=P x
    have pos:0<w.arg:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr up.le) (fun e=>up.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
    have less:w.arg<Real.pi:=Complex.arg_lt_pi_iff.mpr (Or.inr up.ne')
    have p:0<w.arg/Real.pi:=div_pos pos Real.pi_pos
    have q:w.arg/Real.pi<1:=(div_lt_one Real.pi_pos).mpr less
    let t:unitInterval:=⟨w.arg/Real.pi,p.le,q.le⟩
    refine ⟨t,p,q,sep _ _ hx (by rw [real_inner_smul_right,(geom t).1,mul_zero]) ?_⟩
    have rad:‖x‖=‖w‖:=(congrArg norm (fix x hx)).symm.trans (iso x)
    have phase:Real.pi*(t:ℝ)=w.arg:=by change Real.pi*(w.arg/Real.pi)=_;field_simp
    rw [map_smul,(geom t).2,phase,rad]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  rcases lt_or_gt_of_ne off with neg|pos
  · obtain ⟨t,p,q,atT⟩:=upper (-v) (by simp [plane]) (by simpa using neg)
    exact ⟨t,p,q,Or.inr ⟨neg,by simpa only [neg_neg,norm_neg] using congrArg Neg.neg atT⟩⟩
  · obtain ⟨t,p,q,atT⟩:=upper v plane pos
    exact ⟨t,p,q,Or.inl ⟨pos,atT⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_off_axis_central_plane_point_has_a_genuine_interior_polar_parameter_on_its_signed_physical_half_plane
