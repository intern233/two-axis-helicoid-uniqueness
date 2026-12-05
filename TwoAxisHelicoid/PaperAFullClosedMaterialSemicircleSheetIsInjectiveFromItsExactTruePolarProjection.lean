import TwoAxisHelicoid.PaperTheTwoGenuineExteriorHalfPlaneWallsTrapTheEntireMiddleHorizontalPlaneOfTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval
/-- For a genuine material semicircular sheet at positive radius, its exact
planar projection separates every pair of parameters including its edges. -/
theorem the_exact_semicircular_polar_projection_makes_the_whole_closed_material_sheet_injective
    {T:Type*}(P:T→ℂ){B:ℝ}(bp:0<B)(g:unitInterval×Ici B→T)
    (proj:∀t:unitInterval,∀r:Ici B,P (g (t,r))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)):
    Injective g:=by
  rintro ⟨t,r⟩ ⟨v,s⟩ eq
  let angle:=fun t:unitInterval=>((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I
  have unit(t:unitInterval):‖Complex.exp (angle t)‖=1:=by simp [angle,Complex.norm_exp]
  have rp:0<(r:ℝ):=bp.trans_le r.2
  have sp:0<(s:ℝ):=bp.trans_le s.2
  have p:(r:ℂ)*Complex.exp (angle t)=(s:ℂ)*Complex.exp (angle v):=(proj t r).symm.trans ((congrArg P eq).trans (proj v s))
  have lengths:=congrArg norm p
  simp only [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg rp.le,Real.norm_of_nonneg sp.le] at lengths
  have rs:r=s:=Subtype.ext lengths
  subst s
  have nonzero:(r:ℂ)≠0:=by exact_mod_cast rp.ne'
  have same:=mul_left_cancel₀ nonzero p
  have bound(a:unitInterval): -Real.pi<(angle a).im ∧ (angle a).im≤Real.pi:=by
    simp only [angle,Complex.mul_I_im,Complex.ofReal_re]
    exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le (mul_nonneg Real.pi_pos.le a.2.1),
      by simpa using mul_le_mul_of_nonneg_left a.2.2 Real.pi_pos.le⟩
  have eqAngle:=Complex.exp_inj_of_neg_pi_lt_of_le_pi (bound t).1 (bound t).2 (bound v).1 (bound v).2 same
  have imEq:=congrArg Complex.im eqAngle
  simp only [angle,Complex.mul_I_im,Complex.ofReal_re] at imEq
  have tv:t=v:=Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero imEq)
  rw [tv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_exact_semicircular_polar_projection_makes_the_whole_closed_material_sheet_injective
