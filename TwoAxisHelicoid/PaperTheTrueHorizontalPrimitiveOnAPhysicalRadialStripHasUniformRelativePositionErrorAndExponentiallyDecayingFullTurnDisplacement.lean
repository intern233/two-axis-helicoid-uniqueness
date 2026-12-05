import TwoAxisHelicoid.PaperTheRadialChangeOfTheAngularIntegralOfTheGaussCoordinateAgainstTheLogarithmicHorizontalDifferentialIsControlledByPhysicalFullTurnDifferences
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory
open scoped Interval
private theorem bound_complex_displacement_by_a_real_majorant
    (F V:ℝ→ℂ)(H B:ℝ→ℝ){a b:ℝ}(ab:a≤b)
    (dF:∀t∈Icc a b,HasDerivAt F (V t) t)(intV:IntervalIntegrable V volume a b)
    (dH:∀t∈Icc a b,HasDerivAt H (B t) t)(intB:IntervalIntegrable B volume a b)
    (bound:∀t∈Icc a b,‖V t‖≤B t):‖F b-F a‖≤H b-H a:=by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) (f':=V) (a:=a) (b:=b) (by simpa only [uIcc_of_le ab] using dF) intV,
      ←intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=H) (f':=B) (a:=a) (b:=b) (by simpa only [uIcc_of_le ab] using dH) intB]
  exact intervalIntegral.norm_integral_le_of_norm_le ab (Filter.Eventually.of_forall fun t ht=>bound t ⟨ht.1.le,ht.2⟩) intB

/-- V is the derivative of the actual displacement between two full turns
of the same horizontal primitive. The bound is uniform up to any finite outer radius. -/
theorem the_radial_full_turn_displacement_of_a_physical_horizontal_primitive_decays_relative_to_radius_if_its_two_actual_radial_derivatives_differ_sublinearly
    {R A E x:ℝ}(rp:0<R)(ap:0≤A)(ep:0≤E)(xp:0≤x)(F V:ℝ→ℂ)
    (initial:‖F 0‖≤A*R)(der:∀t∈Icc (0:ℝ) x,HasDerivAt F (V t) t)
    (intV:IntervalIntegrable V volume 0 x)(speed:∀t∈Icc (0:ℝ) x,‖V t‖≤E*R*Real.exp (t/4)):
    ‖F x‖/(R*Real.exp x)≤(A+4*E)*Real.exp (-(3/4)*x):=by
  let H(t:ℝ):=4*(E*R)*Real.exp (t/4)
  let B(t:ℝ):=E*R*Real.exp (t/4)
  have dh(t:ℝ):HasDerivAt H (B t) t:=by
    have h:=(((hasDerivAt_id t).div_const 4).exp).const_mul (4*(E*R))
    convert h using 1 <;> first | rfl | dsimp [B];ring
  have cb:Continuous B:=by dsimp [B];fun_prop
  have d:=bound_complex_displacement_by_a_real_majorant F V H B xp der intV (fun t _=>dh t) (cb.intervalIntegrable 0 x) speed
  have nd:=norm_sub_norm_le (F x) (F 0)
  have ex:1≤Real.exp (x/4):=Real.one_le_exp (by linarith)
  have initial':A*R≤A*R*Real.exp (x/4):=le_mul_of_one_le_right (mul_nonneg ap rp.le) ex
  have rv:0<R*Real.exp x:=mul_pos rp (Real.exp_pos _)
  apply (div_le_iff₀ rv).mpr
  rw [show -(3/4)*x=x/4-x by ring,Real.exp_sub]
  have eq:(A+4*E)*(Real.exp (x/4)/Real.exp x)*(R*Real.exp x)=(A+4*E)*R*Real.exp (x/4):=by field_simp
  rw [eq]
  dsimp [H] at d
  simp only [zero_div,Real.exp_zero,mul_one] at d
  nlinarith only [d,nd,initial,initial',mul_nonneg ep rp.le]

/-- Starting W at the projected physical mark fixes the translation. Following
one radial segment then a circular arc only costs a multiple of the endpoint radius. -/
theorem horizontal_primitive_position_error_over_an_actual_radial_segment_and_angular_arc_is_uniform_relative_to_the_final_horizontal_radius
    {R E x θ:ℝ}(rp:0<R)(ep:0≤E)(xp:0≤x)(tp:0≤θ)
    (F V L U:ℝ→ℂ)(initial:F 0=0)(joint:L 0=F x)
    (rad:∀t∈Icc (0:ℝ) x,HasDerivAt F (V t) t)(intV:IntervalIntegrable V volume 0 x)
    (ang:∀t∈Icc (0:ℝ) θ,HasDerivAt L (U t) t)(intU:IntervalIntegrable U volume 0 θ)
    (radspeed:∀t∈Icc (0:ℝ) x,‖V t‖≤E*R*Real.exp t)
    (angspeed:∀t∈Icc (0:ℝ) θ,‖U t‖≤E*(R*Real.exp x)):
    ‖L θ‖≤(1+θ)*E*(R*Real.exp x):=by
  have hs(t:ℝ):HasDerivAt (fun s:ℝ=>E*R*Real.exp s) (E*R*Real.exp t) t:=(Real.hasDerivAt_exp t).const_mul _
  have cb:Continuous (fun s:ℝ=>E*R*Real.exp s):=by fun_prop
  have d:=bound_complex_displacement_by_a_real_majorant F V _ _ xp rad intV (fun t _=>hs t) (cb.intervalIntegrable 0 x) radspeed
  have ha(t:ℝ):HasDerivAt (fun s:ℝ=>E*(R*Real.exp x)*s) (E*(R*Real.exp x)) t:=by
    convert (hasDerivAt_id t).const_mul (E*(R*Real.exp x)) using 1 <;> first | rfl | simp
  have h:=bound_complex_displacement_by_a_real_majorant L U _ _ tp ang intU (fun t _=>ha t) intervalIntegrable_const angspeed
  simp only [initial,sub_zero,Real.exp_zero,mul_one] at d
  simp only [joint,mul_zero,sub_zero] at h
  have z:=norm_sub_norm_le (L θ) (F x)
  nlinarith only [d,h,z,mul_nonneg ep rp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_radial_full_turn_displacement_of_a_physical_horizontal_primitive_decays_relative_to_radius_if_its_two_actual_radial_derivatives_differ_sublinearly
#print axioms TwoAxisHelicoid.Paper.horizontal_primitive_position_error_over_an_actual_radial_segment_and_angular_arc_is_uniform_relative_to_the_final_horizontal_radius
