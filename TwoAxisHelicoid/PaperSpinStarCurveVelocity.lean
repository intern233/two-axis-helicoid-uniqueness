import TwoAxisHelicoid.PaperSpinStarCurveIndex

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle SpinClosedScalarLoops
open scoped Topology ContDiff Manifold

theorem spinTurn_smooth : ContDiff ℝ ∞ (fun t:ℝ=>orientationRay (t:OrientationCircle)) := by
  simpa [spinRoundCircle] using spinRoundCircle_smooth 0 1

theorem spinTurn_deriv (t : ℝ) : HasDerivAt (fun s:ℝ=>orientationRay (s:OrientationCircle))
    ((2*Real.pi:ℝ)*I*orientationRay (t:OrientationCircle)) t := by
  have h := spinRoundCircle_speed 0 1 t
  simp only [spinPlaneVelocity,spinRoundCircle,ContinuousMap.coe_mk,Complex.ofReal_one,one_mul,zero_add] at h
  exact h ▸ (spinTurn_smooth.differentiable (by simp) t).hasDerivAt

theorem spinStar_curve_smooth (p : ℂ) (R : C(OrientationCircle,ℝ))
    (sm : ContDiff ℝ ∞ (fun t:ℝ=>R (t:OrientationCircle))) :
    ContDiff ℝ ∞ (fun t:ℝ=>spinStarCurve p R (t:OrientationCircle)) :=
  contDiff_const.add (sm.smul spinTurn_smooth)

def spinStarSpeedCoefficient (R : C(OrientationCircle,ℝ)) (t : ℝ) : ℂ :=
  (deriv (fun s:ℝ=>R (s:OrientationCircle)) t:ℝ) + (2*Real.pi*R (t:OrientationCircle):ℝ)*I

theorem spinStar_curve_velocity (p : ℂ) (R : C(OrientationCircle,ℝ))
    (sm : ContDiff ℝ ∞ (fun t:ℝ=>R (t:OrientationCircle))) (t : ℝ) :
    spinPlaneVelocity (spinStarCurve p R) t=spinStarSpeedCoefficient R t*orientationRay (t:OrientationCircle) := by
  have diff := (sm.differentiable (by simp) t).hasDerivAt.ofReal_comp
  have h := (diff.mul (spinTurn_deriv t)).const_add p
  change deriv (fun s:ℝ=>p+(R (s:OrientationCircle):ℂ)*orientationRay (s:OrientationCircle)) t=_
  calc
    _ = _ := h.deriv
    _ = _ := by
      simp only [spinStarSpeedCoefficient,Complex.ofReal_mul]
      ring

theorem spinStarSpeedCoefficient_pos (R : C(OrientationCircle,ℝ)) (pos : ∀ a,0<R a) (t : ℝ) :
    0<(spinStarSpeedCoefficient R t).im := by
  simp only [spinStarSpeedCoefficient,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_I_im,Complex.ofReal_re]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (pos _)

theorem spinStar_curve_regular (p : ℂ) (R : C(OrientationCircle,ℝ))
    (pos : ∀ a,0<R a) (sm : ContDiff ℝ ∞ (fun t:ℝ=>R (t:OrientationCircle))) (t : ℝ) :
    spinPlaneVelocity (spinStarCurve p R) t≠0 := by
  rw [spinStar_curve_velocity p R sm]
  apply mul_ne_zero _ (orientationRay_ne_zero _)
  intro eq
  have := spinStarSpeedCoefficient_pos R pos t
  simp [eq] at this

/-- The positively oriented boundary of every smooth positive radial
graph is regular and its actual tangent winds exactly once. -/
theorem spinStar_curve_tangent_index (p : ℂ) (R : C(OrientationCircle,ℝ))
    (pos : ∀ a,0<R a) (sm : ContDiff ℝ ∞ (fun t:ℝ=>R (t:OrientationCircle))) :
    wind (spinPlaneVelocityLoop (spinStarCurve p R) ((spinStar_curve_smooth p R sm).of_le (by simp))
      (spinStar_curve_regular p R pos sm))=1 := by
  let v := spinPlaneVelocityLoop (spinStarCurve p R) ((spinStar_curve_smooth p R sm).of_le (by simp)) (spinStar_curve_regular p R pos sm)
  let b := spinConstLoop I Complex.I_ne_zero*spinTurn
  let d := spinScalarQuotient v b
  have positive (t : unitInterval) : 0<(d.val t).re := by
    change 0<(spinPlaneVelocity (spinStarCurve p R) t.1/(I*orientationRay (t.1:OrientationCircle))).re
    rw [spinStar_curve_velocity p R sm,mul_div_mul_right _ _ (orientationRay_ne_zero _),Complex.div_re,Complex.I_re,Complex.I_im,Complex.normSq_I,mul_zero,zero_div,mul_one,div_one,zero_add]
    exact spinStarSpeedCoefficient_pos R pos _
  have h := congrArg wind (spinScalarQuotient_mul v b)
  change wind (d*b)=wind v at h
  rw [wind_mul,spinPositiveRealPart_wind d positive,zero_add,wind_mul,spinConstLoop_wind,spinTurn_wind] at h
  exact h.symm.trans (by norm_num)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinStar_curve_tangent_index
