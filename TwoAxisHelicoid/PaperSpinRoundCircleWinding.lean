import TwoAxisHelicoid.PaperSpinGeometricBranchWinding
import TwoAxisHelicoid.PlaneOrientationRay

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle SpinClosedScalarLoops
open scoped Topology BigOperators ContDiff Manifold

def spinTurn : W := ⟨⟨fun t=>orientationRay (t.1:OrientationCircle),
  orientationRay_continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)⟩,
  fun _=>orientationRay_ne_zero _,spinCircle_interval_closed ⟨orientationRay,orientationRay_continuous⟩⟩

theorem spinTurn_angle (t : ℝ) : orientationRay (t:OrientationCircle)=(Circle.exp (2*Real.pi*t):ℂ) := by
  simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]

theorem spinTurn_wind : wind spinTurn=1 := by
  let a : C(unitInterval,ℝ) := ⟨fun t=>2*Real.pi*t.1,continuous_const.mul continuous_subtype_val⟩
  have lift (t : unitInterval) : Circle.exp (a t)=direction spinTurn t := by
    apply Subtype.ext
    change (Circle.exp (2*Real.pi*t.1):ℂ)=orientationRay (t.1:OrientationCircle)/(‖orientationRay (t.1:OrientationCircle)‖:ℂ)
    rw [orientationRay_norm,Complex.ofReal_one,div_one,spinTurn_angle]
  apply Int.cast_injective (α:=ℝ)
  rw [wind,circleLoopWinding_eq_lift _ _ a lift]
  change (2*Real.pi*1-2*Real.pi*0)/(2*Real.pi)=(1:ℤ)
  push_cast
  field_simp
  norm_num

def spinConstLoop (z : ℂ) (nz : z≠0) : W :=
  ⟨ContinuousMap.const _ z,fun _=>nz,rfl⟩

theorem spinConstLoop_wind (z : ℂ) (nz : z≠0) : wind (spinConstLoop z nz)=0 := by
  let u := direction (spinConstLoop z nz) 0
  let a : C(unitInterval,ℝ) := ContinuousMap.const _ (Complex.arg (u:ℂ))
  have eq (t : unitInterval) : Circle.exp (a t)=direction (spinConstLoop z nz) t := Circle.exp_arg u
  apply Int.cast_injective (α:=ℝ)
  rw [wind,circleLoopWinding_eq_lift _ _ a eq]
  change (Complex.arg (u:ℂ)-Complex.arg (u:ℂ))/(2*Real.pi)=(0:ℤ)
  simp

theorem spinPositiveRealPart_wind (s : W) (pos : ∀ t,0<(s.val t).re) : wind s=0 := by
  let d := direction s
  have half (t : unitInterval) : (d t:ℂ)∈Complex.slitPlane := by
    apply Or.inl
    change 0<(s.val t/(‖s.val t‖:ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos (pos t) (norm_pos_iff.mpr (s.property.1 t))
  let a : C(unitInterval,ℝ) := ⟨fun t=>Complex.arg (d t:ℂ),
    continuous_iff_continuousAt.mpr (fun t=>(Complex.continuousAt_arg (half t)).comp (f:=fun v:unitInterval=>(d v:ℂ)) (continuous_subtype_val.comp d.continuous).continuousAt)⟩
  have eq (t) : Circle.exp (a t)=d t := Circle.exp_arg (d t)
  apply Int.cast_injective (α:=ℝ)
  rw [wind,circleLoopWinding_eq_lift _ _ a eq]
  have en : a 1=a 0 := congrArg (fun c:Circle=>Complex.arg (c:ℂ)) (direction_closed s)
  rw [en]
  simp

def spinRoundCircle (p : ℂ) (r : ℝ) : C(OrientationCircle,ℂ) :=
  ⟨fun a=>p+(r:ℂ)*orientationRay a,continuous_const.add (continuous_const.mul orientationRay_continuous)⟩

theorem spinRoundCircle_smooth (p : ℂ) (r : ℝ) :
    ContDiff ℝ ∞ (fun t:ℝ=>spinRoundCircle p r (t:OrientationCircle)) := by
  change ContDiff ℝ ∞ (fun t:ℝ=>p+(r:ℂ)*orientationRay (t:OrientationCircle))
  simp only [spinTurn_angle,Circle.coe_exp]
  have h : ContDiff ℝ ∞ (fun t:ℝ=>(↑(2*Real.pi*t):ℂ)) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  fun_prop (disch := assumption)

theorem spinRoundCircle_speed (p : ℂ) (r : ℝ) (t : ℝ) :
    spinPlaneVelocity (spinRoundCircle p r) t=((r:ℂ)*(2*Real.pi:ℝ)*I)*orientationRay (t:OrientationCircle) := by
  let z := fun x:ℝ=>(2*Real.pi*x:ℝ)
  have hz : HasDerivAt (fun x:ℝ=>((z x:ℝ):ℂ)*I) ((2*Real.pi:ℝ)*I) t := by
    apply HasDerivAt.mul_const
    apply HasDerivAt.ofReal_comp
    simpa [z] using (hasDerivAt_id t).const_mul (2*Real.pi)
  have he := (hz.cexp.const_mul (r:ℂ)).const_add p
  change deriv (fun t:ℝ=>p+(r:ℂ)*orientationRay (t:OrientationCircle)) t=_
  simp only [spinTurn_angle,Circle.coe_exp]
  rw [he.deriv]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTurn_wind
#print axioms TwoAxisHelicoid.Paper.spinPositiveRealPart_wind
#print axioms TwoAxisHelicoid.Paper.spinRoundCircle_speed
