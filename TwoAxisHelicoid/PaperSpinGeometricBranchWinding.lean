import TwoAxisHelicoid.PaperSpinBranchSmoothLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology BigOperators ContDiff Manifold
open SpinClosedScalarLoops

def spinPlaneFactor (x : C(OrientationCircle,ℂ)) {S : Finset ℂ} (away : ∀ a,x a∉S) (e : S) : W :=
  ⟨surfaceSpinCircleInterval x-ContinuousMap.const _ (e:ℂ),
    fun t=>show x (t.1:OrientationCircle)-(e:ℂ)≠0 from sub_ne_zero.mpr (fun eq=>away _ (eq.symm ▸ e.property)),
    congrArg (·-(e:ℂ)) (spinCircle_interval_closed x)⟩

theorem spinPlaneFactor_prod_apply (x : C(OrientationCircle,ℂ)) {S : Finset ℂ} (away : ∀ a,x a∉S) (t : unitInterval) :
    (∏ e : S,spinPlaneFactor x away e).val t=spinBranchPolynomial S (x (t.1:OrientationCircle)) := by
  simp [spinPlaneFactor,ContinuousMap.coe_prod,Finset.prod_attach,spinBranchPolynomial,surfaceSpinCircleInterval]

def spinScalarQuotient (f y : W) : W := by
  let b : C(unitInterval,ℂ) := ⟨fun t=>f.val t/y.val t,f.val.continuous.div y.val.continuous y.property.1⟩
  exact ⟨b,fun t=>div_ne_zero (f.property.1 t) (y.property.1 t),congrArg₂ (·/·) f.property.2 y.property.2⟩

theorem spinScalarQuotient_mul (f y : W) : spinScalarQuotient f y*y=f :=
  Subtype.ext (ContinuousMap.ext fun t=>div_mul_cancel₀ (f.val t) (y.property.1 t))

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel) {D : Finset ℂ} (sub : D⊆B.S)
variable (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential sub).c)
variable (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero))
variable (form : K.form false=B.differential D)
include form

/-- On a closed curve on the actual double cover the intrinsic spin value
is computed by planar integer windings around the finite branch values
and by the tangent winding. The square root and its winding are actual
functions on the curve. -/
theorem winding_on_lift (x : C(OrientationCircle,ℂ)) (away : ∀ a,x a∉B.S)
    (sm : ContDiff ℝ 1 (fun t:ℝ=>x (t:OrientationCircle))) (reg : ∀ t,spinPlaneVelocity x t≠0)
    (u : C(OrientationCircle,B.Curve)) (y : W) (lift : ∀ a,B.X (u a)=x a ∧ u a∉B.marks)
    (read : ∀ t:unitInterval,(B.xy (u (t.1:OrientationCircle))).2=y.val t ∧ (y.val t)^2=spinBranchPolynomial B.S (x (t.1:OrientationCircle)))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t:ℝ=>u (t:OrientationCircle)))
    (regular : ∀ t,surfaceCurveVelocity u t≠0) :
    surfaceCurveSpinValue _ K.square K.original_square u smooth regular =
      ((∑ e : D,wind (spinPlaneFactor x (fun a h=>away a (sub h)) e))+
        wind (spinPlaneVelocityLoop x sm reg)-(∑ e : B.S,wind (spinPlaneFactor x away e))/2 : ℤ)+
        (1:ZMod 2) := by
  let d := ∏ e : D,spinPlaneFactor x (fun a h=>away a (sub h)) e
  let p := ∏ e : B.S,spinPlaneFactor x away e
  let dx := spinPlaneVelocityLoop x sm reg
  let β := spinScalarQuotient (d*dx) y
  have yc : y*y=p := Subtype.ext (ContinuousMap.ext fun t=>by
    change y.val t*y.val t=(∏ e : B.S,spinPlaneFactor x away e).val t
    rw [←pow_two,(read t).2,spinPlaneFactor_prod_apply])
  have hy := congrArg wind yc
  have hv := congrArg wind (spinScalarQuotient_mul (d*dx) y)
  change wind (y*y)=wind (∏ e : B.S,spinPlaneFactor x away e) at hy
  change wind (β*y)=wind (d*dx) at hv
  rw [wind_mul,wind_prod] at hy
  rw [wind_mul,wind_mul] at hv
  have exactwind : wind β=wind d+wind dx-(∑ e : B.S,wind (spinPlaneFactor x away e))/2 := by omega
  obtain ⟨G,frame⟩ := K.regular_frame u (fun a=>(lift a).2)
  have eqx : (fun r:ℝ=>B.X (u (r:OrientationCircle)))=(fun r:ℝ=>x (r:OrientationCircle)) := funext fun r=>(lift _).1
  have actual (t : unitInterval) : (show ℂ →L[ℂ] ℂ from (K.square (surfaceSpinCircleInterval G t)).2) (surfaceCurveVelocity u t.1)=β.val t := by
    have val := (frame (t.1:OrientationCircle)).2
    rw [form] at val
    change (show ℂ →L[ℂ] ℂ from (K.square (G (t.1:OrientationCircle))).2) (surfaceCurveVelocity u t.1)=_
    rw [val,B.regular_differential_velocity D u (fun a=>(lift a).2),(lift _).1,(read t).1,eqx]
    change _=(∏ e : D,spinPlaneFactor x _ e).val t*spinPlaneVelocity x t.1/y.val t
    rw [spinPlaneFactor_prod_apply]
    unfold spinPlaneVelocity
    ring
  have formula := spinFrame_velocity_winding _ K.square K.original_square u smooth regular (surfaceSpinCircleInterval G)
    (fun t=>(frame _).1) (spinCircle_interval_closed G) β.val β.property.1 β.property.2 actual
  change surfaceCurveSpinValue _ _ _ _ _ _=(wind β:ZMod 2)+1 at formula
  rw [formula,exactwind,show wind d=∑ e : D,wind (spinPlaneFactor x (fun a h=>away a (sub h)) e) from wind_prod _ _]

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlaneFactor_prod_apply
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.winding_on_lift
