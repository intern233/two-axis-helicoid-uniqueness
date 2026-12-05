import TwoAxisHelicoid.PaperRegularPairedTangentCirclesCanBeBasedOnEitherTrueAxisAroundAnyNonzeroCoplanarSingularity
import TwoAxisHelicoid.PaperOneTurnOriginalLiftsAroundAnOffOriginSingularityHaveDistinctMaterialEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology Matrix ComplexConjugate

/-- The projected circle in the original plane has a fixed material
axis base, one full traversal and strict half-plane interior. -/
theorem the_rotated_tangent_petal_has_a_single_turn_in_one_open_halfplane_from_its_axis_base
    (k:ℂ)(ku:‖k‖=1)(x:ℝ){r:ℝ}(rp:0<r):
    let c:=conj k*(⟨x,r⟩:ℂ)
    ∃(β:C(unitInterval,ℂ))(e:OrientationCircle ≃ₜ sphere (0:ℂ) 1),
      β 0=conj k*(x:ℂ) ∧ β 1=β 0 ∧
      (∀t:unitInterval,β t=c+r • (e ((t.1:ℝ):OrientationCircle):ℂ)) ∧
      (∀t:unitInterval,‖β t-c‖=r) ∧
      ∀t∈Ioo (0:unitInterval) 1,0<(k*β t).im:=by
  intro c
  let u:Circle:=⟨conj k,mem_sphere_zero_iff_norm.mpr (by rw [norm_conj,ku])⟩
  let e:OrientationCircle ≃ₜ sphere (0:ℂ) 1:=upperTangentCircleTurn.trans (Homeomorph.mulLeft u)
  let E:=fun t:unitInterval=>(e ((t.1:ℝ):OrientationCircle):ℂ)
  have ce:Continuous E:=continuous_subtype_val.comp (e.continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_subtype_val))
  let β:C(unitInterval,ℂ):=⟨fun t=>c+r • E t,continuous_const.add (ce.const_smul r)⟩
  have val(t:unitInterval):β t=c+r • E t:=rfl
  have kconj:k*conj k=1:=by rw [Complex.mul_conj,←Complex.sq_norm,ku];norm_num
  have ev(t:unitInterval):E t=conj k*(upperTangentCircleTurn ((t.1:ℝ):OrientationCircle):ℂ):=rfl
  refine ⟨β,e,?_,?_,val,?_,?_⟩
  · rw [val,ev,upper_tangent_circle_turn_at_real_time]
    change conj k*(⟨x,r⟩:ℂ)+r • (conj k*(-Complex.I*Complex.exp (((2*Real.pi*0:ℝ):ℂ)*Complex.I)))=_
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.real_smul]
    rw [show (⟨x,r⟩:ℂ)=(x:ℂ)+(r:ℂ)*Complex.I from (Complex.re_add_im _).symm]
    ring
  · rw [val,val,ev,ev]
    change _+r • (conj k*(upperTangentCircleTurn (((1:ℝ)):OrientationCircle):ℂ))=
      _+r • (conj k*(upperTangentCircleTurn (((0:ℝ)):OrientationCircle):ℂ))
    rw [AddCircle.coe_period,AddCircle.coe_zero]
  · intro t
    rw [val,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg rp.le]
    rw [show ‖E t‖=1 from mem_sphere_zero_iff_norm.mp (e ((t.1:ℝ):OrientationCircle)).property,mul_one]
  · intro t ht
    let a:ℝ:=2*Real.pi*(t:ℝ)
    have tp:0<(t:ℝ):=ht.1
    have top:(t:ℝ)<1:=ht.2
    have ap:0<a:=mul_pos (by positivity) tp
    have a2:a<2*Real.pi:=by simpa only [mul_one] using mul_lt_mul_of_pos_left top (by positivity : 0<2*Real.pi)
    have coslt:Real.cos a<1:=(Real.cos_le_one a).lt_of_ne fun h=>
      ap.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [ap,Real.pi_pos]) a2).mp h)
    have ray:(upperTangentCircleTurn ((t.1:ℝ):OrientationCircle):ℂ).im= -Real.cos a:=by
      rw [upper_tangent_circle_turn_at_real_time]
      change (-Complex.I*Complex.exp ((a:ℂ)*Complex.I)).im= -Real.cos a
      rw [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
      simp [Complex.mul_im]
      rw [←Complex.ofReal_cos]; rfl
    have changeFrame:k*β t=(⟨x,r⟩:ℂ)+r • (upperTangentCircleTurn ((t.1:ℝ):OrientationCircle):ℂ):=by
      rw [val,ev,mul_add,mul_smul_comm,←mul_assoc,kconj,one_mul]
      rw [←mul_assoc,kconj,one_mul]
    rw [changeFrame,Complex.add_im,Complex.smul_im,ray]
    change 0<r+r*(-Real.cos a)
    nlinarith only [mul_pos rp (sub_pos.mpr coslt)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_rotated_tangent_petal_has_a_single_turn_in_one_open_halfplane_from_its_axis_base
