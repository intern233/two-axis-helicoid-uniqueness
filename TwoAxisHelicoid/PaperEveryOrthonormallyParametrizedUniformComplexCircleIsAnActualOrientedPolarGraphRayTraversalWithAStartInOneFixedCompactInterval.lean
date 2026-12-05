import TwoAxisHelicoid.PaperAnyTransverseMaterialOneTurnOnAGenuinelyUniformTrueEuclideanCircleHasOriginalPhysicalSpeedAndTotalVariationAtMostEightPiTimesItsRadius
import TwoAxisHelicoid.PlaneOrientationJacobian
import Mathlib.Analysis.Complex.Isometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology unitInterval ComplexConjugate
theorem any_planar_isometry_and_either_uniform_traversal_of_the_genuine_round_circle_equal_a_true_polar_ray_parameter_with_one_start_in_a_fixed_compact_turn_and_one_constant_sign
    (U:ℂ→ₗᵢ[ℝ]ℂ)(dir:Bool)(φ r:ℝ):
    ∃α∈Icc (1:ℝ) 2,∃e:ℝ,(e=1 ∨ e= -1) ∧ ∀t:unitInterval,
      U (circleMap 0 r (φ+2*Real.pi*(if dir then t else unitInterval.symm t).val))=
        r • orientationRay ((α+e*t.val:ℝ):OrientationCircle):=by
  let V:=LinearIsometryEquiv.ofSurjective U (LinearMap.injective_iff_surjective.mp U.injective)
  obtain ⟨a,rot⟩:=linear_isometry_complex V
  obtain ⟨j,jj,action⟩:∃j:ℝ,(j=1 ∨ j= -1) ∧ ∀x:ℝ,U (Circle.exp x:ℂ)=((a*Circle.exp (j*x):Circle):ℂ):=by
    rcases rot with eq|eq
    · refine ⟨1,Or.inl rfl,?_⟩
      intro x
      change V (Circle.exp x:ℂ)=_
      rw [eq,rotation_apply,one_mul,Circle.coe_mul]
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro x
      change V (Circle.exp x:ℂ)=_
      rw [eq,LinearIsometryEquiv.trans_apply,rotation_apply,neg_one_mul,Circle.exp_neg,Circle.coe_mul,Circle.coe_inv_eq_conj]
      rfl
  let e₀:ℝ:=if dir then 1 else -1
  let θ₀:=if dir then φ else φ+2*Real.pi
  have phase(t:unitInterval):φ+2*Real.pi*(if dir then t else unitInterval.symm t).val=θ₀+2*Real.pi*(e₀*t.val):=by
    cases dir <;> dsimp [θ₀,e₀,unitInterval.symm] <;> ring
  let e:=j*e₀
  have sign:e=1 ∨ e= -1:=by rcases jj with rfl|rfl <;> cases dir <;> norm_num [e,e₀]
  let b:=a*Circle.exp (j*θ₀)
  let β:=orientationCircleHomeomorph.symm b
  let α:ℝ:=(AddCircle.equivIco (1:ℝ) 1 β).val
  have ar:α∈Icc (1:ℝ) 2:=by
    have q:α∈Ico (1:ℝ) (1+1):=(AddCircle.equivIco (1:ℝ) 1 β).property
    exact ⟨q.1,by linarith only [q.2]⟩
  have represent:(α:OrientationCircle)=β:=(AddCircle.equivIco (1:ℝ) 1).left_inv β
  have value:orientationRay (α:OrientationCircle)=(b:ℂ):=by
    rw [represent]
    exact congrArg (fun a:Circle=>(a:ℂ)) (orientationCircleHomeomorph.apply_symm_apply b)
  have ray(x:ℝ):orientationRay (x:OrientationCircle)=(Circle.exp (2*Real.pi*x):ℂ):=by
    simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  refine ⟨α,ar,e,sign,?_⟩
  intro t
  let θ:=φ+2*Real.pi*(if dir then t else unitInterval.symm t).val
  have z:circleMap 0 r θ=r • (Circle.exp θ:ℂ):=by simp [circleMap,Circle.coe_exp,Complex.real_smul]
  rw [z,U.map_smul,action]
  congr 1
  have sum:j*θ=j*θ₀+2*Real.pi*(e*t.val):=by dsimp only [θ,e];rw [phase];ring
  rw [sum,Circle.exp_add,←mul_assoc]
  rw [show ((α+e*t.val:ℝ):OrientationCircle)=(α:OrientationCircle)+((e*t.val:ℝ):OrientationCircle) from rfl,
    orientationRay_add,value,ray,Circle.coe_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_planar_isometry_and_either_uniform_traversal_of_the_genuine_round_circle_equal_a_true_polar_ray_parameter_with_one_start_in_a_fixed_compact_turn_and_one_constant_sign
