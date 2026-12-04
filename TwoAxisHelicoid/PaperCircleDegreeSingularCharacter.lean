import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding
import TwoAxisHelicoid.CircleSquareCover
import TwoAxisHelicoid.PlaneOrientationCircleDegree

/-! The parity of the usual geometric degree of a circle map is a character on
genuine mod-two singular homology. It is monodromy of the actual squaring cover. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function CategoryTheory
open scoped Topology

def spinOrientationCircleToCircle : C(OrientationCircle,Circle) :=
  ⟨AddCircle.toCircle,AddCircle.continuous_toCircle⟩

def spinOrientationDegreeCharacter : geometricSingularH1 OrientationCircle ⟶ spinCoefficient :=
  geometricSingularH1Map spinOrientationCircleToCircle ≫
    doubleCoverMonodromyH1 (fun u : Circle=>u^2) circle_square_isCoveringMap circle_square_surjective
      (τ:=circleAntipode) Circle.neg_ne_self circle_square_fibers

theorem spinOrientationDegreeCharacter_apply (u : C(OrientationCircle,OrientationCircle)) {n : ℤ} (deg : HasOrientationCircleDegree u n) :
    spinOrientationDegreeCharacter (geometricCircleHomologyClass u)=(n:ZMod 2) := by
  obtain ⟨F,cf,proj,period⟩ := deg
  let P : C(unitInterval,Circle) := ⟨fun t=>Circle.exp (Real.pi*F t),by fun_prop⟩
  let G := spinOrientationCircleToCircle.comp u
  have lift (t : unitInterval) : (P t)^2=G (t.val:OrientationCircle) := by
    change Circle.exp (Real.pi*F t)^2=AddCircle.toCircle (u (t.val:OrientationCircle))
    rw [←proj,AddCircle.toCircle_apply_mk,pow_two,←Circle.exp_add]
    congr 1
    ring
  have val := doubleCoverMonodromyH1_circle (fun u : Circle=>u^2) circle_square_isCoveringMap circle_square_surjective
    (τ:=circleAntipode) Circle.neg_ne_self circle_square_fibers G P lift
  unfold spinOrientationDegreeCharacter
  rw [ModuleCat.comp_apply,geometricCircleHomologyClass_map]
  rw [val]
  have ends : F 1=F 0+(n:ℝ) := by simpa using period 0
  have eq : P 1=P 0 ↔ Even n := by
    change Circle.exp (Real.pi*F 1)=Circle.exp (Real.pi*F 0) ↔ _
    rw [ends,mul_add,Circle.exp_add,mul_eq_left, Circle.exp_eq_one]
    constructor
    · rintro ⟨k,e⟩
      refine ⟨k,?_⟩
      have q : (n:ℝ)*Real.pi=((k:ℝ)+k)*Real.pi := by linarith only [e]
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero q)
    · rintro ⟨k,rfl⟩
      exact ⟨k,by push_cast;ring⟩
  classical
  by_cases even : Even n
  · simp [doubleCoverFiberDiff,eq.mpr even,even.intCast_zmod_two]
  · have odd := (Int.even_or_odd n).resolve_left even
    have neq : P 1≠P 0 := fun h=>even (eq.mp h)
    simp [doubleCoverFiberDiff,neq,odd.intCast_zmod_two]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinOrientationDegreeCharacter_apply
