import TwoAxisHelicoid.PaperSpinCircleNormalSign
import TwoAxisHelicoid.PaperSpinRiemannSphereRealReflections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "R2" => ℝ × ℝ

theorem spinSignedPolar_smooth (a b:Bool):ContDiff ℝ ∞ (spinSignedPolar a b):=by
  cases a <;> cases b <;> unfold spinSignedPolar spinSignedCoordinate <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem spinSignedPolar_involutive (a b:Bool):Involutive (spinSignedPolar a b):=by
  rintro ⟨x,y⟩;cases a <;> cases b <;> simp [spinSignedCoordinate,spinSignedPolar]

theorem spinCollar_angular_formula {H:R2→R2} (x:ℝ) (diff:DifferentiableAt ℝ H (x,0)):
    deriv (fun y:ℝ=>(H (y,0)).1) x=spinCollarTangentCoefficient H x:=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (spinCollarSliceDerivative H x diff).1).deriv
theorem spinCollar_normal_formula {H:R2→R2} (x:ℝ) (diff:DifferentiableAt ℝ H (x,0)):
    deriv (fun y:ℝ=>(H (x,y)).2) 0=spinCollarNormalCoefficient H x:=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (spinCollarSliceDerivative H x diff).2).deriv

theorem spinCollar_choose_signs (H:R2→R2) {d:ℤ} (unit:d=1 ∨ d= -1)
    (sm:∀x:ℝ,ContDiffAt ℝ ∞ H (x,0)) (inj:∀x:ℝ,Injective (fderiv ℝ H (x,0))) (zero:∀x,(H (x,0)).2=0)
    (per:∀k:ℤ,∀p:R2,H (spinCylinderTranslate k p)=spinCylinderTranslate (k*d) (H p)):
    ∃a b:Bool,(∀k p,spinSignedPolar a b (H (spinCylinderTranslate k p))=spinCylinderTranslate k (spinSignedPolar a b (H p))) ∧
      (∀x:ℝ,0<deriv (fun y=>(spinSignedPolar a b (H (y,0))).1) x) ∧
      ∀x:ℝ,0<deriv (fun y=>(spinSignedPolar a b (H (x,y))).2) 0:=by
  let f:=fun y:ℝ=>(H (y,0)).1
  have df x:= (sm x).differentiableAt (by simp)
  have cc:=spinCollarCoefficients_continuous sm
  have nz x:=spinCollarCoefficients_nonzero x (df x) (inj x) zero
  have step:f 1=f 0+(d:ℝ):=by
    have e:=congrArg Prod.fst (per 1 (0,0));simpa [spinCylinderTranslate,f] using e
  have angular:∃a:Bool,(if a then d= -1 else d=1) ∧ ∀x:ℝ,0<deriv (fun y=>spinSignedCoordinate a (f y)) x:=by
    rcases spin_continuous_nonvanishing_sign _ cc.1 (fun x=>(nz x).1) with pos|neg
    · have hp x:0<deriv f x:=spinCollar_angular_formula x (df x) ▸ pos x
      have hi:0<(d:ℝ):=by have m:=strictMono_of_deriv_pos hp (by norm_num : (0:ℝ)<1);linarith
      refine ⟨false,?_,hp⟩
      change d=1;rcases unit with yes|no
      · exact yes
      · rw [no] at hi;norm_num at hi
    · have hn x:deriv f x<0:=spinCollar_angular_formula x (df x) ▸ neg x
      have lo:(d:ℝ)<0:=by have m:=strictAnti_of_deriv_neg hn (by norm_num : (0:ℝ)<1);linarith
      refine ⟨true,?_,?_⟩
      · change d= -1;rcases unit with yes|no
        · rw [yes] at lo;norm_num at lo
        · exact no
      · intro x
        change 0<deriv (-f) x
        rw [deriv.neg];exact neg_pos.mpr (hn x)
  obtain ⟨a,ad,ap⟩:=angular
  have radial:∃b:Bool,∀x:ℝ,0<deriv (fun y=>spinSignedCoordinate b (H (x,y)).2) 0:=by
    rcases spin_continuous_nonvanishing_sign _ cc.2 (fun x=>(nz x).2) with pos|neg
    · exact ⟨false,fun x=>spinCollar_normal_formula x (df x) ▸ pos x⟩
    · refine ⟨true,fun x=>?_⟩
      change 0<deriv (-(fun y=>(H (x,y)).2)) 0
      rw [deriv.neg,spinCollar_normal_formula x (df x)]
      exact neg_pos.mpr (neg x)
  obtain ⟨b,bp⟩:=radial
  refine ⟨a,b,?_,ap,bp⟩
  intro k p
  rw [per]
  apply Prod.ext
  · cases a
    · change d=1 at ad;rw [ad];simp [spinSignedPolar,spinSignedCoordinate,spinCylinderTranslate]
    · change d= -1 at ad;rw [ad];simp [spinSignedPolar,spinSignedCoordinate,spinCylinderTranslate];ring
  · rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_choose_signs
