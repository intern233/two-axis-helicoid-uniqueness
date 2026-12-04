import TwoAxisHelicoid.PaperSpinSaddleCutSeams

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Filter Manifold Function Metric
open scoped Manifold ContDiff

def spinSaddleCoordinateOrder (sw:Bool) (z:ℂ) : ℂ := if sw then z else ⟨z.im,z.re⟩
def spinSaddleTimeSign (sw:Bool) (s:ℝ) := if sw then s else -s

theorem spinSaddleTimeSign_sq {s:ℝ} (ss:s*s=1) (sw:Bool) : spinSaddleTimeSign sw s * spinSaddleTimeSign sw s=1 := by
  cases sw <;> simp [spinSaddleTimeSign,ss]
theorem spinSaddleCoordinateOrder_smooth (sw:Bool) : ContDiff ℝ ∞ (spinSaddleCoordinateOrder sw) := by
  cases sw
  · exact Complex.equivRealProdCLM.symm.contDiff.comp (Complex.imCLM.contDiff.prodMk Complex.reCLM.contDiff)
  · exact contDiff_id
theorem spinSaddleCoordinateOrder_involutive (sw:Bool) : Involutive (spinSaddleCoordinateOrder sw) := by
  intro z
  cases sw <;> rfl
theorem spinSaddleCoordinateOrder_pin (sw n last:Bool) (v:ℝ) :
    spinSaddleCoordinateOrder sw (spinMorseArmPoint (spinSaddleCutDirection sw n last) v)=
      spinMorseArmPoint (spinSaddleCutDirection true n last) v := by
  cases sw <;> cases n <;> cases last <;> rfl

theorem spinSaddleSign_abs {k:ℝ} (hk:k*k=1) : |k|=1:=by
  have ksq:k^2=1^2:=by simpa [pow_two] using hk
  simpa using (sq_eq_sq_iff_abs_eq_abs k 1).mp ksq

def spinSaddleIntervalFlip {k:ℝ} (hk:k*k=1) (d:ℝ) : Icc (-d) d ≃ₜ Icc (-d) d :=
  let f (v:Icc (-d) d) : Icc (-d) d:=⟨k*v,abs_le.mp (by rw [abs_mul,spinSaddleSign_abs hk,one_mul];exact abs_le.mpr v.2)⟩
  {toFun:=f,invFun:=f,left_inv:=fun v=>Subtype.ext (by change k*(k*(v:ℝ))=v;rw [←mul_assoc,hk,one_mul]),
   right_inv:=fun v=>Subtype.ext (by change k*(k*(v:ℝ))=v;rw [←mul_assoc,hk,one_mul]),
   continuous_toFun:=(continuous_const.mul continuous_subtype_val).subtype_mk _,continuous_invFun:=(continuous_const.mul continuous_subtype_val).subtype_mk _}

theorem spinSaddleCoordinateOrder_core_iff {s a d:ℝ} (sw:Bool) (ss:s*s=1) (z:ℂ) (t:ℝ) :
    (z,t)∈spinSaddleClosedCore s a d ↔ (spinSaddleCoordinateOrder sw z,spinSaddleTimeSign sw s*t)∈spinSaddleClosedCore 1 a d := by
  have abs':|spinSaddleTimeSign sw s*t|=|t|:=by rw [abs_mul,spinSaddleSign_abs (spinSaddleTimeSign_sq ss sw),one_mul]
  have ord:spinMorseCrossRadius (spinSaddleCoordinateOrder sw z)=spinMorseCrossRadius z:=by
    cases sw <;> simp [spinSaddleCoordinateOrder,spinMorseCrossRadius,max_comm]
  have weight:spinMorseBlockWeight a (spinSaddleCoordinateOrder sw z)=spinMorseBlockWeight a z:=by
    cases sw <;> simp [spinSaddleCoordinateOrder,spinMorseBlockWeight,mul_comm]
  change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  dsimp only
  rw [abs',ord,weight,one_mul]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have invol (u:ℝ):s*(s*u)=u:=by rw [←mul_assoc,ss,one_mul]
  cases sw <;> simp only [spinSaddleCoordinateOrder,spinSaddleTimeSign,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · intro eq
      calc
        z.im^2-z.re^2= -(s*(s*(z.re^2-z.im^2))) := by rw [invol];ring
        _ = _ := by rw [eq];ring
    · intro eq
      calc
        s*(z.re^2-z.im^2)= -s*(z.im^2-z.re^2) := by ring
        _ = _ := by rw [eq];linear_combination spinMorseBlockWeight a z*t*ss
  · constructor
    · intro eq
      calc
        z.re^2-z.im^2=s*(s*(z.re^2-z.im^2)) := (invol _).symm
        _ = _ := by rw [eq];ring
    · intro eq
      rw [eq]
      linear_combination spinMorseBlockWeight a z*t*ss

def spinSaddleNormalizeCore {s a d:ℝ} (sw:Bool) (ss:s*s=1) :
    spinSaddleClosedCore s a d ≃ₜ spinSaddleClosedCore 1 a d :=
  let k:=spinSaddleTimeSign sw s
  let N (p:ℂ×ℝ):=(spinSaddleCoordinateOrder sw p.1,k*p.2)
  let inv (p:ℂ×ℝ) : N (N p)=p:=Prod.ext (spinSaddleCoordinateOrder_involutive sw _) (by change k*(k*p.2)=p.2;rw [←mul_assoc,spinSaddleTimeSign_sq ss sw,one_mul])
  let cn:Continuous N:=((spinSaddleCoordinateOrder_smooth sw).continuous.comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
  {toFun v:=⟨N v.1,(spinSaddleCoordinateOrder_core_iff sw ss _ _).mp v.2⟩,
   invFun v:=⟨N v.1,(spinSaddleCoordinateOrder_core_iff sw ss _ _).mpr (show N (N v.1)∈spinSaddleClosedCore 1 a d from inv _ ▸ v.2)⟩,
   left_inv v:=Subtype.ext (inv _),right_inv v:=Subtype.ext (inv _),
   continuous_toFun:=(cn.comp continuous_subtype_val).subtype_mk _,continuous_invFun:=(cn.comp continuous_subtype_val).subtype_mk _}
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleNormalizeCore
