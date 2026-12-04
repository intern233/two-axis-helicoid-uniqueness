import TwoAxisHelicoid.PaperSpinBeltramiFourierMultiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus
open scoped ComplexConjugate
abbrev SpinPlaneEnd := ℂ →L[ℝ] ℂ

def spinWirtingerLinear (u v : ℂ) : SpinPlaneEnd :=
  u • ContinuousLinearMap.id ℝ ℂ + v • Complex.conjCLE.toContinuousLinearMap

@[simp] theorem spinWirtingerLinear_apply (u v z : ℂ) :
    spinWirtingerLinear u v z = u*z + v*conj z := rfl

theorem spinWirtingerLinear_norm (u v : ℂ) : ‖spinWirtingerLinear u v‖ ≤ ‖u‖+‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  rw [spinWirtingerLinear_apply,add_mul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

def spinPlanePhase (k : SpinFourierFrequency) : SpinPlaneEnd :=
  ((Real.pi : ℂ)*Complex.I) • spinWirtingerLinear (conj (spinFourierFrequencyComplex k)) (spinFourierFrequencyComplex k)

theorem spinPlanePhase_formula (k : SpinFourierFrequency) (z : ℂ) :
    spinPlanePhase k z = 2*Real.pi*Complex.I*((k 0 : ℂ)*z.re+(k 1 : ℂ)*z.im) := by
  apply Complex.ext <;> simp [spinPlanePhase,spinWirtingerLinear_apply,spinFourierFrequencyComplex,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im] <;> ring

def spinPlaneCharacter (k : SpinFourierFrequency) (z : ℂ) : ℂ :=
  Complex.exp (spinPlanePhase k z)

def spinPlaneTorus (z : ℂ) : UnitAddTorus (Fin 2) :=
  ![(z.re : UnitAddCircle),(z.im : UnitAddCircle)]

theorem spinPlaneCharacter_torus (k : SpinFourierFrequency) (z : ℂ) :
    spinPlaneCharacter k z = mFourier k (spinPlaneTorus z) := by
  rw [spinPlaneCharacter,spinPlanePhase_formula]
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,spinPlaneTorus,Matrix.cons_val_zero,
    Matrix.cons_val_one,fourier_coe_apply,Complex.ofReal_one,div_one,←Complex.exp_add]
  congr 1
  ring

theorem spinPlaneCharacter_norm (k : SpinFourierFrequency) (z : ℂ) : ‖spinPlaneCharacter k z‖ = 1 := by
  rw [spinPlaneCharacter,spinPlanePhase_formula,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

@[simp] theorem spinPlaneCharacter_at_zero (k : SpinFourierFrequency) : spinPlaneCharacter k 0 = 1 := by
  simp [spinPlaneCharacter]

theorem spinPlaneCharacter_hasFDerivAt (k : SpinFourierFrequency) (z : ℂ) :
    HasFDerivAt (spinPlaneCharacter k) (spinPlaneCharacter k z • spinPlanePhase k) z := by
  exact (spinPlanePhase k).hasFDerivAt.cexp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlaneCharacter_hasFDerivAt
#print axioms TwoAxisHelicoid.Paper.spinPlaneCharacter_torus
