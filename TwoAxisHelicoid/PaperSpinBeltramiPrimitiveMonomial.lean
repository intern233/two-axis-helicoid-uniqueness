import TwoAxisHelicoid.PaperSpinBeltramiPlaneCharacter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped ComplexConjugate

theorem spinFourierFrequencyComplex_ne {k : SpinFourierFrequency} (hk : k ≠ 0) :
    spinFourierFrequencyComplex k ≠ 0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp [spinFourierFrequencyComplex,Complex.mul_re] at hx
  simp [spinFourierFrequencyComplex,Complex.mul_im] at hy
  apply hk
  funext i
  fin_cases i
  · exact_mod_cast hx
  · exact_mod_cast hy

def spinPrimitiveDenominator (k : SpinFourierFrequency) : ℂ :=
  (Real.pi : ℂ) * Complex.I * spinFourierFrequencyComplex k

theorem spinPrimitiveDenominator_ne {k : SpinFourierFrequency} (hk : k ≠ 0) :
    spinPrimitiveDenominator k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
    (spinFourierFrequencyComplex_ne hk)

def spinPrimitiveMode (k : SpinFourierFrequency) (z : ℂ) : ℂ :=
  if k = 0 then conj z else (spinPrimitiveDenominator k)⁻¹ * (spinPlaneCharacter k z - 1)

def spinPrimitiveModeDerivative (k : SpinFourierFrequency) (z : ℂ) : SpinPlaneEnd :=
  spinPlaneCharacter k z • spinWirtingerLinear (spinBeltramiSymbol k) 1

@[simp] theorem spinPrimitiveMode_at_zero (k : SpinFourierFrequency) : spinPrimitiveMode k 0 = 0 := by
  simp [spinPrimitiveMode]

theorem spinPrimitiveModeDerivative_norm (k : SpinFourierFrequency) (z : ℂ) :
    ‖spinPrimitiveModeDerivative k z‖ ≤ 2 := by
  rw [spinPrimitiveModeDerivative,norm_smul,spinPlaneCharacter_norm,one_mul]
  have h := spinWirtingerLinear_norm (spinBeltramiSymbol k) 1
  rw [norm_one] at h
  exact h.trans (by simpa only [one_add_one_eq_two] using add_le_add_left (spinBeltramiSymbol_norm k) 1)

theorem spinPrimitiveMode_hasFDerivAt (k : SpinFourierFrequency) (z : ℂ) :
    HasFDerivAt (spinPrimitiveMode k) (spinPrimitiveModeDerivative k z) z := by
  by_cases hk : k = 0
  · subst k
    have heq : spinPrimitiveModeDerivative 0 z = Complex.conjCLE.toContinuousLinearMap := by
      ext h
      simp [spinPrimitiveModeDerivative,spinPlaneCharacter,spinPlanePhase,spinBeltramiSymbol,
        spinFourierFrequencyComplex,spinWirtingerLinear_apply]
    rw [heq]
    have hf : spinPrimitiveMode 0 = Complex.conjCLE.toContinuousLinearMap := by funext y; simp [spinPrimitiveMode]
    rw [hf]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  · have hd := ((spinPlaneCharacter_hasFDerivAt k z).sub_const (1 : ℂ)).const_mul (spinPrimitiveDenominator k)⁻¹
    have heq : (spinPrimitiveDenominator k)⁻¹ • (spinPlaneCharacter k z • spinPlanePhase k) =
        spinPrimitiveModeDerivative k z := by
      ext h
      change (spinPrimitiveDenominator k)⁻¹ * (spinPlaneCharacter k z * ((Real.pi * Complex.I) *
        (conj (spinFourierFrequencyComplex k)*h + (spinFourierFrequencyComplex k)*conj h))) =
        spinPlaneCharacter k z * (spinBeltramiSymbol k * h + 1 * conj h)
      unfold spinPrimitiveDenominator spinBeltramiSymbol
      field_simp [spinFourierFrequencyComplex_ne hk,Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [← heq]
    have hf : spinPrimitiveMode k = fun y => (spinPrimitiveDenominator k)⁻¹ * (spinPlaneCharacter k y - 1) := by funext y; simp [spinPrimitiveMode,hk]
    rw [hf]
    exact hd

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPrimitiveMode_hasFDerivAt
#print axioms TwoAxisHelicoid.Paper.spinPrimitiveModeDerivative_norm
