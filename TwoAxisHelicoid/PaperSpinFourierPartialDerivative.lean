import TwoAxisHelicoid.PaperSpinBeltramiTorusCoefficient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus

def spinTorusStep (i : Fin 2) (t : ℝ) : SpinWienerTorus :=
  Pi.single i (t : UnitAddCircle)

theorem spinTorusCharacter_step (k : SpinFourierFrequency) (i : Fin 2) (t : ℝ) :
    mFourier k (spinTorusStep i t) = fourier (k i) (t : UnitAddCircle) := by
  change (∏ j, fourier (k j) ((Pi.single i (t : UnitAddCircle) : SpinWienerTorus) j)) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,fourier_eval_zero]
  · simp

def SpinTorusPartial (i : Fin 2) (f df : SpinWienerFunction) : Prop :=
  HasDerivAt (fun t => spinTorusTranslate (spinTorusStep i t) f) df 0

theorem spinTorusCoeff_partial {i : Fin 2} {f df : SpinWienerFunction} (hd : SpinTorusPartial i f df)
    (k : SpinFourierFrequency) :
    spinTorusCoeff k df = (2 * Real.pi * Complex.I * k i) * spinTorusCoeff k f := by
  have h := ((spinTorusCoeff k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (x:=0) hd
  change HasDerivAt (fun t => spinTorusCoeff k (spinTorusTranslate (spinTorusStep i t) f)) (spinTorusCoeff k df) 0 at h
  simp_rw [spinTorusCoeff_translate,spinTorusCharacter_step] at h
  have e := (hasDerivAt_fourier (1:ℝ) (k i) 0).mul_const (spinTorusCoeff k f)
  simpa only [Complex.ofReal_one,div_one,QuotientAddGroup.mk_zero,fourier_eval_zero,mul_one] using h.unique e

def spinTorusScreen (f ddf : SpinWienerFunction) : SpinWienerFunction :=
  f - ((2 * (Real.pi : ℂ))^2)⁻¹ • ddf

theorem spinTorusCoeff_screen {i : Fin 2} {f df ddf : SpinWienerFunction}
    (hd : SpinTorusPartial i f df) (hdd : SpinTorusPartial i df ddf) (k : SpinFourierFrequency) :
    spinTorusCoeff k (spinTorusScreen f ddf) = (1 + (k i : ℂ)^2) * spinTorusCoeff k f := by
  rw [spinTorusScreen,map_sub,map_smul,smul_eq_mul,spinTorusCoeff_partial hdd,spinTorusCoeff_partial hd]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTorusCoeff_screen
