import TwoAxisHelicoid.PaperSpinWienerFourierSynthesis
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus MeasureTheory Set
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem spinTorusCharacter_add (k : SpinFourierFrequency) (x y : SpinWienerTorus) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp [mFourier,fourier_apply,AddCircle.toCircle_add]
  ring

theorem spinTorusCharacter_norm (k : SpinFourierFrequency) (x : SpinWienerTorus) :
    ‖mFourier k x‖ = 1 := by
  simp [mFourier,fourier_apply]

theorem spinTorusCoeff_integrable (k : SpinFourierFrequency) (f : SpinWienerFunction) :
    Integrable (fun x => mFourier (-k) x * f x) := by
  exact ((mFourier (-k)).continuous.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem spinTorusCoeff_norm (k : SpinFourierFrequency) (f : SpinWienerFunction) :
    ‖mFourierCoeff f k‖ ≤ ‖f‖ := by
  refine (norm_integral_le_of_norm_le_const (μ:=volume) (C:=‖f‖) (Filter.Eventually.of_forall (fun x=> ?_))).trans_eq ?_
  · change ‖mFourier (-k) x * f x‖ ≤ ‖f‖
    rw [norm_mul,spinTorusCharacter_norm,one_mul]
    exact f.norm_coe_le_norm x
  · simp

def spinTorusCoeff (k : SpinFourierFrequency) : SpinWienerFunction →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => mFourierCoeff f k
      map_add' := by
        intro f g
        change (∫ x, mFourier (-k) x * (f x + g x)) = _
        simpa only [mFourierCoeff,smul_eq_mul,mul_add] using integral_add (spinTorusCoeff_integrable k f) (spinTorusCoeff_integrable k g)
      map_smul' := by
        intro c f
        change (∫ x, mFourier (-k) x * (c * f x)) = c * (∫ x, mFourier (-k) x * f x)
        simp only [mul_left_comm (mFourier (-k) _) c,integral_const_mul] }
    1 (fun f => (spinTorusCoeff_norm k f).trans_eq (one_mul _).symm)

def spinTorusTranslate (y : SpinWienerTorus) (f : SpinWienerFunction) : SpinWienerFunction :=
  ⟨fun x => f (x+y),f.continuous.comp (continuous_id.add continuous_const)⟩

theorem spinTorusCoeff_translate (y : SpinWienerTorus) (f : SpinWienerFunction) (k : SpinFourierFrequency) :
    spinTorusCoeff k (spinTorusTranslate y f) = mFourier k y * spinTorusCoeff k f := by
  change (∫ x, mFourier (-k) x * f (x+y)) = mFourier k y * ∫ x, mFourier (-k) x * f x
  rw [←integral_const_mul]
  rw [← integral_add_right_eq_self (fun x => mFourier k y * (mFourier (-k) x * f x)) y]
  apply integral_congr_ae
  filter_upwards with x
  rw [spinTorusCharacter_add]
  have h : mFourier (-k) y * mFourier k y = 1 := by
    rw [←mFourier_add,neg_add_cancel,mFourier_zero,ContinuousMap.one_apply]
  calc
    _ = (mFourier (-k) y * mFourier k y) * (mFourier (-k) x * f (x+y)) := by rw [h,one_mul]
    _ = _ := by ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTorusCoeff_translate
