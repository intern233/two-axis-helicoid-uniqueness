import TwoAxisHelicoid.PaperSpinBeltramiFourierMultiplier
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped Topology Ring
abbrev SpinWienerEnd := SpinWienerSeries →L[ℂ] SpinWienerSeries

def spinBeltramiIteration (a : SpinWienerSeries) : SpinWienerEnd :=
  spinWienerConvolution a * spinBeurlingTransform

theorem spinBeltramiIteration_norm (a : SpinWienerSeries) : ‖spinBeltramiIteration a‖ ≤ ‖a‖ := by
  exact (norm_mul_le _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) spinBeurlingTransform_norm).trans (spinWienerProduct_norm a)

theorem spinBeltramiIteration_continuous : Continuous spinBeltramiIteration :=
  spinWienerConvolution.continuous.mul continuous_const

theorem spinBeltramiIteration_unit {a : SpinWienerSeries} (ha : ‖a‖ < 1) :
    IsUnit (1-spinBeltramiIteration a) :=
  (Units.oneSub (spinBeltramiIteration a) ((spinBeltramiIteration_norm a).trans_lt ha)).isUnit

def spinBeltramiSolution (a : SpinWienerSeries) : SpinWienerSeries :=
  (Ring.inverse (1 - spinBeltramiIteration a)) a

theorem spinBeltramiSolution_continuousAt {a : SpinWienerSeries} (ha : ‖a‖ < 1) :
    ContinuousAt spinBeltramiSolution a := by
  have h := NormedRing.inverse_continuousAt (spinBeltramiIteration_unit ha).unit
  rw [IsUnit.unit_spec] at h
  have hL : ContinuousAt (fun c : SpinWienerSeries => (1 : SpinWienerEnd) - spinBeltramiIteration c) a := continuousAt_const.sub spinBeltramiIteration_continuous.continuousAt
  have hR : ContinuousAt (fun c : SpinWienerSeries => Ring.inverse (1 - spinBeltramiIteration c)) a := h.tendsto.comp hL.tendsto
  exact hR.clm_apply continuousAt_id

theorem spinBeltramiSolution_eq {a : SpinWienerSeries} (ha : ‖a‖ < 1) :
    spinBeltramiSolution a = a + spinWienerConvolution a (spinBeurlingTransform (spinBeltramiSolution a)) := by
  have h := congrArg (fun L : SpinWienerEnd => L a)
    (Ring.mul_inverse_cancel _ (spinBeltramiIteration_unit ha))
  change spinBeltramiSolution a - spinWienerConvolution a (spinBeurlingTransform (spinBeltramiSolution a)) = a at h
  exact (sub_eq_iff_eq_add.mp h)

theorem spinBeltramiSolution_unique {a b : SpinWienerSeries} (ha : ‖a‖ < 1)
    (hb : b = a + spinWienerConvolution a (spinBeurlingTransform b)) :
    b = spinBeltramiSolution a := by
  have hb' : (1 - spinBeltramiIteration a) b = a := sub_eq_iff_eq_add.mpr hb
  change b = (Ring.inverse (1 - spinBeltramiIteration a)) a
  have h := congrArg (fun L : SpinWienerEnd => L b)
    (Ring.inverse_mul_cancel _ (spinBeltramiIteration_unit ha))
  change (Ring.inverse (1 - spinBeltramiIteration a)) ((1 - spinBeltramiIteration a) b) = b at h
  rw [hb'] at h
  exact h.symm

@[simp] theorem spinBeltramiSolution_zero : spinBeltramiSolution 0 = 0 := by
  exact map_zero _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBeltramiSolution_eq
#print axioms TwoAxisHelicoid.Paper.spinBeltramiSolution_unique
#print axioms TwoAxisHelicoid.Paper.spinBeltramiSolution_continuousAt
