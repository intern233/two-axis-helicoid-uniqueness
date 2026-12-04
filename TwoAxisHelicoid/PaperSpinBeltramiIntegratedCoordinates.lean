import TwoAxisHelicoid.PaperSpinBeltramiPrimitiveMonomial
import TwoAxisHelicoid.PaperSpinBeltramiWienerInverse
import TwoAxisHelicoid.PaperSpinWienerFourierSynthesis
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped ComplexConjugate

def spinPlaneSynthesis (a : SpinWienerSeries) (z : ℂ) : ℂ :=
  spinWienerSynthesis a (spinPlaneTorus z)

theorem spinPlaneSynthesis_hasSum (a : SpinWienerSeries) (z : ℂ) :
    HasSum (fun k => a k * spinPlaneCharacter k z) (spinPlaneSynthesis a z) := by
  have h := ((spinWienerSynthesis_norm_summable a).of_norm.hasSum).mapL
    (ContinuousMap.evalCLM ℂ (M := ℂ) (spinPlaneTorus z))
  change HasSum _ ((∑' k, a k • UnitAddTorus.mFourier k) (spinPlaneTorus z))
  simpa only [spinPlaneCharacter_torus,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,
    smul_eq_mul] using h

def spinPlanePrimitive (a : SpinWienerSeries) (z : ℂ) : ℂ :=
  ∑' k, a k * spinPrimitiveMode k z

theorem spinPlanePrimitive_derivativeSum (a : SpinWienerSeries) (z : ℂ) :
    HasSum (fun k => a k • spinPrimitiveModeDerivative k z)
      (spinWirtingerLinear (spinPlaneSynthesis (spinBeurlingTransform a) z) (spinPlaneSynthesis a z)) := by
  have h := ((spinPlaneSynthesis_hasSum (spinBeurlingTransform a) z).smul_const
    (ContinuousLinearMap.id ℝ ℂ)).add ((spinPlaneSynthesis_hasSum a z).smul_const Complex.conjCLE.toContinuousLinearMap)
  apply h.congr_fun
  intro k
  ext y
  symm
  change (spinBeurlingTransform a k * spinPlaneCharacter k z)*y +
    (a k * spinPlaneCharacter k z)*conj y =
    a k * (spinPlaneCharacter k z * (spinBeltramiSymbol k*y + 1*conj y))
  rw [spinBeurlingTransform_apply]
  ring

theorem spinPlanePrimitive_hasFDerivAt (a : SpinWienerSeries) (z : ℂ) :
    HasFDerivAt (spinPlanePrimitive a)
      (spinWirtingerLinear (spinPlaneSynthesis (spinBeurlingTransform a) z) (spinPlaneSynthesis a z)) z := by
  rw [← (spinPlanePrimitive_derivativeSum a z).tsum_eq]
  apply hasFDerivAt_tsum ((spinWiener_summable a).mul_right 2)
    (fun k y => (spinPrimitiveMode_hasFDerivAt k y).const_mul (a k))
  · intro k y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spinPrimitiveModeDerivative_norm k y) (norm_nonneg _)
  · exact (show Summable (fun k => a k * spinPrimitiveMode k 0) by simp)

def spinPlaneBeltramiCoordinate (a : SpinWienerSeries) (z : ℂ) : ℂ :=
  z + spinPlanePrimitive (spinBeltramiSolution a) z

def spinPlaneBeltramiDz (a : SpinWienerSeries) (z : ℂ) : ℂ :=
  1 + spinPlaneSynthesis (spinBeurlingTransform (spinBeltramiSolution a)) z

theorem spinPlaneBeltramiCoordinate_hasFDerivAt {a : SpinWienerSeries} (ha : ‖a‖ < 1) (z : ℂ) :
    HasFDerivAt (spinPlaneBeltramiCoordinate a)
      (spinWirtingerLinear (spinPlaneBeltramiDz a z) (spinPlaneSynthesis a z * spinPlaneBeltramiDz a z)) z := by
  have h := (hasFDerivAt_id z).add (spinPlanePrimitive_hasFDerivAt (spinBeltramiSolution a) z)
  have hcoeff := congrArg (fun b => spinPlaneSynthesis b z) (spinBeltramiSolution_eq ha)
  change spinPlaneSynthesis (spinBeltramiSolution a) z = spinWienerSynthesis (_+_) (spinPlaneTorus z) at hcoeff
  rw [map_add, spinWienerSynthesis_convolution, ContinuousMap.add_apply, ContinuousMap.mul_apply] at hcoeff
  have heq : ContinuousLinearMap.id ℝ ℂ +
      spinWirtingerLinear (spinPlaneSynthesis (spinBeurlingTransform (spinBeltramiSolution a)) z)
        (spinPlaneSynthesis (spinBeltramiSolution a) z) =
      spinWirtingerLinear (spinPlaneBeltramiDz a z) (spinPlaneSynthesis a z * spinPlaneBeltramiDz a z) := by
    ext v
    simp only [add_apply,ContinuousLinearMap.id_apply,spinWirtingerLinear_apply,spinPlaneBeltramiDz]
    rw [hcoeff]
    unfold spinPlaneSynthesis
    ring
  rw [← heq]
  exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlaneBeltramiCoordinate_hasFDerivAt
