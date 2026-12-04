import TwoAxisHelicoid.PaperSpinBeltramiIntegratedCoordinates
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper

theorem spinPrimitiveMode_lipschitz (k : SpinFourierFrequency) :
    LipschitzWith 2 (spinPrimitiveMode k) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun z => (spinPrimitiveMode_hasFDerivAt k z).differentiableAt)
  intro z
  rw [(spinPrimitiveMode_hasFDerivAt k z).fderiv]
  exact_mod_cast spinPrimitiveModeDerivative_norm k z

theorem spinPrimitiveMode_bound (k : SpinFourierFrequency) (z : ℂ) :
    ‖spinPrimitiveMode k z‖ ≤ 2 * ‖z‖ := by
  simpa [dist_eq_norm] using (spinPrimitiveMode_lipschitz k).dist_le_mul z 0

theorem spinPrimitiveSeries_summable (a : SpinWienerSeries) (z : ℂ) :
    Summable (fun k => ‖a k * spinPrimitiveMode k z‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((spinWiener_summable a).mul_right (2*‖z‖))
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (spinPrimitiveMode_bound k z) (norm_nonneg _)

theorem spinPlanePrimitive_bound (a : SpinWienerSeries) (z : ℂ) :
    ‖spinPlanePrimitive a z‖ ≤ (2*‖z‖)*‖a‖ := by
  rw [mul_comm (2*‖z‖),spinWiener_norm,←(spinWiener_summable a).tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (spinPrimitiveSeries_summable a z)).trans
    ((spinPrimitiveSeries_summable a z).tsum_le_tsum (fun k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (spinPrimitiveMode_bound k z) (norm_nonneg _))
      ((spinWiener_summable a).mul_right _))

def spinPlanePrimitiveEval (z : ℂ) : SpinWienerSeries →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => spinPlanePrimitive a z
      map_add' := by
        intro a b
        change (∑' k, (a k + b k) * spinPrimitiveMode k z) = _ 
        trans ∑' k, (a k * spinPrimitiveMode k z + b k * spinPrimitiveMode k z)
        · exact tsum_congr (fun k => add_mul (a k) (b k) _)
        exact (spinPrimitiveSeries_summable a z).of_norm.tsum_add (spinPrimitiveSeries_summable b z).of_norm
      map_smul' := by
        intro c a
        change (∑' k, (c*a k)*spinPrimitiveMode k z) = c*(∑' k, a k*spinPrimitiveMode k z)
        simp_rw [mul_assoc]
        exact (spinPrimitiveSeries_summable a z).of_norm.tsum_mul_left _ }
    (2*‖z‖) (fun a => spinPlanePrimitive_bound a z)

theorem spinPlanePrimitive_lipschitz (a : SpinWienerSeries) :
    LipschitzWith (2*‖a‖₊) (spinPlanePrimitive a) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun z => (spinPlanePrimitive_hasFDerivAt a z).differentiableAt)
  intro z
  rw [(spinPlanePrimitive_hasFDerivAt a z).fderiv,←(spinPlanePrimitive_derivativeSum a z).tsum_eq]
  change ‖∑' k, a k • spinPrimitiveModeDerivative k z‖ ≤ (2 : ℝ)*‖a‖
  have hb (k) : ‖a k • spinPrimitiveModeDerivative k z‖ ≤ ‖a k‖*2 := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spinPrimitiveModeDerivative_norm k z) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun k=>norm_nonneg _) hb ((spinWiener_summable a).mul_right 2)
  rw [mul_comm (2 : ℝ),spinWiener_norm,← (spinWiener_summable a).tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb ((spinWiener_summable a).mul_right _))

theorem spinPlanePrimitiveEval_lipschitz : LipschitzWith 2 spinPlanePrimitiveEval := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) dist_nonneg)
  intro a
  change ‖spinPlanePrimitive a z - spinPlanePrimitive a w‖ ≤ ((2 : ℝ)*dist z w)*‖a‖
  have h := (spinPlanePrimitive_lipschitz a).dist_le_mul z w
  rw [dist_eq_norm] at h
  exact h.trans_eq (by push_cast; ring)

theorem spinPlanePrimitive_jointContinuous : Continuous (fun p : SpinWienerSeries × ℂ => spinPlanePrimitive p.1 p.2) :=
  (spinPlanePrimitiveEval_lipschitz.continuous.comp continuous_snd).clm_apply continuous_fst

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanePrimitive_jointContinuous
