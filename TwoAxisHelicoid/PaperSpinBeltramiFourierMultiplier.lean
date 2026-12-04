import TwoAxisHelicoid.PaperSpinBeltramiWienerConvolution

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped ComplexConjugate
theorem spinWiener_multiplier_pointwise {m : SpinFourierFrequency → ℂ} (hm : ∀ i, ‖m i‖ ≤ 1)
    (a : SpinWienerSeries) (i : SpinFourierFrequency) : ‖m i * a i‖ ≤ ‖a i‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm i)

def spinWienerMultiply {m : SpinFourierFrequency → ℂ} (hm : ∀ i, ‖m i‖ ≤ 1)
    (a : SpinWienerSeries) : SpinWienerSeries :=
  ⟨fun i => m i * a i, (lp.memℓp a).mono' (spinWiener_multiplier_pointwise hm a)⟩

def spinWienerMultiplier {m : SpinFourierFrequency → ℂ} (hm : ∀ i, ‖m i‖ ≤ 1) :
    SpinWienerSeries →L[ℂ] SpinWienerSeries :=
  LinearMap.mkContinuous
    { toFun := spinWienerMultiply hm
      map_add' := by
        intro a b
        apply Subtype.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext i
        exact mul_left_comm _ _ _ }
    1 (fun a=>by rw [one_mul]; exact lp.norm_mono one_ne_zero (spinWiener_multiplier_pointwise hm a))

theorem spinWienerMultiplier_norm {m : SpinFourierFrequency → ℂ} (hm : ∀ i, ‖m i‖ ≤ 1) :
    ‖spinWienerMultiplier hm‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  exact lp.norm_mono one_ne_zero (spinWiener_multiplier_pointwise hm a)

def spinFourierFrequencyComplex (k : SpinFourierFrequency) : ℂ :=
  k 0 + Complex.I * k 1

def spinBeltramiSymbol (k : SpinFourierFrequency) : ℂ :=
  conj (spinFourierFrequencyComplex k) / spinFourierFrequencyComplex k

theorem spinBeltramiSymbol_norm (k : SpinFourierFrequency) : ‖spinBeltramiSymbol k‖ ≤ 1 := by
  rw [spinBeltramiSymbol, norm_div, Complex.norm_conj]
  by_cases h : spinFourierFrequencyComplex k = 0
  · simp [h]
  · simp [norm_ne_zero_iff.mpr h]

def spinBeurlingTransform : SpinWienerSeries →L[ℂ] SpinWienerSeries :=
  spinWienerMultiplier spinBeltramiSymbol_norm

theorem spinBeurlingTransform_norm : ‖spinBeurlingTransform‖ ≤ 1 :=
  spinWienerMultiplier_norm _

theorem spinBeurlingTransform_apply (a : SpinWienerSeries) (k : SpinFourierFrequency) :
    spinBeurlingTransform a k = spinBeltramiSymbol k * a k := rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBeurlingTransform_norm
