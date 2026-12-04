import TwoAxisHelicoid.PaperSpinBeltramiWienerConvolution

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped BigOperators
open UnitAddTorus
abbrev SpinWienerTorus := UnitAddTorus (Fin 2)
abbrev SpinWienerFunction := C(SpinWienerTorus, ℂ)

theorem spinWienerSynthesis_norm_summable (a : SpinWienerSeries) :
    Summable (fun i => ‖a i • mFourier i‖) := by
  simpa only [norm_smul,mFourier_norm,mul_one] using spinWiener_summable a

def spinWienerSynthesize (a : SpinWienerSeries) : SpinWienerFunction :=
  ∑' i, a i • mFourier i

def spinWienerSynthesis : SpinWienerSeries →L[ℂ] SpinWienerFunction :=
  LinearMap.mkContinuous
    { toFun := spinWienerSynthesize
      map_add' := by
        intro a b
        unfold spinWienerSynthesize
        change (∑' i, (a i + b i) • mFourier i) = _
        trans ∑' i, (a i • mFourier i + b i • mFourier i)
        · exact tsum_congr (fun i => add_smul (a i) (b i) (mFourier i))
        exact Summable.tsum_add (spinWienerSynthesis_norm_summable a).of_norm (spinWienerSynthesis_norm_summable b).of_norm
      map_smul' := by
        intro z a
        unfold spinWienerSynthesize
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
        exact ((spinWienerSynthesis_norm_summable a).of_norm.hasSum.const_smul z).tsum_eq }
    1 (fun a => by
      change ‖spinWienerSynthesize a‖ ≤ 1 * ‖a‖
      rw [one_mul,spinWiener_norm,spinWienerSynthesize]
      simpa only [norm_smul,mFourier_norm,mul_one] using norm_tsum_le_tsum_norm (spinWienerSynthesis_norm_summable a))

theorem spinWienerSynthesis_shift (a : SpinWienerSeries) (i : SpinFourierFrequency) :
    spinWienerSynthesis (spinWienerShift i a) = mFourier i * spinWienerSynthesis a := by
  change (∑' n, a ((spinFrequencyShift i) n) • mFourier n) = mFourier i * ∑' n, a n • mFourier n
  rw [← (spinWienerSynthesis_norm_summable a).of_norm.tsum_mul_left]
  rw [← (Equiv.addRight i).tsum_eq (fun n => a ((spinFrequencyShift i) n) • mFourier n)]
  apply tsum_congr
  intro n
  ext x
  simp [spinFrequencyShift,mFourier_add,mul_left_comm,mul_comm]

theorem spinWienerSynthesis_convolution (a b : SpinWienerSeries) :
    spinWienerSynthesis (spinWienerConvolution a b) = spinWienerSynthesis a * spinWienerSynthesis b := by
  let L := spinWienerSynthesis.comp (ContinuousLinearMap.apply ℂ SpinWienerSeries b)
  change L (∑' i, a i • (spinWienerShift i).toContinuousLinearMap) = spinWienerSynthesis a * spinWienerSynthesis b
  rw [L.map_tsum (spinWienerProduct_norm_summable a).of_norm]
  change _ = (∑' i, a i • mFourier i) * spinWienerSynthesis b
  rw [← (spinWienerSynthesis_norm_summable a).of_norm.tsum_mul_right]
  apply tsum_congr
  intro i
  rw [map_smul]
  change a i • spinWienerSynthesis (spinWienerShift i b) = (a i • mFourier i) * spinWienerSynthesis b
  rw [spinWienerSynthesis_shift,smul_mul_assoc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinWienerSynthesis_convolution
