import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.NormNum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology BigOperators
abbrev SpinFourierFrequency := Fin 2 → ℤ
abbrev SpinWienerSeries := lp (fun _ : SpinFourierFrequency => ℂ) 1

theorem spinWiener_norm (a:SpinWienerSeries) : ‖a‖=∑' k, ‖a k‖ :=by
  simpa using lp.norm_eq_tsum_rpow (p:=1) (by norm_num) a

theorem spinWiener_summable (a:SpinWienerSeries) : Summable (fun k=>‖a k‖) :=by
  simpa using (lp.memℓp a).summable (by norm_num)

def spinFrequencyShift (i:SpinFourierFrequency) : SpinFourierFrequency ≃ SpinFourierFrequency :=
  Equiv.addRight (-i)

def spinWienerReindex (a:SpinWienerSeries) (e:SpinFourierFrequency ≃ SpinFourierFrequency) : SpinWienerSeries :=
  ⟨fun n=>a (e n),(memℓp_gen_iff (p:=1) (by norm_num)).mpr (by
      simpa only [ENNReal.toReal_one,Real.rpow_one,Function.comp_apply,Function.comp_def] using
        (e.summable_iff (f:=fun n=>‖a n‖)).mpr (spinWiener_summable a))⟩

theorem spinWienerReindex_norm (a:SpinWienerSeries) (e:SpinFourierFrequency ≃ SpinFourierFrequency):
    ‖spinWienerReindex a e‖=‖a‖ :=by
  rw [spinWiener_norm,spinWiener_norm]
  exact e.tsum_eq (fun n=>‖a n‖)

def spinWienerShift (i:SpinFourierFrequency) : SpinWienerSeries →ₗᵢ[ℂ] SpinWienerSeries where
  toFun a:=spinWienerReindex a (spinFrequencyShift i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
  norm_map' a:=spinWienerReindex_norm a _

theorem spinWienerShift_norm (i:SpinFourierFrequency) : ‖(spinWienerShift i).toContinuousLinearMap‖≤1 :=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simp

def spinWienerProduct (a:SpinWienerSeries) : SpinWienerSeries →L[ℂ] SpinWienerSeries :=
  ∑' i, a i • (spinWienerShift i).toContinuousLinearMap

theorem spinWienerProduct_norm_summable (a:SpinWienerSeries) :
    Summable (fun i=>‖a i • (spinWienerShift i).toContinuousLinearMap‖) :=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (spinWiener_summable a)
  intro i
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (spinWienerShift_norm i)

theorem spinWienerProduct_norm (a:SpinWienerSeries) : ‖spinWienerProduct a‖≤‖a‖:=by
  rw [spinWiener_norm]
  exact (norm_tsum_le_tsum_norm (spinWienerProduct_norm_summable a)).trans
    (Summable.tsum_le_tsum (fun i=>by rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (spinWienerShift_norm i))
      (spinWienerProduct_norm_summable a) (spinWiener_summable a))

def spinWienerConvolution : SpinWienerSeries →L[ℂ] SpinWienerSeries →L[ℂ] SpinWienerSeries :=
  LinearMap.mkContinuous
    { toFun:=spinWienerProduct
      map_add':=by
        intro a b
        unfold spinWienerProduct
        simp only [lp.coeFn_add,Pi.add_apply,add_smul]
        exact Summable.tsum_add (spinWienerProduct_norm_summable a).of_norm (spinWienerProduct_norm_summable b).of_norm
      map_smul':=by
        intro z a
        unfold spinWienerProduct
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
        exact ((spinWienerProduct_norm_summable a).of_norm.hasSum.const_smul z).tsum_eq }
    1 (fun a=>by change ‖spinWienerProduct a‖ ≤ 1 * ‖a‖; rw [one_mul]; exact spinWienerProduct_norm a)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinWienerConvolution

