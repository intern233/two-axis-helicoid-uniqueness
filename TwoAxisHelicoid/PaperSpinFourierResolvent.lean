import TwoAxisHelicoid.PaperSpinFourierPartialDerivative
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus

def spinFrequencyWeight (n : ℤ) : ℝ := 1 / (1+(n:ℝ)^2)

theorem spinFrequencyWeight_pos (n : ℤ) : 0 < spinFrequencyWeight n := by
  unfold spinFrequencyWeight
  positivity

theorem spinFrequencyWeight_summable : Summable spinFrequencyWeight := by
  have hp := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  apply Summable.of_nonneg_of_le (fun n => (spinFrequencyWeight_pos n).le) _ (hp.update 0 1)
  intro n
  by_cases hn : n = 0
  · simp [hn,spinFrequencyWeight]
  · rw [Function.update_of_ne hn]
    have hz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hz) (by linarith)

def spinFrequencyPairWeight (k : SpinFourierFrequency) : ℝ :=
  spinFrequencyWeight (k 0) * spinFrequencyWeight (k 1)

theorem spinFrequencyPairWeight_pos (k : SpinFourierFrequency) : 0 < spinFrequencyPairWeight k :=
  mul_pos (spinFrequencyWeight_pos _) (spinFrequencyWeight_pos _)

theorem spinFrequencyPairWeight_summable : Summable spinFrequencyPairWeight := by
  let p : ℤ×ℤ → ℝ := fun q=> spinFrequencyWeight q.1 * spinFrequencyWeight q.2
  have hp : Summable p := by
    apply (summable_prod_of_nonneg (f:=p) (fun q => (mul_pos (spinFrequencyWeight_pos q.1) (spinFrequencyWeight_pos q.2)).le)).mpr
    refine ⟨fun x => spinFrequencyWeight_summable.mul_left (spinFrequencyWeight x), ?_⟩
    change Summable (fun x => ∑' y, spinFrequencyWeight x * spinFrequencyWeight y)
    simpa only [spinFrequencyWeight_summable.tsum_mul_left] using spinFrequencyWeight_summable.mul_right (∑' n, spinFrequencyWeight n)
  exact ((finTwoArrowEquiv ℤ).summable_iff (f:=p)).mpr hp

def spinTorusScreenedCoefficient (f : SpinWienerFunction) (k : SpinFourierFrequency) : ℂ :=
  (spinFrequencyPairWeight k : ℂ) * spinTorusCoeff k f

theorem spinTorusScreenedCoefficient_bound (f : SpinWienerFunction) (k : SpinFourierFrequency) :
    ‖spinTorusScreenedCoefficient f k‖ ≤ spinFrequencyPairWeight k * ‖f‖ := by
  rw [spinTorusScreenedCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (spinFrequencyPairWeight_pos _)]
  exact mul_le_mul_of_nonneg_left (spinTorusCoeff_norm k f) (spinFrequencyPairWeight_pos k).le

def spinTorusResolventSequence (f : SpinWienerFunction) : SpinWienerSeries :=
  ⟨spinTorusScreenedCoefficient f,(memℓp_gen_iff (p:=1) (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using Summable.of_nonneg_of_le
      (fun k=>norm_nonneg _) (spinTorusScreenedCoefficient_bound f) (spinFrequencyPairWeight_summable.mul_right ‖f‖))⟩

def spinTorusResolvent : SpinWienerFunction →L[ℂ] SpinWienerSeries :=
  LinearMap.mkContinuous
    { toFun:=spinTorusResolventSequence
      map_add':=by
        intro f g
        apply Subtype.ext
        funext k
        change (spinFrequencyPairWeight k : ℂ)*spinTorusCoeff k (f+g)=
          (spinFrequencyPairWeight k : ℂ)*spinTorusCoeff k f + (spinFrequencyPairWeight k : ℂ)*spinTorusCoeff k g
        rw [map_add,mul_add]
      map_smul':=by
        intro c f
        apply Subtype.ext
        funext k
        change (spinFrequencyPairWeight k : ℂ)*spinTorusCoeff k (c • f)=c*((spinFrequencyPairWeight k : ℂ)*spinTorusCoeff k f)
        rw [map_smul,smul_eq_mul,mul_left_comm] }
    (∑' k,spinFrequencyPairWeight k) (fun f => by
      change ‖spinTorusResolventSequence f‖ ≤ _
      rw [spinWiener_norm,←spinFrequencyPairWeight_summable.tsum_mul_right]
      exact (spinWiener_summable _).tsum_le_tsum (spinTorusScreenedCoefficient_bound f) (spinFrequencyPairWeight_summable.mul_right _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTorusResolvent
