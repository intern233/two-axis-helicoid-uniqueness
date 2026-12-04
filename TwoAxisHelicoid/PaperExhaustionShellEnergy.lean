import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
theorem finite_logarithmic_exhaustion_energy_of_shell_masses {M:Type*} [MeasurableSpace M]
    (μ:Measure M) (u W:M→ℝ) (um:Measurable u) (wm:Measurable W) (up:∀q,0≤u q) (wp:∀q,0≤W q)
    {C:ℝ} (mass:∀n:ℕ,(∫⁻q in {q| (n:ℝ)≤u q ∧ u q<(n:ℝ)+1},ENNReal.ofReal (W q) ∂μ)≤ENNReal.ofReal C):
    Integrable (fun q=>W q/(1+u q)^2) μ:=by
  let A(n:ℕ):Set M:={q| (n:ℝ)≤u q ∧ u q<(n:ℝ)+1}
  have am(n:ℕ):MeasurableSet (A n):=(measurableSet_le measurable_const um).inter (measurableSet_lt um measurable_const)
  have cover:⋃n,A n=univ:=eq_univ_of_forall fun q=>mem_iUnion.mpr ⟨⌊u q⌋₊,Nat.floor_le (up q),Nat.lt_floor_add_one _⟩
  let b(n:ℕ):ℝ:=1/((n:ℝ)+1)^2
  have bp(n:ℕ):0≤b n:=by dsimp [b];positivity
  have bs:Summable b:=by
    have h:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [b,Nat.cast_add] using (summable_nat_add_iff 1).mpr h
  let F(q:M):ℝ:=W q/(1+u q)^2
  have pos(q:M):0≤F q:=div_nonneg (wp q) (sq_nonneg _)
  have fin(n:ℕ):(∫⁻q in A n,ENNReal.ofReal (F q) ∂μ)≤ENNReal.ofReal (b n)*ENNReal.ofReal C:=by
    calc
      _ ≤ ∫⁻q in A n,ENNReal.ofReal (b n)*ENNReal.ofReal (W q) ∂μ:=by
        apply setLIntegral_mono' (am n)
        intro q hq
        rw [←ENNReal.ofReal_mul (bp n)]
        apply ENNReal.ofReal_le_ofReal
        have den:0<1+u q:=by linarith [up q]
        have np:0<(n:ℝ)+1:=by positivity
        have le:(n:ℝ)+1≤1+u q:=by linarith [hq.1]
        have inv:((1+u q)^2)⁻¹≤(((n:ℝ)+1)^2)⁻¹:=inv_anti₀ (sq_pos_of_pos np) (pow_le_pow_left₀ np.le le 2)
        simpa only [F,b,div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right inv (wp q)
      _ = ENNReal.ofReal (b n)*(∫⁻q in A n,ENNReal.ofReal (W q) ∂μ):=lintegral_const_mul _ (ENNReal.measurable_ofReal.comp wm)
      _ ≤ _:=mul_le_mul_right (mass n) _
  have tot:(∫⁻q,ENNReal.ofReal (F q) ∂μ)<⊤:=by
    have h:=lintegral_iUnion_le (μ:=μ) A (fun q=>ENNReal.ofReal (F q))
    rw [cover,Measure.restrict_univ] at h
    refine (h.trans (ENNReal.tsum_le_tsum fin)).trans_lt ?_
    rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg bp bs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨(wm.div ((measurable_const.add um).pow_const _)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change (∫⁻q,‖F q‖ₑ ∂μ)<⊤
  simpa only [Real.enorm_of_nonneg (pos _)] using tot
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_logarithmic_exhaustion_energy_of_shell_masses
