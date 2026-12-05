import TwoAxisHelicoid.PaperUniformHeightSingularShellLength
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology MeasureTheory NNReal ENNReal BigOperators

theorem linear_annular_hausdorff_length_extends_through_origin
    {S:Set E3} {C:ℝ} (cp:0<C)
    (ann:∀ r:ℝ,0<r → μH[1] {x:E3|x∈S ∧ r≤‖x‖ ∧ ‖x‖≤2*r} ≤ ENNReal.ofReal (C*r))
    (R:ℝ) (rp:0<R) : μH[1] (S∩closedBall (0:E3) R) ≤ ENNReal.ofReal ((2*C)*R) := by
  let _ : NullSingletonClass (μH[1] : Measure E3) := Measure.nullSingletonClass_hausdorff _ (by norm_num)
  let r(k:ℕ):=R*((1:ℝ)/2)^(k+1)
  let U(k:ℕ):Set E3:={x|x∈S ∧ r k≤‖x‖ ∧ ‖x‖≤2*r k}
  have radius(k:ℕ):0<r k:=by dsimp [r];positivity
  have upper(k:ℕ):2*r k=R*((1:ℝ)/2)^k:=by dsimp [r];rw [pow_succ];ring
  have cover:S∩closedBall (0:E3) R ⊆ ({0}:Set E3)∪⋃k:ℕ,U k:=by
    rintro x ⟨sx,hR⟩
    by_cases zero:x=0
    · exact Or.inl zero
    have high:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hR
    obtain ⟨k,low,top⟩:=exists_nat_pow_near_of_lt_one (div_pos (norm_pos_iff.mpr zero) rp)
      ((div_le_one rp).mpr high) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
    right
    apply mem_iUnion.mpr
    refine ⟨k,sx,?_,?_⟩
    · change R*(_^_)≤‖x‖
      have h:=(lt_div_iff₀ rp).mp low
      linarith [mul_comm (((1:ℝ)/2)^(k+1)) R]
    · rw [upper]; exact ((div_le_iff₀ rp).mp top).trans_eq (mul_comm _ _)
  have bound(k:ℕ):μH[1] (U k)≤ENNReal.ofReal (C*R)*(2⁻¹:ℝ≥0∞)^k:=by
    apply (ann _ (radius k)).trans
    have h:r k≤R*((1:ℝ)/2)^k:=by rw [←upper];linarith [radius k]
    calc
      _ ≤ ENNReal.ofReal ((C*R)*((1:ℝ)/2)^k) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left h cp.le
      _ = _ := by rw [ENNReal.ofReal_mul (mul_pos cp rp).le,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)];norm_num
  calc
    _ ≤ μH[1] (({0}:Set E3) ∪ ⋃k:ℕ,U k) := measure_mono cover
    _ ≤ μH[1] ({0}:Set E3)+μH[1] (⋃k:ℕ,U k) := measure_union_le _ _
    _ ≤ ∑' k:ℕ, μH[1] (U k) := by rw [measure_singleton,zero_add];exact measure_iUnion_le _
    _ ≤ ∑' k:ℕ, ENNReal.ofReal (C*R)*(2⁻¹:ℝ≥0∞)^k := ENNReal.tsum_le_tsum bound
    _ = ENNReal.ofReal ((2*C)*R) := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,
        show (2*C)*R=C*R*2 by ring,ENNReal.ofReal_mul (mul_pos cp rp).le]
      norm_num
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.linear_annular_hausdorff_length_extends_through_origin
