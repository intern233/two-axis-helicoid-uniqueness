import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- A scalar partition and its derivatives can use the same material
amplitudes even when the chart labels differ on overlaps. -/
theorem sheet_amplitude_sum_error {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : I → ℝ) (v : I → E)
    (a : E) (δ : ℝ) (near : ∀ i, c i ≠ 0 → ‖v i - a‖ ≤ δ) :
    ‖∑ i, c i • v i - (∑ i, c i) • a‖ ≤ (∑ i, |c i|) * δ := by
  classical
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ i, ‖c i • (v i - a)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      by_cases h : c i = 0
      · simp [h]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (near i h) (abs_nonneg _))

/-- Interpolating local unit cutoffs changes their norm by at most the
overlap discrepancy, while the derivative costs at most the absolute sum
of the scalar partition derivatives times that discrepancy. -/
theorem sheet_amplitude_partition_bounds {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c d : I → ℝ) (v : I → E)
    (a : E) (δ : ℝ) (unit : ‖a‖ = 1) (pos : ∀ i, 0 ≤ c i)
    (one : ∑ i, c i = 1) (zero : ∑ i, d i = 0)
    (near : ∀ i, c i ≠ 0 ∨ d i ≠ 0 → ‖v i - a‖ ≤ δ) :
    |‖∑ i, c i • v i‖ - 1| ≤ δ ∧
      ‖∑ i, d i • v i‖ ≤ (∑ i, |d i|) * δ := by
  have C := sheet_amplitude_sum_error c v a δ (fun i h => near i (Or.inl h))
  have D := sheet_amplitude_sum_error d v a δ (fun i h => near i (Or.inr h))
  simp_rw [abs_of_nonneg (pos _)] at C
  rw [one, one_smul, one_mul] at C
  rw [zero, zero_smul, sub_zero] at D
  exact ⟨unit ▸ (abs_norm_sub_norm_le _ _).trans C, D⟩

/-- Pointwise product-rule comparison with the constant unit cutoff in
one material chart. The estimate is uniform in the number of sheets. -/
theorem sheet_amplitude_product_error {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c d : I → ℝ) (v : I → E)
    (a : E) (δ φ φd : ℝ) (pos : ∀ i, 0 ≤ c i)
    (one : ∑ i, c i = 1) (zero : ∑ i, d i = 0)
    (near : ∀ i, c i ≠ 0 ∨ d i ≠ 0 → ‖v i - a‖ ≤ δ) :
    ‖(φd • ∑ i, c i • v i) + (φ • ∑ i, d i • v i) - φd • a‖ ≤
      (|φd| + |φ| * ∑ i, |d i|) * δ := by
  have C := sheet_amplitude_sum_error c v a δ (fun i h => near i (Or.inl h))
  have D := sheet_amplitude_sum_error d v a δ (fun i h => near i (Or.inr h))
  simp_rw [abs_of_nonneg (pos _)] at C
  rw [one, one_smul, one_mul] at C
  rw [zero, zero_smul, sub_zero] at D
  rw [show (φd • ∑ i, c i • v i) + (φ • ∑ i, d i • v i) - φd • a =
       φd • ((∑ i, c i • v i) - a) + φ • ∑ i, d i • v i by rw [smul_sub]; abel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ |φd| * δ + |φ| * ((∑ i, |d i|) * δ) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left C (abs_nonneg _))
        (mul_le_mul_of_nonneg_left D (abs_nonneg _))
    _ = _ := by ring

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.sheet_amplitude_sum_error
#print axioms TwoAxisHelicoid.Paper.sheet_amplitude_partition_bounds
#print axioms TwoAxisHelicoid.Paper.sheet_amplitude_product_error
