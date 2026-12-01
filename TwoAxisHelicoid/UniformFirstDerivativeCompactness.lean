import TwoAxisHelicoid.UniformLipschitzSubsequence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology NNReal

/-- Compactness of actual maps and their first derivatives. The limit
derivative is identified by the uniform limit theorem, rather than
postulated as independent data. -/
theorem uniform_first_derivative_subsequence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ℕ → ℂ → E) {r C H : ℝ} (rp : 0 < r) (Cp : 0 ≤ C) (_Hp : 0 ≤ H)
    (center : ∀ n, F n 0 = 0)
    (differentiable : ∀ n z, z ∈ ball 0 r → DifferentiableAt ℝ (F n) z)
    (speed : ∀ n z, z ∈ ball 0 r → ‖fderiv ℝ (F n) z‖ ≤ C)
    (variation : ∀ n z w, z ∈ ball 0 r → w ∈ ball 0 r →
      ‖F n w-F n z‖ ≤ C*‖w-z‖)
    (derivative_variation : ∀ n z w, z ∈ ball 0 r → w ∈ ball 0 r →
      ‖fderiv ℝ (F n) w-fderiv ℝ (F n) z‖ ≤ H*‖w-z‖) :
    ∃ (σ : ℕ → ℕ) (f : ℂ → E) (D : ℂ → ℂ →L[ℝ] E), StrictMono σ ∧
      ContinuousOn f (closedBall 0 (r/2)) ∧ ContinuousOn D (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => F (σ n)) f atTop (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (σ n))) D atTop (closedBall 0 (r/2)) ∧
      (∀ z ∈ ball 0 (r/2), HasFDerivAt f (D z) z) ∧ f 0 = 0 := by
  classical
  let S : Set ℂ := closedBall 0 (r/2)
  let K := S
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) (r/2))
  have inside {z : ℂ} (hz : z ∈ S) : z ∈ ball 0 r := by
    have h := mem_closedBall_zero_iff.mp hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt h (by linarith))
  let J : ℕ → K → E × (ℂ →L[ℝ] E) := fun n z => (F n z, fderiv ℝ (F n) z)
  let L : ℝ≥0 := ⟨max C H, le_trans Cp (le_max_left _ _)⟩
  have lip (n : ℕ) : LipschitzWith L (J n) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change max (dist (F n z) (F n w))
      (dist (fderiv ℝ (F n) z) (fderiv ℝ (F n) w)) ≤ max C H * dist z w
    apply max_le
    · have h := variation n w z (inside w.property) (inside z.property)
      have h' : dist (F n z) (F n w) ≤ C*dist z w := by
        simpa only [dist_eq_norm, Subtype.dist_eq] using h
      exact h'.trans
        (mul_le_mul_of_nonneg_right (le_max_left C H) (dist_nonneg : 0 ≤ dist z w))
    · have h := derivative_variation n w z (inside w.property) (inside z.property)
      have h' : dist (fderiv ℝ (F n) z) (fderiv ℝ (F n) w) ≤ H*dist z w := by
        simpa only [dist_eq_norm, Subtype.dist_eq] using h
      exact h'.trans
        (mul_le_mul_of_nonneg_right (le_max_right C H) (dist_nonneg : 0 ≤ dist z w))
  have bounded (n : ℕ) (z : K) : ‖J n z‖ ≤ max (C*(r/2)) C := by
    change max ‖F n z‖ ‖fderiv ℝ (F n) z‖ ≤ _
    apply max_le
    · have v := variation n 0 z (mem_ball_self rp) (inside z.property)
      rw [center, sub_zero, sub_zero] at v
      exact (v.trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp z.property) Cp)).trans (le_max_left _ _)
    · exact (speed n z (inside z.property)).trans (le_max_right _ _)
  obtain ⟨σ, j, increasing, continuous, convergence⟩ :=
    bounded_lipschitz_uniform_subsequence J lip bounded
  let f : ℂ → E := fun z => if hz : z ∈ S then (j ⟨z,hz⟩).1 else 0
  let D : ℂ → ℂ →L[ℝ] E := fun z => if hz : z ∈ S then (j ⟨z,hz⟩).2 else 0
  have feq : ∀ z : K, f z = (j z).1 := by intro z; exact dite_eq_left z.property
  have deq : ∀ z : K, D z = (j z).2 := by intro z; exact dite_eq_left z.property
  have cf : ContinuousOn f S := continuousOn_iff_continuous_domRestrict.mpr
    (by convert continuous.fst using 1; funext z; exact feq z)
  have cd : ContinuousOn D S := continuousOn_iff_continuous_domRestrict.mpr
    (by convert continuous.snd using 1; funext z; exact deq z)
  have fc : TendstoUniformlyOn (fun n => F (σ n)) f atTop S := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def, feq, J] using
      uniformContinuous_fst.comp_tendstoUniformly convergence
  have dc : TendstoUniformlyOn (fun n => fderiv ℝ (F (σ n))) D atTop S := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def, deq, J] using
      uniformContinuous_snd.comp_tendstoUniformly convergence
  refine ⟨σ, f, D, increasing, cf, cd, fc, dc, ?_, ?_⟩
  · intro z hz
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (dc.mono ball_subset_closedBall)
      (fun n w hw => (differentiable (σ n) w (inside (ball_subset_closedBall hw))).hasFDerivAt)
      (fun w hw => fc.tendsto_at (ball_subset_closedBall hw)) hz
  · have zero_mem : (0 : ℂ) ∈ S := mem_closedBall_self (by positivity)
    have h := fc.tendsto_at zero_mem
    simp only [center] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniform_first_derivative_subsequence
