import TwoAxisHelicoid.SublinearSeparationGrowth

/-!
# Sublinear growth of the separation across dyadic scales

Iterating CM I (II.2.14) at the dyadic scales `R, 2R, …, 2^k R`
(`sublinear_sep_middle_sheet_growth`) along the ray `θ = 0`: if the
multivalued minimal graph has enough sheets at each of these scales, the
separation on `Σ^{0,2π}_{2^k R, 2^{k+1} R}` is at most `2^{(k+2)α}` times its
value at any point of the inner circle `ρ = R`, `0 ≤ θ ≤ 2π`
(`sublinear_sep_multiscale_growth`). Since `2^k ≤ ρ / R` there, this is the
sublinear growth `w(ρ) ≤ 4^α (ρ/R)^α w(R)` used in CM I Part II and in CM IV
(III.2.8).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

theorem sublinear_sep_log_double (R : ℝ) (j : ℕ) :
    Real.log (2 * (2 ^ j * R)) = Real.log (2 ^ (j + 1) * R) := by
  congr 1
  ring

/-- **Sublinear growth across dyadic scales.** -/
theorem sublinear_sep_multiscale_growth {α : ℝ} (hα : 0 < α) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ) (k : ℕ), 0 < R →
      (∀ j : ℕ, j ≤ k →
        SublinearSepMinimalGraph u (sublinearSepGraphRegion (2 ^ j * R) N) ∧
          ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R) N, 0 < sublinearSepSeparation u z) →
      ∀ z : ℂ, Real.log (2 ^ k * R) ≤ z.re → z.re ≤ Real.log (2 ^ (k + 1) * R) →
        0 ≤ z.im → z.im ≤ 2 * Real.pi →
      ∀ z₀ : ℂ, z₀.re = Real.log R → 0 ≤ z₀.im → z₀.im ≤ 2 * Real.pi →
        sublinearSepSeparation u z ≤
          (2 : ℝ) ^ (((k : ℝ) + 2) * α) * sublinearSepSeparation u z₀ := by
  obtain ⟨N, hN, growth⟩ := sublinear_sep_middle_sheet_growth hα
  refine ⟨N, hN, ?_⟩
  intro R u k hR hyp z low high bottom top z₀ re₀ bottom₀ top₀
  have pi0 := Real.pi_pos
  have two : (0 : ℝ) < 2 := by norm_num
  have scale (j : ℕ) : 0 < 2 ^ j * R := by positivity
  have mono (j : ℕ) : Real.log (2 ^ j * R) ≤ Real.log (2 ^ (j + 1) * R) :=
    Real.log_le_log (scale j) (by rw [pow_succ]; nlinarith [scale j])
  have chain : ∀ j : ℕ, j ≤ k → sublinearSepSeparation u (Real.log (2 ^ j * R) : ℂ) ≤
      (2 : ℝ) ^ (((j : ℝ) + 1) * α) * sublinearSepSeparation u z₀ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h := growth R u hR (by simpa using (hyp 0 hj).1) (by simpa using (hyp 0 hj).2)
        (Real.log R : ℂ) (by simp) (by simpa using Real.log_le_log hR (by linarith))
        (by simp) (by simp; positivity) z₀ re₀ bottom₀ top₀
      simpa using h
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := by omega
      have step := growth (2 ^ j * R) u (scale j) (hyp j hj').1 (hyp j hj').2
        (Real.log (2 ^ (j + 1) * R) : ℂ) (by simpa using mono j)
        (by simp [sublinear_sep_log_double R j]) (by simp) (by simp; positivity)
        (Real.log (2 ^ j * R) : ℂ) (by simp) (by simp) (by simp; positivity)
      have prev := ih hj'
      calc sublinearSepSeparation u (Real.log (2 ^ (j + 1) * R) : ℂ)
          ≤ (2 : ℝ) ^ α * sublinearSepSeparation u (Real.log (2 ^ j * R) : ℂ) := step
        _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ (((j : ℝ) + 1) * α) * sublinearSepSeparation u z₀) :=
            mul_le_mul_of_nonneg_left prev (Real.rpow_nonneg two.le _)
        _ = (2 : ℝ) ^ ((((j + 1 : ℕ) : ℝ) + 1) * α) * sublinearSepSeparation u z₀ := by
            rw [← mul_assoc, ← Real.rpow_add two]
            congr 2
            push_cast
            ring
  have last := growth (2 ^ k * R) u (scale k) (hyp k le_rfl).1 (hyp k le_rfl).2 z low
    (by rw [sublinear_sep_log_double R k]; exact high) bottom top
    (Real.log (2 ^ k * R) : ℂ) (by simp) (by simp) (by simp; positivity)
  calc sublinearSepSeparation u z
      ≤ (2 : ℝ) ^ α * sublinearSepSeparation u (Real.log (2 ^ k * R) : ℂ) := last
    _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ (((k : ℝ) + 1) * α) * sublinearSepSeparation u z₀) :=
        mul_le_mul_of_nonneg_left (chain k le_rfl) (Real.rpow_nonneg two.le _)
    _ = (2 : ℝ) ^ (((k : ℝ) + 2) * α) * sublinearSepSeparation u z₀ := by
        rw [← mul_assoc, ← Real.rpow_add two]
        congr 2
        ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_multiscale_growth
