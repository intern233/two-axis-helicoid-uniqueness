import TwoAxisHelicoid.LeftRootParameters

/-! # The strict root-balance bounds of final-paper Lemma 10.6 -/

namespace TwoAxisHelicoid

/-- Both beta bounds are strict.  The old `leftBeta_bounds` lost the
strictness of `q/2 < ρ < q` when passing to a reusable weak estimate. -/
theorem leftBeta_strict_bounds {t : ℝ} (ht : 0 < t) (htu : t ≤ 1/4) :
    leftNome t < leftBeta t ∧ leftBeta t < 2 * leftNome t := by
  have hr := leftRootR_bounds ht htu
  have hq := leftNome_pos t
  have hp := leftRootR_pos t
  unfold leftBeta
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith [mul_lt_mul_of_pos_left hr.2 hq]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_lt_mul_of_pos_left hr.1 hq]

/-- The strict positivity in Step 2 of Lemma 10.6. -/
theorem leftBeta_sub_rootR_strict_bounds {t : ℝ} (ht : 0 < t) (htu : t ≤ 1/4) :
    0 < leftBeta t - leftRootR t ∧
      leftBeta t - leftRootR t ≤ 12 * (leftNome t)^2 := by
  refine ⟨sub_pos.mpr ?_, (leftBeta_sub_r_bounds ht htu).2⟩
  exact (leftRootR_bounds ht htu).2.trans (leftBeta_strict_bounds ht htu).1

/-- Final-paper Lemma 10.6 (`lem:root-balance`) with the exact strict lower
bound on beta, for every `0 < t ≤ 1/4`. -/
theorem paper_lemma_10_6 {t : ℝ} (ht : 0 < t) (htu : t ≤ 1/4) :
    (0 < leftEpsilon t ∧ leftEpsilon t ≤ 6 * leftNome t) ∧
      leftNome t < leftBeta t ∧ leftBeta t ≤ 2 * leftNome t :=
  ⟨leftEpsilon_bounds ht htu, (leftBeta_strict_bounds ht htu).1,
    (leftBeta_strict_bounds ht htu).2.le⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.leftBeta_strict_bounds
#print axioms TwoAxisHelicoid.paper_lemma_10_6
