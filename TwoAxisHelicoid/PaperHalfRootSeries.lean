import TwoAxisHelicoid.VerticalHalfLowerBound

/-! # The exact positive paired series in final-paper Lemma 10.4 -/

namespace TwoAxisHelicoid

/-- The exact paired expansion, not only its positivity, at `rho = q`.
It holds for every real `0 < q < 1`. -/
theorem jacobiRealE_at_q_series {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => 4*q^(4*n+2)/(1-q^(4*n+2))^2) ∧
      jacobiRealE (-q^2) q = ∑' n : ℕ, 4*q^(4*n+2)/(1-q^(4*n+2))^2 := by
  have hQ : |-q^2| < 1 := by rw [abs_neg, abs_sq]; nlinarith
  have hq : |q| < 1 := by simpa only [abs_of_pos hq0] using hq1
  have hnq : |-q| < 1 := by simpa only [abs_neg] using hq
  have hs1 := jacobiGeometricSeries_summable hQ hq
  have hs2 := jacobiGeometricSeries_summable hQ hnq
  have he : jacobiRealE (-q^2) q =
      ∑' n : ℕ, (jacobiFraction ((-q^2)^n*q)+jacobiFraction ((-q^2)^n*(-q))) := by
    unfold jacobiRealE
    rw [show -q^2/q = -q by field_simp]
    rw [← jacobiGeometricSeries_split hQ hq]
    exact (hs1.tsum_add hs2).symm
  have term (n : ℕ) :
      jacobiFraction ((-q^2)^n*q)+jacobiFraction ((-q^2)^n*(-q)) =
        4*q^(4*n+2)/(1-q^(4*n+2))^2 := by
    have hb := (jacobi_geometric_argument_abs_le (a := q) hQ n).trans_lt hq
    rw [show (-q^2)^n*(-q) = -((-q^2)^n*q) by ring, jacobiFraction_pair hb]
    have hs : ((-q^2)^n*q)^2 = q^(4*n+2) := by
      calc
        _ = ((-q^2)^n)^2*q^2 := mul_pow _ _ _
        _ = ((-q^2)^2)^n*q^2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
        _ = (q^4)^n*q^2 := by congr 2; ring
        _ = q^(4*n+2) := by rw [← pow_mul, ← pow_add]
    rw [hs]
  exact ⟨(hs1.add hs2).congr term, he.trans (tsum_congr term)⟩

/-- Lemma 10.4(1), with the exact series and its strict positive sign. -/
theorem paper_lemma_10_4_series {t : ℝ} (ht : 0 < t) :
    (jacobiRealE (-(leftNome t)^2) (leftNome t) =
      ∑' j : ℕ, 4*(leftNome t)^(4*j+2)/(1-(leftNome t)^(4*j+2))^2) ∧
      0 < jacobiRealE (-(leftNome t)^2) (leftNome t) ∧ 0 < (thetaG t (1/2)).re :=
  ⟨(jacobiRealE_at_q_series (leftNome_pos t) (leftNome_lt_one ht)).2,
    jacobiRealE_at_q_pos (leftNome_pos t) (leftNome_lt_one ht), thetaG_re_half_pos ht⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.jacobiRealE_at_q_series
#print axioms TwoAxisHelicoid.paper_lemma_10_4_series
