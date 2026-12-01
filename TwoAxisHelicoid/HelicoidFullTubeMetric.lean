import TwoAxisHelicoid.HelicoidTubeMetric

/-! The full width-one parallel-surface estimate, retaining the exact
distance-to-boundary factor used by Definition-Lemma 4.1(2). -/

namespace TwoAxisHelicoid
open Real

theorem symmetric_two_coordinate_full_lower (k a b : ℝ) :
    (1-|k|)^2*(a^2+b^2)≤(a+k*b)^2+(b+k*a)^2 := by
  by_cases hk : 0≤k
  · rw [abs_of_nonneg hk]
    nlinarith [mul_nonneg hk (sq_nonneg (a+b))]
  · rw [abs_of_nonpos (le_of_not_ge hk)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) (sq_nonneg (a-b))]

theorem helicoid_full_tube_normal_differential_bound {r θ s : ℝ}
    (hs : |s|<1) (a b c : ℝ) :
    (1-|s|)^2*(∑ i, (a/(helicoidQ r)^3*standardHelicoidTheta r θ i+
      b/helicoidQ r*standardHelicoidR θ i)^2) ≤
      ∑ i, (a*helicoidTubeR r θ s i+b*helicoidTubeTheta r θ s i+
        c*standardHelicoidNormal r θ i)^2 := by
  rw [standardHelicoid_normal_differential_metric,helicoidTube_vector_metric]
  have hq := helicoidQ_pos r
  have hq1 := helicoidQ_ge_one r
  have hq2 : (1 : ℝ)≤(helicoidQ r)^2 := one_le_pow₀ hq1
  have hq4 : (1 : ℝ)≤(helicoidQ r)^4 := one_le_pow₀ hq1
  have hk : |s/(helicoidQ r)^2|≤|s| := by
    rw [abs_div,abs_of_pos (pow_pos hq 2)]
    exact div_le_self (abs_nonneg s) hq2
  have hc : (1-|s|)^2≤(1-|s/(helicoidQ r)^2|)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hd : (a^2+(helicoidQ r)^2*b^2)/(helicoidQ r)^4≤a^2+(helicoidQ r)^2*b^2 :=
    div_le_self (by positivity) hq4
  have h := symmetric_two_coordinate_full_lower (s/(helicoidQ r)^2) a (helicoidQ r*b)
  have h1 : a+(s/(helicoidQ r)^2)*(helicoidQ r*b)=a+s*b/helicoidQ r := by field_simp
  have h2 : helicoidQ r*b+(s/(helicoidQ r)^2)*a=
      helicoidQ r*(b+s*a/(helicoidQ r)^3) := by field_simp
  rw [h1,h2,mul_pow,mul_pow] at h
  exact (mul_le_mul hc hd (by positivity) (sq_nonneg _)).trans
    (h.trans (by nlinarith [sq_nonneg c]))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.helicoid_full_tube_normal_differential_bound
