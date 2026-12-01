import TwoAxisHelicoid.HalfPeriodPositiveSeries
import TwoAxisHelicoid.EtaLambertExpansion

/-!
# The literal first Lambert series in final-paper Definition-Lemma 9.1

The final paper uses `n q^n / (1 - (-1)^n q^n)`. This differs term by term
from the older signed-Lambert numerator; equality of the sums is proved here
by an absolutely convergent even/odd decomposition.
-/

namespace TwoAxisHelicoid
open ArithmeticFunction

private noncomputable def linearLambert (r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * r^n / (1-r^n)

/-- The literal summand in Definition-Lemma 9.1(2), including the harmless
zero-th term (Lean's totalized division gives that term the value zero). -/
noncomputable def paperHalfPeriodLambertTerm (q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * q^n / (1-(-1 : ℝ)^n*q^n)

private theorem linearLambert_summable {r : ℝ} (hr : |r| < 1) :
    Summable (linearLambert r) := by
  simpa only [linearLambert, pow_one] using!
    (summable_norm_pow_mul_geometric_div_one_sub 1 (show ‖r‖ < 1 from hr))

private theorem paperLambert_even (q : ℝ) (n : ℕ) :
    paperHalfPeriodLambertTerm q (2*n) = 2 * linearLambert (q^2) n := by
  have he : Even (2*n) := ⟨n, by omega⟩
  simp only [paperHalfPeriodLambertTerm, linearLambert, he.neg_one_pow, one_mul,
    Nat.cast_mul, Nat.cast_ofNat, pow_mul]
  ring

private theorem linearLambert_neg_even (q : ℝ) (n : ℕ) :
    linearLambert (-q) (2*n) = 2 * linearLambert (q^2) n := by
  have he : Even (2*n) := ⟨n, by omega⟩
  simp only [linearLambert, he.neg_pow, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
  ring

private theorem paperLambert_odd (q : ℝ) (n : ℕ) :
    paperHalfPeriodLambertTerm q (2*n+1) = -linearLambert (-q) (2*n+1) := by
  have ho : Odd (2*n+1) := ⟨n, rfl⟩
  simp only [paperHalfPeriodLambertTerm, linearLambert, ho.neg_one_pow, ho.neg_pow,
    neg_one_mul, sub_neg_eq_add, mul_neg, neg_div, neg_neg]

/-- Absolute convergence and exact decomposition of the final paper's
Lambert summands into two ordinary Lambert series. -/
theorem paperHalfPeriodLambertTerm_sum {q : ℝ} (hq : |q| < 1) :
    Summable (paperHalfPeriodLambertTerm q) ∧
      (∑' n : ℕ, paperHalfPeriodLambertTerm q n) =
        4 * (∑' n : ℕ, linearLambert (q^2) n) - ∑' n : ℕ, linearLambert (-q) n := by
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide : 2 ≠ 0)
  have hn : |-q| < 1 := by simpa only [abs_neg] using hq
  have hs := linearLambert_summable hn
  have hs2 := linearLambert_summable hq2
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro a b h
    change 2*a+1 = 2*b+1 at h
    omega
  have hlo : Summable (fun n : ℕ => linearLambert (-q) (2*n+1)) := hs.comp_injective hi
  have hle : Summable (fun n : ℕ => linearLambert (-q) (2*n)) :=
    (hs2.mul_left 2).congr (fun n => (linearLambert_neg_even q n).symm)
  have hae : Summable (fun n : ℕ => paperHalfPeriodLambertTerm q (2*n)) :=
    (hs2.mul_left 2).congr (fun n => (paperLambert_even q n).symm)
  have hao : Summable (fun n : ℕ => paperHalfPeriodLambertTerm q (2*n+1)) :=
    hlo.neg.congr (fun n => (paperLambert_odd q n).symm)
  refine ⟨hae.even_add_odd hao, ?_⟩
  have hL := tsum_even_add_odd hle hlo
  have hA := tsum_even_add_odd hae hao
  rw [tsum_congr (linearLambert_neg_even q), tsum_mul_left] at hL
  rw [tsum_congr (paperLambert_even q), tsum_mul_left,
    tsum_congr (paperLambert_odd q), tsum_neg] at hA
  linarith

private theorem sigma_succ_series_eq_linearLambert {r : ℝ} (hr : |r| < 1) :
    (∑' n : ℕ, (sigma 1 (n+1) : ℝ)*r^(n+1)) = ∑' n : ℕ, linearLambert r n := by
  rw [← jacobiFraction_series_eq_sigma (show ‖r‖ < 1 from hr),
    ← lambert_linear_eq_jacobi_fraction hr]
  have hs := (linearLambert_summable hr).tsum_eq_zero_add
  have hz : linearLambert r 0 = 0 := by simp [linearLambert]
  rw [hz, zero_add] at hs
  simpa only [linearLambert, Nat.cast_add, Nat.cast_one] using hs.symm

/-- Definition-Lemma 9.1(2), first equality, for the literal final-paper
denominator `1 - (-1)^n q^n`. Summability is absolute over the reals. -/
theorem ellipticFReal_final_paper_lambert {t : ℝ} (ht : 0 < t) :
    let q := Real.exp (-Real.pi*t)
    Summable (fun n : ℕ => paperHalfPeriodLambertTerm q (n+1)) ∧
      ellipticFReal t = Real.pi^2/4 -
        2*Real.pi^2*(∑' n : ℕ, paperHalfPeriodLambertTerm q (n+1)) := by
  let q := Real.exp (-Real.pi*t)
  have hq : |q| < 1 := by
    dsimp [q]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ht
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide : 2 ≠ 0)
  have hn : |-q| < 1 := by simpa only [abs_neg] using hq
  obtain ⟨hs, he⟩ := paperHalfPeriodLambertTerm_sum hq
  have hshift := hs.tsum_eq_zero_add
  have hz : paperHalfPeriodLambertTerm q 0 = 0 := by simp [paperHalfPeriodLambertTerm]
  rw [hz, zero_add] at hshift
  have hf := ellipticFReal_sigma_series ht
  change ellipticFReal t = Real.pi^2 * (1/4 +
    2*(∑' n : ℕ, (sigma 1 (n+1) : ℝ)*(-q)^(n+1)) -
    8*(∑' n : ℕ, (sigma 1 (n+1) : ℝ)*((-q)^2)^(n+1))) at hf
  rw [neg_sq, sigma_succ_series_eq_linearLambert hn,
    sigma_succ_series_eq_linearLambert hq2] at hf
  refine ⟨(summable_nat_add_iff 1).mpr hs, ?_⟩
  change ellipticFReal t = Real.pi^2/4 -
    2*Real.pi^2*(∑' n : ℕ, paperHalfPeriodLambertTerm q (n+1))
  rw [← hshift, he, hf]
  ring

/-- Definition-Lemma 9.1(3): the coefficient series is bounded by the
explicit squared-geometric series, including its closed rational value. -/
theorem halfPeriodPositiveCoefficient_series_bound {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (∑' n : ℕ, halfPeriodPositiveCoefficient (n+1)*x^(n+1)) ≤
      x*(1+x)/(1-x)^3 := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hn
  have hshift := hsq.summable.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add] at hshift
  have hs : Summable (fun n : ℕ => halfPeriodPositiveCoefficient (n+1)*x^(n+1)) :=
    (summable_nat_add_iff 1).mpr (halfPeriodPositiveCoefficient_series
      (by rwa [abs_of_nonneg hx0])).1
  have hs' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2*x^(n+1)) :=
    (summable_nat_add_iff 1).mpr hsq.summable
  calc
    _ ≤ ∑' n : ℕ, ((n+1 : ℕ) : ℝ)^2*x^(n+1) :=
      hs.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
        ((halfPeriodPositiveCoefficient_bounds (Nat.succ_pos n)).2.1.trans
          (halfPeriodPositiveCoefficient_bounds (Nat.succ_pos n)).2.2)
        (pow_nonneg hx0 _)) hs'
    _ = x*(1+x)/(1-x)^3 := hshift.symm.trans hsq.tsum_eq

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ellipticFReal_final_paper_lambert
#print axioms TwoAxisHelicoid.halfPeriodPositiveCoefficient_series_bound
