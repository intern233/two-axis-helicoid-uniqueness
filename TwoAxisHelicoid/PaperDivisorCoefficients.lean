import TwoAxisHelicoid.PaperFinalLambert
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The final paper's literal divisor coefficients

Definition-Lemma 9.1 defines `b_n` by a signed sum over positive divisors,
not by the implementation's sigma-function formula. This file proves their
equality, so all positivity bounds and the actual elliptic series apply to the
literal coefficient definition.
-/

namespace TwoAxisHelicoid
open ArithmeticFunction Finset

noncomputable def paperHalfPeriodCoefficient (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (-1 : ℝ)^(d*(n/d-1))*(d : ℝ)

private theorem divisor_real_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ℝ)) = (sigma 1 n : ℝ) := by
  rw [sigma_one_apply, Nat.cast_sum]

private theorem even_divisor_real_sum {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ (2*m).divisors with Even d, (d : ℝ)) = 2*(sigma 1 m : ℝ) := by
  have reindex : (∑ k ∈ m.divisors, ((2*k : ℕ) : ℝ)) =
      ∑ d ∈ (2*m).divisors with Even d, (d : ℝ) := by
    apply Finset.sum_bij (fun k _ => 2*k)
    · intro k hk
      have dvd := (Nat.mem_divisors.mp hk).1
      have dvd2 : 2*k ∣ 2*m := by
        obtain ⟨j, hj⟩ := dvd
        refine ⟨j, ?_⟩
        rw [hj]
        ring
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd2, by positivity⟩, ⟨k, by omega⟩⟩
    · intro a ha b hb he
      omega
    · intro d hd
      obtain ⟨hdv, k, hk⟩ := mem_filter.mp hd
      have hd : d = 2*k := by omega
      have dvd2 : 2*k ∣ 2*m := hd ▸ (Nat.mem_divisors.mp hdv).1
      have dvd : k ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp dvd2
      exact ⟨k, Nat.mem_divisors.mpr ⟨dvd, hm.ne'⟩, hd.symm⟩
    · intro k hk
      rfl
  rw [← reindex]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum, divisor_real_sum]

private theorem divisor_sign_at_odd {n : ℕ} (hn : Odd n) {d : ℕ}
    (hd : d ∈ n.divisors) : (-1 : ℝ)^(d*(n/d-1))*(d : ℝ) = (d : ℝ) := by
  have parts : Odd d ∧ Odd (n/d) := by
    apply Nat.odd_mul.mp
    rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  have ep : Even (n/d-1) := by
    obtain ⟨k, hk⟩ := parts.2
    exact ⟨k, by omega⟩
  rw [(ep.mul_left d).neg_one_pow, one_mul]

private theorem divisor_sign_at_even {n : ℕ} (hn : 0 < n) (he : Even n) {d : ℕ}
    (hd : d ∈ n.divisors) :
    (-1 : ℝ)^(d*(n/d-1))*(d : ℝ) = if Even d then (d : ℝ) else -(d : ℝ) := by
  by_cases ed : Even d
  · rw [ite_eq_left ed, (ed.mul_right (n/d-1)).neg_one_pow, one_mul]
  · have od : Odd d := Nat.not_even_iff_odd.mp ed
    have en : Even (n/d) := by
      have hp : Even (d*(n/d)) := by
        rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
      exact (Nat.even_mul.mp hp).resolve_left ed
    have qp : 0 < n/d := Nat.div_pos
      (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)
    have op : Odd (n/d-1) := by
      obtain ⟨k, hk⟩ := en
      refine ⟨k-1, ?_⟩
      omega
    rw [ite_eq_right ed, (od.mul op).neg_one_pow, neg_one_mul]

/-- The literal divisor sum equals the implementation's coefficient for every
natural index, including the zero-th term. -/
theorem paperHalfPeriodCoefficient_eq (n : ℕ) :
    paperHalfPeriodCoefficient n = halfPeriodPositiveCoefficient n := by
  by_cases hn : n = 0
  · subst n
    simp [paperHalfPeriodCoefficient, halfPeriodPositiveCoefficient]
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  by_cases he : Even n
  · have hn2 : n = 2*(n/2) := by obtain ⟨k, hk⟩ := he; omega
    have hm : 0 < n/2 := by omega
    have sev : (∑ d ∈ n.divisors with Even d, (d : ℝ)) = 2*(sigma 1 (n/2) : ℝ) := by
      nth_rewrite 1 [hn2]
      exact even_divisor_real_sum hm
    have algebra : (∑ d ∈ n.divisors, if Even d then (d : ℝ) else -(d : ℝ)) =
        2*(∑ d ∈ n.divisors with Even d, (d : ℝ)) - ∑ d ∈ n.divisors, (d : ℝ) := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases e : Even d <;> simp [e]
      ring
    calc
      paperHalfPeriodCoefficient n =
          ∑ d ∈ n.divisors, if Even d then (d : ℝ) else -(d : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact divisor_sign_at_even hp he hd
      _ = _ := by
        rw [algebra, sev, divisor_real_sum, halfPeriodPositiveCoefficient, ite_eq_left he]
        ring
  · have ho := Nat.not_even_iff_odd.mp he
    calc
      paperHalfPeriodCoefficient n = ∑ d ∈ n.divisors, (d : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact divisor_sign_at_odd ho hd
      _ = halfPeriodPositiveCoefficient n := by
        rw [divisor_real_sum, halfPeriodPositiveCoefficient_odd ho]

/-- Definition-Lemma 9.1(1), for the literal signed-divisor definition. -/
theorem paperHalfPeriodCoefficient_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ paperHalfPeriodCoefficient n ∧
      paperHalfPeriodCoefficient n ≤ (∑ d ∈ n.divisors, (d : ℝ)) ∧
      (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ)^2 := by
  rw [paperHalfPeriodCoefficient_eq, divisor_real_sum]
  exact halfPeriodPositiveCoefficient_bounds hn

/-- The second equality of Definition-Lemma 9.1(2) uses exactly its stated
finite divisor sum, not a coefficient merely assigned the same name. -/
theorem ellipticFReal_final_paper_divisor_series {t : ℝ} (ht : 0 < t) :
    ellipticFReal t = Real.pi^2/4 - 2*Real.pi^2*
      (∑' n : ℕ, paperHalfPeriodCoefficient (n+1)*(Real.exp (-Real.pi*t))^(n+1)) := by
  simp only [paperHalfPeriodCoefficient_eq]
  exact ellipticFReal_positive_coefficient_series ht

/-- Both series in Definition-Lemma 9.1(2) converge absolutely.  The first
uses its literal alternating denominator; the second uses its literal divisor
sum coefficient. -/
theorem final_paper_half_period_series_absolutely_summable {t : ℝ} (ht : 0 < t) :
    let q := Real.exp (-Real.pi*t)
    Summable (fun n : ℕ => |paperHalfPeriodLambertTerm q (n+1)|) ∧
      Summable (fun n : ℕ => |paperHalfPeriodCoefficient (n+1)*q^(n+1)|) := by
  let q := Real.exp (-Real.pi*t)
  have hq : |q| < 1 := by
    dsimp [q]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ht
  have hs : Summable (fun n : ℕ => halfPeriodPositiveCoefficient (n+1)*q^(n+1)) :=
    (summable_nat_add_iff 1).mpr (halfPeriodPositiveCoefficient_series hq).1
  constructor
  · simpa only [Real.norm_eq_abs] using (ellipticFReal_final_paper_lambert ht).1.norm
  · simpa only [Real.norm_eq_abs, paperHalfPeriodCoefficient_eq] using hs.norm

theorem paperHalfPeriodCoefficient_series_bound {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (∑' n : ℕ, paperHalfPeriodCoefficient (n+1)*x^(n+1)) ≤ x*(1+x)/(1-x)^3 := by
  simp only [paperHalfPeriodCoefficient_eq]
  exact halfPeriodPositiveCoefficient_series_bound hx0 hx

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paperHalfPeriodCoefficient_eq
#print axioms TwoAxisHelicoid.ellipticFReal_final_paper_divisor_series
