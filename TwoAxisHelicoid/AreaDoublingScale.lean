import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# CM II Corollary 3.5, the doubling iteration

The elementary part of CM II Corollary 3.5: a nondecreasing positive area function with
polynomial growth `A(r) ≤ C r⁵` (from CM II Lemma 3.1) and `A(R₀) ≥ R₀²` has a scale
`R₀ ≤ R ≤ R₂ / (2β)` with bounded doubling at two scales,

  `A(4R) ≤ 2 · 4¹⁰ · A(R)`   and   `A(4βR) ≤ 2 (4β)¹⁰ A(R)`,

where `β = 4^q` and `R₂` depends only on `C`, `β` and `R₀` (`area_doubling_scale`).

The proof is the pigeonhole over geometric chains of (3.7)–(3.9), done with products instead of
`m`-th roots: if every ratio along a chain exceeds `c`, the end ratio exceeds `c^m`
(`chain_ratio_lower`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set

/-- If every step of a geometric chain grows by more than `c`, the chain grows by more than
`c ^ m`. -/
theorem chain_ratio_lower {A : ℝ → ℝ} {c x₀ K : ℝ} (hc : 0 < c)
    {m : ℕ} (step : ∀ n : ℕ, n < m → c * A (K ^ n * x₀) < A (K ^ (n+1) * x₀)) :
    c ^ m * A x₀ ≤ A (K ^ m * x₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun n hn => step n (Nat.lt_succ_of_lt hn))
    have h2 := step m (Nat.lt_succ_self m)
    calc c ^ (m+1) * A x₀ = c * (c ^ m * A x₀) := by ring
      _ ≤ c * A (K ^ m * x₀) := mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ A (K ^ (m+1) * x₀) := h2.le

/-- The strict form of `chain_ratio_lower` for a chain of positive length. -/
theorem chain_ratio_lower_strict {A : ℝ → ℝ} {c x₀ K : ℝ} (hc : 0 < c) {m : ℕ}
    (step : ∀ n : ℕ, n < m + 1 → c * A (K ^ n * x₀) < A (K ^ (n+1) * x₀)) :
    c ^ (m+1) * A x₀ < A (K ^ (m+1) * x₀) := by
  have h1 := chain_ratio_lower (A := A) (x₀ := x₀) (K := K) hc (m := m)
    (fun n hn => step n (Nat.lt_succ_of_lt hn))
  have h2 := step m (Nat.lt_succ_self m)
  calc c ^ (m+1) * A x₀ = c * (c ^ m * A x₀) := by ring
    _ ≤ c * A (K ^ m * x₀) := mul_le_mul_of_nonneg_left h1 hc.le
    _ < A (K ^ (m+1) * x₀) := h2

/-- **The doubling scale of CM II Corollary 3.5.** -/
theorem area_doubling_scale {C R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧ ∀ A : ℝ → ℝ, MonotoneOn A (Icc R₀ R₂) →
      (∀ r ∈ Icc R₀ R₂, 0 < A r) → R₀ ^ 2 ≤ A R₀ → (∀ r ∈ Icc R₀ R₂, A r ≤ C * r ^ 5) →
      ∃ R ∈ Icc R₀ (R₂ / (2 * 4 ^ q)), 4 * 4 ^ q * R ≤ R₂ ∧
        A (4 * R) ≤ 2 * 4 ^ 10 * A R ∧ A (4 * 4 ^ q * R) ≤ 2 * (4 * 4 ^ q) ^ 10 * A R := by
  set β : ℝ := 4 ^ q with hβ
  set K : ℝ := 4 * β with hK
  have β1 : 1 ≤ β := one_le_pow₀ (by norm_num)
  have K4 : 4 ≤ K := by rw [hK]; linarith
  have K1 : 1 ≤ K := by linarith
  have Kpos : 0 < K := by linarith
  -- choose `m ≥ 1` with `2^m > C R₀³`
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (C * R₀ ^ 3) (by norm_num : (1:ℝ) < 2)
  set m : ℕ := m₀ + 1 with hmdef
  have hm : C * R₀ ^ 3 < 2 ^ m := hm₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have m1 : 1 ≤ m := by omega
  set R₂ : ℝ := 2 * K ^ (2*m) * R₀ with hR₂
  have powK (n : ℕ) : 1 ≤ K ^ n := one_le_pow₀ K1
  have R₂ge : R₀ ≤ R₂ := by
    rw [hR₂]
    have := powK (2*m)
    nlinarith
  refine ⟨R₂, R₂ge, ?_⟩
  intro A mono pos lower growth
  have R0pos : 0 < R₀ := by linarith
  -- points of the coarse chain lie in the range
  have coarse (n : ℕ) (hn : n ≤ m) : K ^ (2*n) * R₀ ∈ Icc R₀ R₂ := by
    constructor
    · have := powK (2*n); nlinarith
    · rw [hR₂]
      have h1 : K ^ (2*n) ≤ K ^ (2*m) := pow_le_pow_right₀ K1 (by omega)
      have := powK (2*m)
      nlinarith
  -- the coarse chain has a step with ratio at most `2 K^10`
  have coarseStep : ∃ n : ℕ, n < m ∧
      A ((K ^ 2) ^ (n+1) * R₀) ≤ 2 * K ^ 10 * A ((K ^ 2) ^ n * R₀) := by
    by_contra hnot
    have hnot' : ∀ n : ℕ, n < m →
        2 * K ^ 10 * A ((K ^ 2) ^ n * R₀) < A ((K ^ 2) ^ (n+1) * R₀) :=
      fun n hn => lt_of_not_ge (fun h => hnot ⟨n, hn, h⟩)
    have chain := chain_ratio_lower (A := A) (c := 2 * K ^ 10) (x₀ := R₀) (K := K ^ 2)
      (by positivity) (m := m) (fun n hn => hnot' n hn)
    have top := growth ((K ^ 2) ^ m * R₀) (by rw [← pow_mul]; exact coarse m le_rfl)
    -- `2^m K^{10m} R₀² ≤ A(K^{2m} R₀) ≤ C K^{10m} R₀⁵ < 2^m K^{10m} R₀²`
    have e1 : (2 * K ^ 10) ^ m * A R₀ ≥ 2 ^ m * K ^ (10*m) * R₀ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 10 m]
      exact mul_le_mul_of_nonneg_left lower (by positivity)
    have e2 : C * ((K ^ 2) ^ m * R₀) ^ 5 = C * R₀ ^ 3 * (K ^ (10*m) * R₀ ^ 2) := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      ring_nf
    have hKm : 0 < K ^ (10*m) * R₀ ^ 2 := by positivity
    have strict : C * R₀ ^ 3 * (K ^ (10*m) * R₀ ^ 2) < 2 ^ m * (K ^ (10*m) * R₀ ^ 2) :=
      mul_lt_mul_of_pos_right hm hKm
    nlinarith
  obtain ⟨n, hn, hratio⟩ := coarseStep
  set R₁ : ℝ := (K ^ 2) ^ n * R₀ with hR₁
  have R₁range : R₁ ∈ Icc R₀ R₂ := by rw [hR₁, ← pow_mul]; exact coarse n hn.le
  have R₁top : K ^ 2 * R₁ ∈ Icc R₀ R₂ := by
    have : K ^ 2 * R₁ = K ^ (2*(n+1)) * R₀ := by rw [hR₁, pow_mul]; ring
    rw [this]
    exact coarse (n+1) hn
  have hratio' : A (K ^ 2 * R₁) ≤ 2 * K ^ 10 * A R₁ := by
    have : (K ^ 2) ^ (n+1) * R₀ = K ^ 2 * R₁ := by rw [hR₁]; ring
    rwa [this] at hratio
  have R₁pos : 0 < R₁ := lt_of_lt_of_le R0pos R₁range.1
  -- the fine chain `4^j R₁`, `0 ≤ j ≤ q+1`, stays below `K R₁ ≤ K² R₁`
  have fine (j : ℕ) (hj : j ≤ q+1) : 4 ^ j * R₁ ∈ Icc R₀ R₂ := by
    constructor
    · have : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      nlinarith [R₁range.1]
    · refine le_trans ?_ R₁top.2
      have h4 : (4:ℝ) ^ j ≤ 4 ^ (q+1) := pow_le_pow_right₀ (by norm_num) hj
      have hKq : (4:ℝ) ^ (q+1) = K := by rw [hK, hβ, pow_succ]; ring
      have hK2 : K ≤ K ^ 2 := by nlinarith
      nlinarith
  have hKq : (4:ℝ) ^ (q+1) = K := by rw [hK, hβ, pow_succ]; ring
  have fineStep : ∃ j : ℕ, j < q+1 ∧ A (4 ^ (j+1) * R₁) ≤ 2 * 4 ^ 10 * A (4 ^ j * R₁) := by
    by_contra hnot
    have hnot' : ∀ j : ℕ, j < q+1 →
        2 * 4 ^ 10 * A (4 ^ j * R₁) < A (4 ^ (j+1) * R₁) :=
      fun j hj => lt_of_not_ge (fun h => hnot ⟨j, hj, h⟩)
    have chain := chain_ratio_lower_strict (A := A) (c := 2 * 4 ^ 10) (x₀ := R₁) (K := 4)
      (by positivity) (m := q) (fun j hj => hnot' j hj)
    rw [hKq] at chain
    have hKR1 : K * R₁ ∈ Icc R₀ R₂ := by
      refine ⟨by nlinarith [R₁range.1], ?_⟩
      rw [← hKq]
      exact (fine (q+1) le_rfl).2
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have hle : K * R₁ ≤ K ^ 2 * R₁ := mul_le_mul_of_nonneg_right hK2 R₁pos.le
    have hmono : A (K * R₁) ≤ A (K ^ 2 * R₁) := mono hKR1 R₁top hle
    have epow : (2 * 4 ^ 10 : ℝ) ^ (q+1) = 2 ^ (q+1) * K ^ 10 := by
      rw [← hKq, mul_pow, ← pow_mul, ← pow_mul, mul_comm 10 (q+1)]
    have h2 : (2:ℝ) ≤ 2 ^ (q+1) := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow : 2 * K ^ 10 ≤ (2 * 4 ^ 10 : ℝ) ^ (q+1) := by
      rw [epow]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have AR1 := pos R₁ R₁range
    have := mul_le_mul_of_nonneg_right hpow AR1.le
    linarith
  obtain ⟨j, hj, hfine⟩ := fineStep
  have hpoint : 4 * 4 ^ q * (4 ^ j * R₁) ≤ K ^ 2 * R₁ := by
    have h4 : (4:ℝ) ^ j ≤ 4 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 4 * 4 ^ q * (4 ^ j * R₁) = K * (4 ^ j * R₁) := by rw [hK, hβ]
    rw [this]
    have hKq : (4:ℝ) ^ q ≤ K := by rw [hK, hβ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := q)]
    have : K * (4 ^ j * R₁) ≤ K * (K * R₁) := by
      apply mul_le_mul_of_nonneg_left _ Kpos.le
      exact mul_le_mul_of_nonneg_right (h4.trans hKq) R₁pos.le
    nlinarith
  have hmem : 4 * 4 ^ q * (4 ^ j * R₁) ∈ Icc R₀ R₂ := by
    constructor
    · have : (1:ℝ) ≤ 4 * 4 ^ q * 4 ^ j := by
        have a := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := q)
        have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j)
        nlinarith
      nlinarith [R₁range.1]
    · exact hpoint.trans R₁top.2
  refine ⟨4 ^ j * R₁, ⟨(fine j hj.le).1, ?_⟩, hmem.2, ?_, ?_⟩
  · -- the range bound `4^j R₁ ≤ R₂ / (2β)`
    rw [le_div_iff₀ (by positivity), hR₂]
    have h4 : (4:ℝ) ^ j ≤ β := by rw [hβ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hn' : K ^ (2*n) ≤ K ^ (2*m - 2) := pow_le_pow_right₀ K1 (by omega)
    have split : K ^ (2*m) = K ^ (2*m - 2) * K ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hR₁' : R₁ = K ^ (2*n) * R₀ := by rw [hR₁, ← pow_mul]
    rw [hR₁', split]
    have hβK : 2 * β * β ≤ 2 * K ^ 2 := by rw [hK]; nlinarith
    have hpos1 : 0 ≤ K ^ (2*n) * R₀ := by positivity
    calc 4 ^ j * (K ^ (2*n) * R₀) * (2 * β) ≤ β * (K ^ (2*n) * R₀) * (2 * β) := by
          gcongr
      _ = (2 * β * β) * K ^ (2*n) * R₀ := by ring
      _ ≤ (2 * K ^ 2) * K ^ (2*m - 2) * R₀ := by
          apply mul_le_mul_of_nonneg_right _ R0pos.le
          exact mul_le_mul hβK hn' (by positivity) (by positivity)
      _ = 2 * (K ^ (2*m - 2) * K ^ 2) * R₀ := by ring
  · have : 4 * (4 ^ j * R₁) = 4 ^ (j+1) * R₁ := by ring
    rw [this]
    exact hfine
  · -- `A(4β · 4^j R₁) ≤ A(K² R₁) ≤ 2 K^10 A(R₁) ≤ 2 K^10 A(4^j R₁)`
    have step1 : A (4 * 4 ^ q * (4 ^ j * R₁)) ≤ A (K ^ 2 * R₁) := mono hmem R₁top hpoint
    have step2 : A R₁ ≤ A (4 ^ j * R₁) := by
      apply mono R₁range (fine j hj.le)
      have : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hK10 : 2 * K ^ 10 = 2 * (4 * 4 ^ q) ^ 10 := by rw [hK, hβ]
    calc A (4 * 4 ^ q * (4 ^ j * R₁)) ≤ A (K ^ 2 * R₁) := step1
      _ ≤ 2 * K ^ 10 * A R₁ := hratio'
      _ ≤ 2 * K ^ 10 * A (4 ^ j * R₁) := mul_le_mul_of_nonneg_left step2 (by positivity)
      _ = 2 * (4 * 4 ^ q) ^ 10 * A (4 ^ j * R₁) := by rw [hK10]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.area_doubling_scale
