import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology

/-- A conically descending chain whose successive steps are at least
a positive curvature scale cannot accumulate in a compact part of a
proper surface with continuous curvature. This is the final elementary
contradiction used after a geometric descent construction. -/
theorem proper_curvature_conical_descent_impossible {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {X : M → E} (proper : IsProperMap X) {κ : M → ℝ} (continuous : Continuous κ)
    (p : ℕ → M) (h : ℕ → ℝ) {δ c : ℝ} (dp : 0<δ) (cp : 0<c)
    (above : ∀ n, 0≤h n)
    (descent : ∀ n, δ*dist (X (p (n+1))) (X (p n)) ≤ h n-h (n+1))
    (scale : ∀ n, c≤κ (p n)*dist (X (p (n+1))) (X (p n))) : False := by
  have travel (n : ℕ) : δ*dist (X (p n)) (X (p 0)) ≤ h 0-h n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have tri := dist_triangle (X (p (n+1))) (X (p n)) (X (p 0))
      have bound := mul_le_mul_of_nonneg_left tri dp.le
      have step := descent n
      nlinarith
  let K := X ⁻¹' closedBall (X (p 0)) (h 0/δ)
  have compact : IsCompact K := proper.isCompact_preimage (isCompact_closedBall _ _)
  have inside (n : ℕ) : p n∈K := by
    apply mem_closedBall.mpr
    apply (le_div_iff₀ dp).mpr
    have t := travel n
    nlinarith [above n]
  obtain ⟨C, bound⟩ := compact.bddAbove_image continuous.continuousOn
  let B := max C 1
  have positive : 0<B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have upper (n : ℕ) : κ (p n)≤B := (bound ⟨p n, inside n, rfl⟩).trans (le_max_left _ _)
  have step (n : ℕ) : δ*c/B ≤ h n-h (n+1) := by
    have cb : c≤B*dist (X (p (n+1))) (X (p n)) :=
      (scale n).trans (mul_le_mul_of_nonneg_right (upper n) dist_nonneg)
    have low : c/B≤dist (X (p (n+1))) (X (p n)) :=
      (div_le_iff₀ positive).mpr (by simpa only [mul_comm] using cb)
    have h := (mul_le_mul_of_nonneg_left low dp.le).trans (descent n)
    simpa only [mul_div_assoc] using h
  have cumulative (n : ℕ) : (n:ℝ)*(δ*c/B)≤h 0-h n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have st := step n
      nlinarith
  have increment : 0<δ*c/B := div_pos (mul_pos dp cp) positive
  obtain ⟨n, large⟩ := exists_nat_gt (h 0/(δ*c/B))
  have growth : h 0<(n:ℝ)*(δ*c/B) := (div_lt_iff₀ increment).mp large
  have finite := cumulative n
  linarith [above n]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.proper_curvature_conical_descent_impossible
