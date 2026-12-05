import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
/-- The available angular width of N steps of logarithmic size N/5
is quadratic in N, whereas both threshold costs have linear exponents. -/
theorem for_any_two_universal_growth_factors_a_linear_log_radius_absorbs_all_iterated_disk_costs_and_keeps_actual_height_below_the_five_eighths_physical_power {A C:ℝ}(a1:1≤A)(c1:1≤C):
    ∃L:ℝ,1≤L ∧ ∀N:ℕ,∀u:ℝ,L*N≤u →
      (N:ℝ)≤u ∧ A^N*(C^N*Real.exp (u/2))≤Real.exp (u-(N:ℝ)) ∧
      C^N*Real.exp (u/2)≤Real.exp (5*u/8):=by
  let L:=8*(1+Real.log A+Real.log C)
  have la:=Real.log_nonneg a1
  have lc:=Real.log_nonneg c1
  have lp:1≤L:=by dsimp only [L];linarith
  refine ⟨L,lp,?_⟩
  intro N u low
  have n0:0≤(N:ℝ):=Nat.cast_nonneg _
  have na:=mul_nonneg n0 la
  have nc:=mul_nonneg n0 lc
  have l:8*((N:ℝ)+N*Real.log A+N*Real.log C)≤u:=by
    convert low using 1
    dsimp only [L];ring
  have power(x:ℝ)(xp:0<x):x^N=Real.exp ((N:ℝ)*Real.log x):=by rw [mul_comm,Real.exp_mul,Real.exp_log xp,Real.rpow_natCast]
  refine ⟨by linarith only [l,na,nc,n0],?_,?_⟩
  · rw [power A (zero_lt_one.trans_le a1),power C (zero_lt_one.trans_le c1),←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [l,na,nc,n0]
  · rw [power C (zero_lt_one.trans_le c1),←Real.exp_add,Real.exp_le_exp]
    linarith only [l,na,n0]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_any_two_universal_growth_factors_a_linear_log_radius_absorbs_all_iterated_disk_costs_and_keeps_actual_height_below_the_five_eighths_physical_power
