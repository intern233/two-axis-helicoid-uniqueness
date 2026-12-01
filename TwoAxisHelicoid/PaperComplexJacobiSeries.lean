import TwoAxisHelicoid.JacobiRealSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The final manuscript's complex bilateral Jacobi sum

Definition-Proposition 10.1 uses every nonzero complex argument off the
multiplicative lattice, not only real arguments in the integration annulus.
The literal bilateral sum is absolutely convergent, equals the already used
paired Jacobi expression, and is invariant under inversion.
-/

namespace TwoAxisHelicoid
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 800000

noncomputable def paperComplexFraction (x : ℂ) : ℂ := x/(1-x)^2

noncomputable def paperComplexJacobiSum (q x : ℂ) : ℂ :=
  ∑' n : ℤ, paperComplexFraction (q^n*x)

attribute [local irreducible] paperComplexFraction paperComplexJacobiSum jacobiSecondE

theorem paperComplexFraction_inv {x : ℂ} (hx : x≠0) :
    paperComplexFraction x⁻¹=paperComplexFraction x := by
  by_cases h1 : x=1
  · simp [h1,paperComplexFraction]
  · unfold paperComplexFraction
    field_simp
    ring

private theorem paperComplexFraction_norm_le {x : ℂ} (hx : ‖x‖≤1/2) :
    ‖paperComplexFraction x‖≤4*‖x‖ := by
  have lower : (1/2:ℝ)≤‖1-x‖ := by
    have h := norm_sub_norm_le (1:ℂ) x
    norm_num at h
    linarith
  rw [paperComplexFraction,norm_div,norm_pow]
  calc
    ‖x‖/‖1-x‖^2 ≤ ‖x‖/(1/2:ℝ)^2 := by
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) lower 2)
    _ = 4*‖x‖ := by ring

/-- Finite exceptional factors do not obstruct convergence. No annulus
restriction on the complex argument is used. -/
theorem paperComplexFraction_geometric_summable {q : ℂ} (hq : ‖q‖<1) (x : ℂ) :
    Summable (fun n : ℕ => paperComplexFraction (q^n*x)) := by
  have small : Tendsto (fun n : ℕ => ‖q‖^n*‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖x‖
  have bound : ∀ᶠ n : ℕ in atTop, ‖q^n*x‖≤1/2 := by
    filter_upwards [small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
    simpa only [norm_mul,norm_pow] using hn.le
  apply Summable.of_norm_bounded_eventually_nat
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖x‖).mul_left 4)
  filter_upwards [bound] with n hn
  simpa only [norm_mul,norm_pow] using paperComplexFraction_norm_le hn

theorem paperComplexFraction_geometric_succ_summable {q : ℂ} (hq : ‖q‖<1) (x : ℂ) :
    Summable (fun n : ℕ => paperComplexFraction (q^(n+1)*x)) :=
  (paperComplexFraction_geometric_summable hq x).comp_injective (fun _ _ h => by omega)

private theorem integer_succ_power (q : ℂ) (n : ℕ) :
    q^((n:ℤ)+1)=q^(n+1) := by
  rw [show ((n:ℤ)+1)=((n+1:ℕ):ℤ) by omega,zpow_natCast]

private theorem negative_fraction {q x : ℂ} (hq : q≠0) (hx : x≠0) (n : ℕ) :
    paperComplexFraction (q^(-(n+1:ℤ))*x)=paperComplexFraction (q^(n+1)*x⁻¹) := by
  have he : q^(-(n+1:ℤ))*x=(q^(n+1)*x⁻¹)⁻¹ := by
    rw [zpow_neg,mul_inv_rev,inv_inv,integer_succ_power]
    ring
  rw [he,paperComplexFraction_inv (mul_ne_zero (pow_ne_zero _ hq) (inv_ne_zero hx))]

theorem paperComplexJacobiSum_summable {q x : ℂ} (hq : ‖q‖<1)
    (hq0 : q≠0) (hx : x≠0) :
    Summable (fun n : ℤ => paperComplexFraction (q^n*x)) := by
  apply Summable.of_add_one_of_neg_add_one
  · simpa only [integer_succ_power] using
      paperComplexFraction_geometric_succ_summable hq x
  · simpa only [negative_fraction hq0 hx] using
      paperComplexFraction_geometric_succ_summable hq x⁻¹

theorem paperComplexJacobiSum_absolutely_summable {q x : ℂ} (hq : ‖q‖<1)
    (hq0 : q≠0) (hx : x≠0) :
    Summable (fun n : ℤ => ‖paperComplexFraction (q^n*x)‖) :=
  (paperComplexJacobiSum_summable hq hq0 hx).norm

/-- The exact positive/negative pairing of the literal integer-index sum. -/
theorem paperComplexJacobiSum_eq_pair {q x : ℂ} (hq : ‖q‖<1)
    (hq0 : q≠0) (hx : x≠0) :
    paperComplexJacobiSum q x=paperComplexFraction x+
      ∑' n : ℕ, (paperComplexFraction (q^(n+1)*x)+paperComplexFraction (q^(n+1)/x)) := by
  have hp : Summable (fun n : ℕ => paperComplexFraction (q^((n:ℤ)+1)*x)) := by
    simpa only [integer_succ_power] using
      paperComplexFraction_geometric_succ_summable hq x
  have hn : Summable (fun n : ℕ => paperComplexFraction (q^(-((n:ℤ)+1))*x)) := by
    simpa only [negative_fraction hq0 hx] using
      paperComplexFraction_geometric_succ_summable hq x⁻¹
  have eqn := tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ => paperComplexFraction (q^n*x)) hp hn
  rw [paperComplexJacobiSum,eqn]
  simp only [zpow_zero,one_mul,negative_fraction hq0 hx,integer_succ_power,div_eq_mul_inv]
  rw [(paperComplexFraction_geometric_succ_summable hq x).tsum_add
    (paperComplexFraction_geometric_succ_summable hq x⁻¹)]
  ring

theorem paperComplexJacobiSum_eq_jacobiSecondE {q x : ℂ} (hq : ‖q‖<1)
    (hq0 : q≠0) (hx : x≠0) : paperComplexJacobiSum q x=jacobiSecondE q x := by
  rw [paperComplexJacobiSum_eq_pair hq hq0 hx,
    (paperComplexFraction_geometric_succ_summable hq x).tsum_add
      (by simpa only [div_eq_mul_inv] using
        paperComplexFraction_geometric_succ_summable hq x⁻¹)]
  simp only [paperComplexFraction,jacobiSecondE,jacobiSecondSum,div_eq_mul_inv]
  ring

theorem paperComplexJacobiSum_inv {q x : ℂ} (hq : ‖q‖<1)
    (hq0 : q≠0) (hx : x≠0) : paperComplexJacobiSum q x⁻¹=paperComplexJacobiSum q x := by
  rw [paperComplexJacobiSum_eq_jacobiSecondE hq hq0 (inv_ne_zero hx),
    paperComplexJacobiSum_eq_jacobiSecondE hq hq0 hx]
  have hfrac := paperComplexFraction_inv hx
  simp only [paperComplexFraction] at hfrac
  simp only [jacobiSecondE]
  rw [hfrac,inv_inv]
  ring

theorem paperComplexJacobiSum_real {q x : ℝ} (hq : |q|<1)
    (hq0 : q≠0) (hx : x≠0) :
    paperComplexJacobiSum (q:ℂ) (x:ℂ)=(jacobiRealE q x:ℂ) := by
  rw [paperComplexJacobiSum_eq_jacobiSecondE (by simpa using hq)
    (Complex.ofReal_ne_zero.mpr hq0) (Complex.ofReal_ne_zero.mpr hx),jacobiSecondE_ofReal]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paperComplexJacobiSum_absolutely_summable
#print axioms TwoAxisHelicoid.paperComplexJacobiSum_eq_pair
#print axioms TwoAxisHelicoid.paperComplexJacobiSum_inv
#print axioms TwoAxisHelicoid.paperComplexJacobiSum_real
