import TwoAxisHelicoid.PaperJacobiProductConvergence
import TwoAxisHelicoid.PaperDualParameters
import TwoAxisHelicoid.PaperMultiplicativeLattice

/-! All parameter-independent product assertions in the final paper's
Definition-Proposition 10.9, including strict real normalization positivity. -/

namespace TwoAxisHelicoid
open Complex Set
set_option maxHeartbeats 800000

theorem paper_proposition_10_9_normalization {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) :
    (∃ p0 : ℝ, 0<p0 ∧ jacobiFactorProduct (jacobiNome (1/t)) 1=(p0:ℂ)) ∧
    (∃ pr : ℝ, 0<pr ∧
      jacobiPairProduct (jacobiNome (1/t)) (dualProductR t a)=(pr:ℂ)) ∧
    ∃ c0 : ℝ, 0<c0 ∧
      jacobiNormalization (jacobiNome (1/t)) (dualProductR t a)=(c0:ℂ) := by
  let q : ℝ := -Real.exp (-Real.pi/t)
  let r : ℝ := dualProductR t a
  have hQ : jacobiNome (1/t)=(q:ℂ) := by
    rw [jacobiNome_eq_neg_exp,show -Real.pi*(1/t) = -Real.pi/t by ring]
    simp only [q,Complex.ofReal_neg]
  have hq : |q|<1 := by
    have h := jacobiNome_norm_lt_one (one_div_pos.mpr ht)
    rw [hQ] at h
    simpa only [Complex.norm_real,Real.norm_eq_abs] using h
  have bounds := jacobi_vertical_region ht ha.1 ha.2
  rw [jacobiExp_imaginary_quotient,hQ] at bounds
  have hp : |q| * |r|<1 := by
    simpa only [r,dualProductR,Complex.norm_real,Real.norm_eq_abs] using bounds.2.1
  have hm : |q| * |r⁻¹|<1 := by
    simpa only [r,dualProductR,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_inv]
      using bounds.2.2
  have hr : r<1 := (paper_proposition_10_1_parameters ht ha).2.2.2.1
  rw [hQ]
  exact paper_jacobi_real_normalization_positive hq hr hp hm

theorem paper_proposition_10_9_products {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℕ => ‖jacobiNome (1/t)^(n+1)‖) ∧
    HasProdLocallyUniformlyOn
      (fun n : ℕ => fun x : ℂ =>
        (1-jacobiNome (1/t)^(n+1)*x)*(1-jacobiNome (1/t)^(n+1)/x))
      (jacobiPairProduct (jacobiNome (1/t))) {x : ℂ | x≠0} ∧
    ∀ x : ℂ, x≠0 →
      Summable (fun n : ℕ =>
        ‖(1-jacobiNome (1/t)^(n+1)*x)*(1-jacobiNome (1/t)^(n+1)/x)-1‖) ∧
      AnalyticAt ℂ (jacobiPairProduct (jacobiNome (1/t))) x ∧
      jacobiPairProduct (jacobiNome (1/t)) x⁻¹=
        jacobiPairProduct (jacobiNome (1/t)) x := by
  have hq := jacobiNome_norm_lt_one (one_div_pos.mpr ht)
  refine ⟨?_,paper_jacobi_pair_product_locally_uniform hq,?_⟩
  · simpa only [mul_one] using jacobi_factor_norm_summable hq 1
  · intro x hx
    exact ⟨paper_jacobi_pair_product_absolutely_convergent hq hx,
      jacobiPairProduct_analyticAt hq hx,jacobiPairProduct_inv _ x⟩

/-- The original differential, literal comparison factor, nonvanishing
denominators and full unrestricted factorization in a single statement. -/
theorem paper_proposition_10_9_global {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) {w : ℂ}
    (hw : w∉(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice) :
    jacobiExp w≠1 ∧ jacobiPairProduct (jacobiNome (1/t)) (jacobiExp w)≠0 ∧
    I*t*thetaA t a ((I*t)*w)=
      (I*(Real.pi:ℂ)^2/((t:ℂ)*(paperDualBeta t a:ℂ)))*
        ((jacobiExp w)^2/(1-jacobiExp w)^2)*
        Complex.exp (2*(dualProductKappa t a:ℂ)*jacobiExp w/(1-jacobiExp w))*
        jacobiProductError (jacobiNome (1/t)) (dualProductR t a)
          (dualProductKappa t a) (jacobiExp w) := by
  have regular := paper_jacobi_product_regular (one_div_pos.mpr ht) hw
  refine ⟨regular.1,regular.2,?_⟩
  rw [paper_proposition_10_9_factorization ht ha hw,
    paperComparisonFunction_literal ht a regular.1]
  rw [paperDualBeta,paper_dual_beta_eq ht a]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_proposition_10_9_normalization
#print axioms TwoAxisHelicoid.paper_proposition_10_9_products
#print axioms TwoAxisHelicoid.paper_proposition_10_9_global
