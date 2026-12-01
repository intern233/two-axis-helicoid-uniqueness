import TwoAxisHelicoid.JacobiRatioIdentity
import TwoAxisHelicoid.JacobiProductAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Algebra

/-! Literal Jacobi products: normal convergence on the punctured plane,
and positivity of the real normalization factors in Proposition 10.9. -/

namespace TwoAxisHelicoid
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 800000
attribute [local irreducible] jacobiFactorProduct jacobiPairProduct

theorem paper_jacobi_pair_product_literal {q : ℂ} (hq : ‖q‖<1) (x : ℂ) :
    jacobiPairProduct q x=∏' n : ℕ, (1-q^(n+1)*x)*(1-q^(n+1)/x) := by
  rw [jacobiPairProduct,jacobiFactorProduct,jacobiFactorProduct,
    ← (jacobiFactorProduct_multipliable hq x).tprod_mul
      (jacobiFactorProduct_multipliable hq x⁻¹)]
  simp only [div_eq_mul_inv]

theorem paper_jacobi_pair_product_absolutely_convergent {q x : ℂ} (hq : ‖q‖<1)
    (hx : x≠0) :
    Summable (fun n : ℕ => ‖(1-q^(n+1)*x)*(1-q^(n+1)/x)-1‖) := by
  have hq2 : ‖q*q‖<1 := by rw [norm_mul]; nlinarith [norm_nonneg q]
  have hs3 : Summable (fun n : ℕ => ‖(q*q)^(n+1)‖) := by
    simpa only [mul_one] using jacobi_factor_norm_summable hq2 1
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun n => ‖q^(n+1)*x‖+‖q^(n+1)*x⁻¹‖+‖(q*q)^(n+1)‖)
    (fun n => ?_)
    (((jacobi_factor_norm_summable hq x).add (jacobi_factor_norm_summable hq x⁻¹)).add hs3)
  have he : (1-q^(n+1)*x)*(1-q^(n+1)/x)-1=
      -(q^(n+1)*x)-(q^(n+1)*x⁻¹)+(q*q)^(n+1) := by
    rw [mul_pow]
    field_simp [hx]
    ring
  rw [he]
  have hh : ‖-(q^(n+1)*x)-(q^(n+1)*x⁻¹)‖≤‖q^(n+1)*x‖+‖q^(n+1)*x⁻¹‖ := by
    simpa only [norm_neg] using (norm_sub_le (-(q^(n+1)*x)) (q^(n+1)*x⁻¹))
  exact (norm_add_le _ _).trans (add_le_add hh le_rfl)

theorem paper_jacobi_pair_product_locally_uniform {q : ℂ} (hq : ‖q‖<1) :
    HasProdLocallyUniformlyOn
      (fun n : ℕ => fun x : ℂ => (1-q^(n+1)*x)*(1-q^(n+1)/x))
      (jacobiPairProduct q) {x : ℂ | x≠0} := by
  have full : HasProdLocallyUniformlyOn
      (fun n : ℕ => fun x : ℂ => 1-q^(n+1)*x) (jacobiFactorProduct q) univ := by
    have he : (fun x : ℂ => ∏' n : ℕ, (1-q^(n+1)*x))=jacobiFactorProduct q := by
      funext x
      rw [jacobiFactorProduct]
    rw [← he]
    exact (jacobiFactorProduct_locally_uniform hq).hasProdLocallyUniformlyOn
  have h1 := full.mono
    (subset_univ {x : ℂ | x≠0})
  have h2 := full.comp
    (fun x : ℂ => x⁻¹) (fun _ _ => mem_univ _)
    (continuousOn_id.inv₀ (fun _ h => h) : ContinuousOn (fun x : ℂ => x⁻¹) {x : ℂ | x≠0})
  have c1 : ContinuousOn (jacobiFactorProduct q) {x : ℂ | x≠0} :=
    (jacobiFactorProduct_differentiable hq).continuous.continuousOn
  have c2 : ContinuousOn (fun x : ℂ => jacobiFactorProduct q x⁻¹) {x : ℂ | x≠0} :=
    (jacobiFactorProduct_differentiable hq).continuous.comp_continuousOn
      (continuousOn_id.inv₀ (fun _ h => h))
  have hm := TendstoLocallyUniformlyOn.mul₀ h1 h2 c1 c2
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn]
  convert hm using 1
  · funext s x
    simp only [Finset.prod_mul_distrib,Pi.mul_apply,div_eq_mul_inv]
  · funext x
    simp only [Pi.mul_apply,Function.comp_def,jacobiPairProduct]

private theorem real_jacobi_multipliable {q : ℝ} (hq : |q|<1) (x : ℝ) :
    Multipliable (fun n : ℕ => 1-q^(n+1)*x) := by
  apply multipliable_one_sub_of_summable
  have hs := ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_right (|q| * |x|))
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow,pow_succ,mul_assoc] using hs

theorem paper_jacobi_real_product {q : ℝ} (hq : |q|<1) (x : ℝ) :
    jacobiFactorProduct (q:ℂ) (x:ℂ)=(∏' n : ℕ, (1-q^(n+1)*x):ℝ) := by
  have he := (real_jacobi_multipliable hq x).map_tprod Complex.ofRealHom Complex.continuous_ofReal
  simpa only [jacobiFactorProduct,Complex.ofRealHom_eq_coe,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow] using he.symm

theorem paper_jacobi_real_product_positive {q x : ℝ} (hq : |q|<1)
    (hx : |q| * |x|<1) :
    ∃ r : ℝ, 0<r ∧ jacobiFactorProduct (q:ℂ) (x:ℂ)=(r:ℂ) := by
  have factor (n : ℕ) : 0<1-q^(n+1)*x := by
    have hp : |q|^(n+1)≤|q| := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (abs_nonneg q) (pow_le_one₀ (abs_nonneg q) hq.le)
    have hh : |q^(n+1)*x|<1 := by
      rw [abs_mul,abs_pow]
      exact (mul_le_mul_of_nonneg_right hp (abs_nonneg x)).trans_lt hx
    linarith [le_abs_self (q^(n+1)*x)]
  have nonneg : (0:ℝ)≤∏' n : ℕ, (1-q^(n+1)*x) := tprod_nonneg (fun n => (factor n).le)
  have neq : (∏' n : ℕ, (1-q^(n+1)*x))≠0 := by
    intro hz
    have hn := jacobiFactorProduct_ne_zero_of_norm
      (q := (q:ℂ)) (x := (x:ℂ)) (by simpa using hq) (by simpa using hx)
    rw [paper_jacobi_real_product hq x,hz,Complex.ofReal_zero] at hn
    exact hn rfl
  exact ⟨_,lt_of_le_of_ne nonneg (Ne.symm neq),paper_jacobi_real_product hq x⟩

theorem paper_jacobi_real_normalization_positive {q r : ℝ} (hq : |q|<1)
    (hr : r<1) (hp : |q| * |r|<1) (hm : |q| * |r⁻¹|<1) :
    (∃ p : ℝ, 0<p ∧ jacobiFactorProduct (q:ℂ) 1=(p:ℂ)) ∧
    (∃ p : ℝ, 0<p ∧ jacobiPairProduct (q:ℂ) (r:ℂ)=(p:ℂ)) ∧
    ∃ c : ℝ, 0<c ∧ jacobiNormalization (q:ℂ) (r:ℂ)=(c:ℂ) := by
  obtain ⟨p0,p0pos,h0⟩ := paper_jacobi_real_product_positive hq
    (x := 1) (by simpa using hq)
  obtain ⟨p1,p1pos,h1⟩ := paper_jacobi_real_product_positive hq hp
  obtain ⟨p2,p2pos,h2⟩ := paper_jacobi_real_product_positive hq hm
  have h0' : jacobiFactorProduct (q:ℂ) 1=(p0:ℂ) := by
    simpa only [Complex.ofReal_one] using h0
  have hp12 : jacobiPairProduct (q:ℂ) (r:ℂ)=((p1*p2:ℝ):ℂ) := by
    rw [jacobiPairProduct,h1,← Complex.ofReal_inv,h2,Complex.ofReal_mul]
  refine ⟨⟨p0,p0pos,by simpa using h0⟩,⟨p1*p2,mul_pos p1pos p2pos,hp12⟩,
    p0^4/((1-r)^2*(p1*p2)^2),?_,?_⟩
  · exact div_pos (pow_pos p0pos 4)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hr)) (sq_pos_of_pos (mul_pos p1pos p2pos)))
  · simp only [jacobiNormalization,h0',hp12,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_jacobi_pair_product_locally_uniform
#print axioms TwoAxisHelicoid.paper_jacobi_pair_product_absolutely_convergent
#print axioms TwoAxisHelicoid.paper_jacobi_real_normalization_positive
