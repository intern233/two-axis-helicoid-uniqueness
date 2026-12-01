import TwoAxisHelicoid.LeftProductError

/-! Literal notation of Set-up 10.10. Infinite products retain the actual
starting indices, and the correction uses the derivative of the actual
convergent product. This file adds no small-parameter conclusions as assumptions. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
set_option maxHeartbeats 1400000

theorem manuscript_small_parameter_domain {t : ℝ} (ht : 0<t) (hu : t≤1/8) :
    t<ellipticVerticalUpper ∧ verticalA t∈Ioo (0:ℝ) 1 ∧ thetaG t (verticalA t)=0 := by
  have hd := small_height_mem_vertical_domain ht (show t≤1/4 by linarith)
  exact ⟨hd.2,verticalA_spec hd⟩

theorem manuscript_small_remainder_product (Q r x : ℂ) :
    jacobiRemainderProduct Q r x=
      (∏' n : ℕ, (1-Q^(n+1)*r*x))*(∏' n : ℕ, (1-Q^(n+2)/(r*x))) := by
  unfold jacobiRemainderProduct jacobiFactorProduct
  congr 1
  · apply tprod_congr
    intro n
    ring
  · apply tprod_congr
    intro n
    rw [show n+2=(n+1)+1 by omega,pow_succ]
    ring

theorem manuscript_small_linear_factor {t : ℝ} (ht : 0<t) (x : ℂ) :
    (1-(leftRootR t:ℂ)*x)*(1-jacobiNome (1/t)/((leftRootR t:ℂ)*x))=
      (1-(leftRootR t:ℂ)*x)*(1+(leftBeta t:ℂ)/x) := by
  rw [jacobiNome_inverse_eq_leftNome ht]
  congr 1
  unfold leftBeta
  push_cast
  ring

theorem manuscript_small_correction (Q r : ℂ) (k : ℝ) (x : ℂ) :
    jacobiSmallCorrection Q r k x=jacobiNormalization Q r*(jacobiRemainderProduct Q r x)^2*
      (jacobiPairProduct Q x)⁻¹^2*
      exp (-2*(k:ℂ)*(x*deriv (jacobiPairProduct Q) x/jacobiPairProduct Q x)) := by
  unfold jacobiSmallCorrection logDeriv
  simp only [Pi.div_apply]
  congr 1
  congr 1
  ring

theorem manuscript_small_B (t x : ℝ) : leftProductB t x=leftBeta t/x+leftRootR t*x := rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.manuscript_small_parameter_domain
#print axioms TwoAxisHelicoid.Paper.manuscript_small_remainder_product
#print axioms TwoAxisHelicoid.Paper.manuscript_small_linear_factor
#print axioms TwoAxisHelicoid.Paper.manuscript_small_correction
