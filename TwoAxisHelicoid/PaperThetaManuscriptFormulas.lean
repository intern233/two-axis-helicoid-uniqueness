import TwoAxisHelicoid.PaperThetaManuscriptSeries
import TwoAxisHelicoid.EllipticFReciprocal

/-! All displayed formulae in Lemma 11.1, using the literal manuscript
series S and its actual derivatives. The sigma kernel is the genuine
normalized Weierstrass kernel; no normalization constant is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
set_option maxHeartbeats 1400000
variable {t a : ℝ} (ht : 0<t)

include ht in
theorem paperThetaSeries_first_derivative : deriv (paperThetaSeries t)=thetaJet t 1 := by
  funext v
  rw [paperThetaSeries_eq_thetaJet,(thetaJet_hasDerivAt ht 0 v).deriv]

theorem manuscript_theta_kernel_formula (ha : a∈Ioo (0:ℝ) 1) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    thetaSigmaKernel t a z=
      ((Real.pi*deriv (paperThetaSeries t) 0)/(2*paperThetaSeries t (Real.pi*a/2)))^2*
      (paperThetaSeries t (Real.pi*z/2-Real.pi*a/2)/paperThetaSeries t (Real.pi*z/2))^2*
      exp ((a-1)*Real.pi*(deriv (paperThetaSeries t) (Real.pi*z/2)/
        paperThetaSeries t (Real.pi*z/2))) := by
  rw [thetaSigmaKernel_eq_thetaA_of_pos ht ht z
    (real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])) hz,
    paperThetaSeries_first_derivative ht,paperThetaSeries_eq_thetaJet]
  unfold thetaA thetaQuotient
  congr 3
  ring

include ht in
theorem manuscript_theta_vertical_formula (a : ℝ) :
    thetaG t a=(Real.pi^2/4:ℂ)*
      ((deriv (paperThetaSeries t) (Real.pi*a/2)/paperThetaSeries t (Real.pi*a/2))^2-
        iteratedDeriv 2 (paperThetaSeries t) (Real.pi*a/2)/paperThetaSeries t (Real.pi*a/2))-
        (Real.pi/t:ℝ) := by
  rw [paperThetaSeries_first_derivative ht,paperThetaSeries_iteratedDeriv ht,paperThetaSeries_eq_thetaJet]
  rfl

theorem manuscript_theta_F_formula :
    thetaEtaExpression t+(rhombicPeriodPair t ht).weierstrassP 1=(Real.pi^2/4:ℂ)*
      ((deriv (paperThetaSeries t) (Real.pi/2)/paperThetaSeries t (Real.pi/2))^2-
        iteratedDeriv 2 (paperThetaSeries t) (Real.pi/2)/paperThetaSeries t (Real.pi/2)) := by
  have h1 : (1:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa [rhombicPeriodPair] using (rhombicPeriodPair t ht).ω₁_div_two_notMem_lattice
  have h := thetaG_eq_weierstrassP_of_pos ht ht 1 h1
  rw [manuscript_theta_vertical_formula ht 1] at h
  simp only [Complex.ofReal_one,mul_one] at h
  linear_combination -h

theorem manuscript_theta_all_denominators (ha : a∈Ioo (0:ℝ) 1) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    paperThetaSeries t (Real.pi*a/2)≠0 ∧ paperThetaSeries t (Real.pi*z/2)≠0 ∧
      paperThetaSeries t (Real.pi/2)≠0 ∧ deriv (paperThetaSeries t) 0≠0 := by
  refine ⟨paperThetaSeries_regular_nonzero ht
    (real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])),
    paperThetaSeries_regular_nonzero ht hz,?_,paperThetaSeries_derivative_nonzero ht⟩
  have h1 : (1:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa [rhombicPeriodPair] using (rhombicPeriodPair t ht).ω₁_div_two_notMem_lattice
  simpa using paperThetaSeries_regular_nonzero ht h1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.manuscript_theta_kernel_formula
#print axioms TwoAxisHelicoid.Paper.manuscript_theta_vertical_formula
#print axioms TwoAxisHelicoid.Paper.manuscript_theta_F_formula
#print axioms TwoAxisHelicoid.Paper.manuscript_theta_all_denominators
