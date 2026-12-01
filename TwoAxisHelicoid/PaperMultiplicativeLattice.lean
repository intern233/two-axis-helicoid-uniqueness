import TwoAxisHelicoid.DualProductIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The literal additive/multiplicative lattice dictionary of Lemma 10.2. -/

namespace TwoAxisHelicoid
open Complex Set
set_option maxHeartbeats 800000

theorem paper_jacobiExp_not_multiplicative_lattice {t : ℝ} (ht : 0<t) {w : ℂ}
    (hw : w∉(rhombicPeriodPair t ht).lattice) (n : ℤ) :
    jacobiExp w≠jacobiNome t^n := by
  intro he
  rw [jacobiExp,jacobiNome,← Complex.exp_int_mul] at he
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have ew : w=2*(m:ℂ)+(n:ℂ)*(1+I*t) := by
    apply mul_left_cancel₀ (mul_ne_zero I_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc
      I*(Real.pi:ℂ)*w = (n:ℂ)*(I*(Real.pi:ℂ)*(1+I*t))+(m:ℂ)*(2*Real.pi*I) := hm
      _ = I*(Real.pi:ℂ)*(2*(m:ℂ)+(n:ℂ)*(1+I*t)) := by ring
  apply hw
  apply (rhombic_mem_lattice_iff ht w).mpr
  refine ⟨m,n,?_,?_⟩
  · rw [ew]
    simp [Complex.mul_re,Complex.mul_im]
  · rw [ew]
    simp [Complex.mul_re,Complex.mul_im]

theorem paper_lemma_10_2_abscissa {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) :
    (-I*(a:ℂ)/t)∉(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice ∧
    jacobiExp (-I*(a:ℂ)/t)=1/(dualProductR t a:ℂ) := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  constructor
  · rw [← dualAbscissa_eq ht a]
    exact reciprocal_not_mem_lattice ht haL
  · rw [show (-I*(a:ℂ)/t)=-(I*a/t) by ring,jacobiExp_neg,
      jacobiExp_imaginary_quotient]
    simp only [dualProductR,one_div]

theorem paper_dual_rho_not_multiplicative_lattice {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (n : ℤ) :
    (dualProductR t a:ℂ)≠jacobiNome (1/t)^n := by
  have off := (paper_lemma_10_2_abscissa ht ha).1
  have noff : (I*(a:ℂ)/t)∉(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice := by
    intro h
    apply off
    convert (rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice.neg_mem h using 1
    ring
  simpa only [jacobiExp_imaginary_quotient,dualProductR] using
    paper_jacobiExp_not_multiplicative_lattice (one_div_pos.mpr ht) noff n

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_jacobiExp_not_multiplicative_lattice
#print axioms TwoAxisHelicoid.paper_lemma_10_2_abscissa
#print axioms TwoAxisHelicoid.paper_dual_rho_not_multiplicative_lattice
