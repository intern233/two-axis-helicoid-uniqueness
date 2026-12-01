import TwoAxisHelicoid.ThetaKernelRegular
import Mathlib.Analysis.Analytic.Order

/-!
# Exact double zeros of the final paper's kernel

Definition-Proposition 9.5 asserts the order, not merely the location, of every
zero. The proofs use the actual normalized sigma function and the standard
`analyticOrderAt`, without defining an order predicate to encode the answer.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaJet thetaScaledJet thetaSigma thetaZeta thetaA

/-- Every lattice zero of the actual normalized sigma function is simple. -/
theorem thetaSigma_deriv_ne_zero_at_lattice {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w ∈ (rhombicPeriodPair t ht).lattice) : deriv (thetaSigma t) w ≠ 0 := by
  have h0 := (thetaScaledJet_zero_iff_lattice_of_pos ht ht w).mpr hw
  have hj : thetaJet t 0 ((Real.pi/2 : ℂ)*w) = 0 := by
    simpa only [thetaScaledJet, pow_zero, one_mul] using h0
  have h1 : thetaScaledJet t 1 w ≠ 0 := by
    simpa only [thetaScaledJet, pow_one] using
      mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num))
        (thetaJet_simple_at_every_zero_of_pos ht hj)
  rw [(thetaSigma_hasDerivAt ht w).deriv, h0, mul_zero, add_zero]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1)
    (thetaScaledJet_one_ne_zero_of_pos ht)

/-- Exact order two at every zero, for any abscissa outside the lattice. -/
theorem thetaA_analyticOrderAt_eq_two {t a : ℝ} (ht : 0 < t) {z : ℂ}
    (ha : (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice)
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (hza : z-a ∈ (rhombicPeriodPair t ht).lattice) :
    analyticOrderAt (thetaA t a) z = 2 := by
  let f : ℂ → ℂ := fun w => thetaSigma t (w-a)
  let B : ℂ → ℂ := fun w =>
    Complex.exp (2*(a-1)*thetaZeta t w+2*thetaEtaExpression t*w)/
      (thetaSigma t w^2*thetaSigma t (a : ℂ)^2)
  have hsa := mt (thetaSigma_zero_iff_lattice_of_pos ht ht (a : ℂ)).mp ha
  have hsz := mt (thetaSigma_zero_iff_lattice_of_pos ht ht z).mp hz
  have hsz0 := mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht z).mp hz
  have hf : AnalyticAt ℂ f z :=
    (thetaSigma_analyticAt ht (z-a)).comp (f := fun w : ℂ => w-a)
      ((analyticAt_id).sub analyticAt_const)
  have hf0 : f z = 0 := (thetaSigma_zero_iff_lattice_of_pos ht ht (z-a)).mpr hza
  have hfd : deriv f z ≠ 0 := by
    have hd := ((thetaSigma_analyticAt ht (z-a)).differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id z).sub_const (a : ℂ))
    change HasDerivAt f _ z at hd
    rw [hd.deriv, mul_one]
    exact thetaSigma_deriv_ne_zero_at_lattice ht hza
  have hfo := hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf0 hfd
  have hzeta : AnalyticAt ℂ (thetaZeta t) z := by
    unfold thetaZeta
    exact ((thetaScaledJet_analyticAt ht 1 z).div (thetaScaledJet_analyticAt ht 0 z) hsz0).add
      (analyticAt_const.mul analyticAt_id)
  have hB : AnalyticAt ℂ B z := by
    exact (((analyticAt_const.mul hzeta).add (analyticAt_const.mul analyticAt_id)).cexp).div
      ((thetaSigma_analyticAt ht z).pow 2 |>.mul analyticAt_const)
      (mul_ne_zero (pow_ne_zero _ hsz) (pow_ne_zero _ hsa))
  have hBne : B z ≠ 0 := div_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (pow_ne_zero _ hsz) (pow_ne_zero _ hsa))
  have hreg : z ∈ thetaRegular t := mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht z).mp hz
  have he : thetaA t a =ᶠ[𝓝 z] B*f^2 := by
    filter_upwards [(thetaRegular_isOpen ht).mem_nhds hreg] with w hw
    have hwL : w ∉ (rhombicPeriodPair t ht).lattice :=
      mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht w).mpr hw
    rw [← thetaSigmaKernel_eq_thetaA_of_pos ht ht w ha hwL]
    change thetaSigmaKernel t a w = B w*(f w)^2
    dsimp [thetaSigmaKernel, B, f]
    ring
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hB (hf.pow 2),
    analyticOrderAt_pow hf, hB.analyticOrderAt_eq_zero.mpr hBne, hfo]
  norm_num

/-- The zero divisor in Definition-Proposition 9.5(1) is exactly twice the
translate `a + lattice`, throughout the paper's stated domain. -/
theorem paper_kernel_zero_divisor {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    (thetaA t a z = 0 ↔ z-a ∈ (rhombicPeriodPair t ht).lattice) ∧
      (thetaA t a z = 0 → analyticOrderAt (thetaA t a) z = 2) := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have he := thetaA_zero_iff_shift_lattice ht haL hz
  exact ⟨he, fun h => thetaA_analyticOrderAt_eq_two ht haL hz (he.mp h)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_kernel_zero_divisor
