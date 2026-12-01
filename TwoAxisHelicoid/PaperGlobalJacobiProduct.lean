import TwoAxisHelicoid.DualProductIdentity
import TwoAxisHelicoid.JacobiProductAnalytic

/-!
# Global Jacobi product factorization, beyond the old annulus

The final paper's Proposition 10.9 applies at every reciprocal-lattice regular
point. Nonvanishing follows from the actual theta-product identity, rather
than imposing an annular restriction on the point.
-/

namespace TwoAxisHelicoid
open Complex
set_option maxHeartbeats 800000
attribute [local irreducible] jacobiFactorProduct jacobiPairProduct thetaJet thetaScaledJet

theorem paper_jacobi_product_regular {t : ℝ} (ht : 0<t) {w : ℂ}
    (hw : w∉(rhombicPeriodPair t ht).lattice) :
    jacobiExp w≠1 ∧ jacobiPairProduct (jacobiNome t) (jacobiExp w)≠0 := by
  have nz : rhombicProductTheta t w≠0 := by
    rw [rhombicProductTheta_eq_scaled_theta ht]
    exact mul_ne_zero (jacobiTheta_normalization_ne_zero ht)
      (mt (thetaScaledJet_zero_iff_lattice_of_pos ht ht w).mp hw)
  change jacobiThetaProduct (jacobiNome t) w≠0 at nz
  rw [jacobiThetaProduct_eq_pair] at nz
  have factors := mul_ne_zero_iff.mp nz
  exact ⟨fun h => (mul_ne_zero_iff.mp factors.1).2 (by rw [h]; ring),factors.2⟩

theorem jacobiThetaProduct_logDeriv_pair_of_nonzero {q z : ℂ} (hq : ‖q‖<1)
    (hx : jacobiExp z≠1) (hp : jacobiPairProduct q (jacobiExp z)≠0) :
    logDeriv (jacobiThetaProduct q) z=I*(Real.pi:ℂ)*
      (-1/2-jacobiExp z/(1-jacobiExp z)+
        jacobiExp z*logDeriv (jacobiPairProduct q) (jacobiExp z)) := by
  let u : ℂ → ℂ := fun w => Complex.exp (-I*(Real.pi:ℂ)*w/2)
  let v : ℂ → ℂ := fun w => 1-jacobiExp w
  let p : ℂ → ℂ := fun w => jacobiPairProduct q (jacobiExp w)
  have hu : HasDerivAt u ((-I*(Real.pi:ℂ)/2)*u z) z := by
    have h := (((hasDerivAt_id z).const_mul (-I*(Real.pi:ℂ))).div_const 2).cexp
    convert h using 1
    · rfl
    · dsimp [u]
      ring
  have hv : HasDerivAt v (-(I*(Real.pi:ℂ)*jacobiExp z)) z :=
    (jacobiExp_hasDerivAt z).const_sub 1
  have hdp : HasDerivAt p
      (deriv (jacobiPairProduct q) (jacobiExp z)*(I*(Real.pi:ℂ)*jacobiExp z)) z :=
    (jacobiPairProduct_analyticAt hq (jacobiExp_ne_zero z)).differentiableAt.hasDerivAt.comp z
      (jacobiExp_hasDerivAt z)
  have hd := (hu.mul hv).mul hdp
  have he : jacobiThetaProduct q=(u*v)*p := by
    funext w
    exact jacobiThetaProduct_eq_pair q w
  rw [he,logDeriv_apply,hd.deriv]
  simp only [Pi.mul_apply,logDeriv_apply]
  dsimp only [u,v,p]
  field_simp [Complex.exp_ne_zero,sub_ne_zero.mpr hx.symm,hp]
  ring

/-- The exact product identity on the full reciprocal-lattice complement. -/
theorem paper_dualThetaA_eq_product_global {t a : ℝ} (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1)
    {w : ℂ} (hw : w∉(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice) :
    dualThetaA t a w = dualProductIntegrand t a w := by
  have regular := paper_jacobi_product_regular (one_div_pos.mpr ht) hw
  have hx := regular.1
  let s : ℝ := 1/t
  let b : ℂ := dualAbscissa t a
  let Q : ℂ := jacobiNome s
  have hs : 0 < s := one_div_pos.mpr ht
  have hQ : ‖Q‖ < 1 := jacobiNome_norm_lt_one hs
  have hb : -b = I*a/t := by
    dsimp [b]
    rw [dualAbscissa_eq ht]
    ring
  have hreg := jacobi_vertical_region ht ha0 ha1
  rw [← hb] at hreg
  have hDr : jacobiPairProduct Q (jacobiExp (-b)) ≠ 0 :=
    jacobiPairProduct_ne_zero hQ hreg.2.1 hreg.2.2
  have hDx : jacobiPairProduct Q (jacobiExp w) ≠ 0 :=
    regular.2
  have hratio := thetaScaledJet_ratio_eq_product hs b w
  have hraw : ((Real.pi*thetaJet s 1 0)/(2*thetaJet s 0 (Real.pi*b/2)))^2*
      (thetaJet s 0 (Real.pi*(w-b)/2)/thetaJet s 0 (Real.pi*w/2))^2 =
      (deriv (rhombicProductTheta s) 0/rhombicProductTheta s b)^2*
        (rhombicProductTheta s (w-b)/rhombicProductTheta s w)^2 := by
    convert hratio using 1
    simp only [thetaScaledJet, pow_one, pow_zero, one_mul, mul_zero]
    rw [show (Real.pi/2 : ℂ)*b = Real.pi*b/2 by ring,
      show (Real.pi/2 : ℂ)*(w-b) = Real.pi*(w-b)/2 by ring,
      show (Real.pi/2 : ℂ)*w = Real.pi*w/2 by ring]
    ring
  have hprod := jacobiThetaProduct_normalized_ratio hQ hreg.1 hx hDr hDx
  have hlog := jacobiThetaProduct_logDeriv_pair_of_nonzero hQ hx hDx
  have htwo : Complex.exp (2*(Real.pi : ℂ)*I*w) = (jacobiExp w)^2 := by
    rw [jacobiExp, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hexp : 2*(Real.pi : ℂ)*I*w+
      I*(dualProductKappa t a : ℂ)*((2/(Real.pi : ℂ))*
        (I*(Real.pi : ℂ)*(-1/2-jacobiExp w/(1-jacobiExp w)+
          jacobiExp w*logDeriv (jacobiPairProduct Q) (jacobiExp w)))) =
      2*(Real.pi : ℂ)*I*w+(dualProductKappa t a : ℂ)*
        (-1+2/(1-jacobiExp w)-2*jacobiExp w*logDeriv (jacobiPairProduct Q) (jacobiExp w)) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, sub_ne_zero.mpr hx.symm]
    ring_nf
    simp only [I_sq]
    ring
  change -(1 : ℂ)/(t : ℂ)^2*
    ((((Real.pi*thetaJet s 1 0)/(2*thetaJet s 0 (Real.pi*b/2)))^2*
      (thetaJet s 0 (Real.pi*(w-b)/2)/thetaJet s 0 (Real.pi*w/2))^2)*
      Complex.exp (2*Real.pi*I*w+I*(dualProductKappa t a : ℂ)*
        thetaQuotient s 1 (Real.pi*w/2))) = _
  rw [hraw, thetaQuotient_eq_product_logDeriv hs]
  change -(1 : ℂ)/(t : ℂ)^2*
    (((deriv (jacobiThetaProduct Q) 0/jacobiThetaProduct Q b)^2*
      (jacobiThetaProduct Q (w-b)/jacobiThetaProduct Q w)^2)*
      Complex.exp (2*Real.pi*I*w+I*(dualProductKappa t a : ℂ)*
        ((2/(Real.pi : ℂ))*logDeriv (jacobiThetaProduct Q) w))) = _
  rw [hprod, hlog, hexp, Complex.exp_add, htwo]
  have hr : jacobiExp (-b) = (dualProductR t a : ℂ) := dual_product_abscissa_exp ht a
  rw [hr]
  unfold dualProductIntegrand
  change _ = _
  dsimp only [Q, s] at hDx ⊢
  field_simp [sub_ne_zero.mpr hx.symm, hDx]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_jacobi_product_regular
#print axioms TwoAxisHelicoid.jacobiThetaProduct_logDeriv_pair_of_nonzero

#print axioms TwoAxisHelicoid.paper_dualThetaA_eq_product_global
