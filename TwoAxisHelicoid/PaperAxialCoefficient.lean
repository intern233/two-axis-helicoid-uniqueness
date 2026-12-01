import TwoAxisHelicoid.ZetaAxisIntegral
import TwoAxisHelicoid.GaussPrincipalParts
import TwoAxisHelicoid.IntegerAxisGaussPhase

/-! Lemma 7.1(1): the actual axial coefficient on its full regular domain,
including all imaginary points and all lattice translations. -/

namespace TwoAxisHelicoid
open Complex Set
open scoped ComplexConjugate
attribute [local irreducible] thetaZeta thetaEtaExpression

theorem paper_axial_coefficient_even (t a : ℝ) (m : ℤ) (z : ℂ) :
    axisClosedRegularOmega t a m (-z)=axisClosedRegularOmega t a m z := by
  rw [axisClosedRegularOmega,axisClosedRegularOmega,
    show -z-(a:ℂ)=-(z+a) by ring,show -z+(a:ℂ)=-(z-a) by ring,
    thetaZeta_neg,thetaZeta_neg]
  ring

theorem paper_axial_coefficient_conj (t a : ℝ) (m : ℤ) (z : ℂ) :
    axisClosedRegularOmega t a m (conj z)=conj (axisClosedRegularOmega t a m z) := by
  rw [axisClosedRegularOmega,axisClosedRegularOmega,
    show conj z-(a:ℂ)=conj (z-a) by simp,
    show conj z+(a:ℂ)=conj (z+a) by simp,thetaZeta_conj,thetaZeta_conj]
  simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat,map_intCast,
    Complex.conj_ofReal,thetaEtaExpression_conj]

theorem paper_axial_coefficient_periodic {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ)
    {z ω : ℂ} (hω : ω∈(rhombicPeriodPair t ht).lattice)
    (hm : z-a∉(rhombicPeriodPair t ht).lattice)
    (hp : z+a∉(rhombicPeriodPair t ht).lattice) :
    axisClosedRegularOmega t a m (z+ω)=axisClosedRegularOmega t a m z := by
  unfold axisClosedRegularOmega
  rw [zetaDifference_add_lattice ht hω hm hp]

theorem paper_axial_coefficient_analytic {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ)
    {z : ℂ} (hm : z-a∉(rhombicPeriodPair t ht).lattice)
    (hp : z+a∉(rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (axisClosedRegularOmega t a m) z := by
  have h1 := (thetaZeta_analyticAt_of_pos ht hm).comp
    (f := fun w : ℂ => w-a) (analyticAt_id.sub analyticAt_const)
  have h2 := (thetaZeta_analyticAt_of_pos ht hp).comp
    (f := fun w : ℂ => w+a) (analyticAt_id.add analyticAt_const)
  exact ((h1.sub h2).add analyticAt_const).add analyticAt_const

theorem paper_axial_coefficient_imaginary {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (m : ℤ) (y : ℝ) :
    I*(y:ℂ)-a∉(rhombicPeriodPair t ht).lattice ∧
    I*(y:ℂ)+a∉(rhombicPeriodPair t ht).lattice ∧
    AnalyticAt ℂ (axisClosedRegularOmega t a m) (I*y) ∧
    ∃ r : ℝ, axisClosedRegularOmega t a m (I*y)=(r:ℂ) := by
  have hap : |a|<1 := by simpa only [abs_of_pos ha.1] using ha.2
  have hm : I*(y:ℂ)-a∉(rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_neg,show -(a:ℂ)+(y:ℂ)*I=I*(y:ℂ)-a by ring] using
      rhombic_noninteger_vertical_not_mem ht (x := -a) (by simpa using hap)
        (neg_ne_zero.mpr ha.1.ne') y
  have hp : I*(y:ℂ)+a∉(rhombicPeriodPair t ht).lattice := by
    simpa only [show (a:ℂ)+(y:ℂ)*I=I*(y:ℂ)+a by ring] using
      rhombic_noninteger_vertical_not_mem ht hap ha.1.ne' y
  exact ⟨hm,hp,paper_axial_coefficient_analytic ht a m hm hp,
    ⟨_,(axisClosedRegularOmega_real t a y m).symm⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_axial_coefficient_periodic
#print axioms TwoAxisHelicoid.paper_axial_coefficient_imaginary
