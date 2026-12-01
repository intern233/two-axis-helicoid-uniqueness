import TwoAxisHelicoid.PaperKernelZeroOrder
import TwoAxisHelicoid.GaussPrincipalParts
import Mathlib.Analysis.Meromorphic.Order

/-! Definition-Proposition 6.6: every integer member of the actual Gauss
family, including its full lattice periodicity and genuine simple divisor. -/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ComplexConjugate
attribute [local irreducible] thetaGauss thetaSigma thetaZeta

private noncomputable def gaussPeriodExtension (t a : ℝ) (ht : 0<t) (m : ℤ) (z : ℂ) : ℂ := by
  classical
  exact if z∈(rhombicPeriodPair t ht).lattice then 0 else thetaGauss t a m z

private theorem gaussPeriodExtension_period {t a : ℝ} (ht : 0<t) (m : ℤ) (ω : ℂ)
    (hω : ω∈(rhombicPeriodPair t ht).lattice)
    (h : ∀ z∉(rhombicPeriodPair t ht).lattice, thetaGauss t a m (z+ω)=thetaGauss t a m z) :
    Function.Periodic (gaussPeriodExtension t a ht m) ω := by
  intro z
  have he : z+ω∈(rhombicPeriodPair t ht).lattice ↔ z∈(rhombicPeriodPair t ht).lattice := by
    constructor
    · intro hz
      simpa only [add_sub_cancel_right] using (rhombicPeriodPair t ht).lattice.sub_mem hz hω
    · intro hz
      exact (rhombicPeriodPair t ht).lattice.add_mem hz hω
  by_cases hz : z∈(rhombicPeriodPair t ht).lattice
  · simp only [gaussPeriodExtension,ite_eq_left hz,ite_eq_left (he.mpr hz)]
  · simp only [gaussPeriodExtension,ite_eq_right hz,ite_eq_right (he.not.mpr hz),h z hz]

theorem paper_thetaGauss_add_lattice {t a : ℝ} (ht : 0<t) (m : ℤ) {z ω : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) (hω : ω∈(rhombicPeriodPair t ht).lattice) :
    thetaGauss t a m (z+ω)=thetaGauss t a m z := by
  have htwo : Function.Periodic (gaussPeriodExtension t a ht m) 2 :=
    gaussPeriodExtension_period ht m 2 (rhombicPeriodPair t ht).ω₁_mem_lattice
      (fun z _ => thetaGauss_period_two t a m z)
  have hhalf : Function.Periodic (gaussPeriodExtension t a ht m) (1+I*t) :=
    gaussPeriodExtension_period ht m (1+I*t) (rhombicPeriodPair t ht).ω₂_mem_lattice
      (fun _ hw => thetaGauss_period_half_of_pos ht ht m hw)
  have hperiod : gaussPeriodExtension t a ht m (z+ω)=gaussPeriodExtension t a ht m z := by
    obtain ⟨j,k,he⟩ := PeriodPair.mem_lattice.mp hω
    rw [← he]
    change gaussPeriodExtension t a ht m (z+((j:ℂ)*2+(k:ℂ)*(1+I*t)))=_
    have h1 := htwo.zsmul j z
    have h2 := hhalf.zsmul k (z+(j:ℂ)*2)
    simp only [zsmul_eq_mul] at h1 h2
    rw [← add_assoc,h2,h1]
  have hzw : z+ω∉(rhombicPeriodPair t ht).lattice := by
    intro h
    exact hz (by simpa only [add_sub_cancel_right] using
      (rhombicPeriodPair t ht).lattice.sub_mem h hω)
  simpa only [gaussPeriodExtension,ite_eq_right hz,ite_eq_right hzw] using hperiod

theorem paper_thetaGauss_analytic {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice)
    (hp : z+a∉(rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (thetaGauss t a m) z := by
  have he : AnalyticAt ℂ (fun w => I*Complex.exp
      (2*((a:ℂ)-(m:ℂ))*thetaZeta t w+2*(m:ℂ)*thetaEtaExpression t*w)) z :=
    analyticAt_const.mul (((analyticAt_const.mul (thetaZeta_analyticAt_of_pos ht hz)).add
      (analyticAt_const.mul analyticAt_id)).cexp)
  have hm := (thetaSigma_analyticAt ht (z-a)).comp
    (f := fun w : ℂ => w-a) (analyticAt_id.sub analyticAt_const)
  have hp' := (thetaSigma_analyticAt ht (z+a)).comp
    (f := fun w : ℂ => w+a) (analyticAt_id.add analyticAt_const)
  unfold thetaGauss
  exact (he.mul hm).div hp' (mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp hp)

theorem paper_thetaGauss_meromorphic {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    MeromorphicAt (thetaGauss t a m) z := by
  have he : AnalyticAt ℂ (fun w => I*Complex.exp
      (2*((a:ℂ)-(m:ℂ))*thetaZeta t w+2*(m:ℂ)*thetaEtaExpression t*w)) z :=
    analyticAt_const.mul (((analyticAt_const.mul (thetaZeta_analyticAt_of_pos ht hz)).add
      (analyticAt_const.mul analyticAt_id)).cexp)
  have hm := (thetaSigma_analyticAt ht (z-a)).comp
    (f := fun w : ℂ => w-a) (analyticAt_id.sub analyticAt_const)
  have hp := (thetaSigma_analyticAt ht (z+a)).comp
    (f := fun w : ℂ => w+a) (analyticAt_id.add analyticAt_const)
  unfold thetaGauss
  exact (he.mul hm).meromorphicAt.div hp.meromorphicAt

private theorem sigma_translate_order {t : ℝ} (ht : 0<t) (b z : ℂ)
    (hz : z+b∈(rhombicPeriodPair t ht).lattice) :
    analyticOrderAt (fun w : ℂ => thetaSigma t (w+b)) z=1 := by
  have ha := (thetaSigma_analyticAt ht (z+b)).comp
    (f := fun w : ℂ => w+b) (analyticAt_id.add analyticAt_const)
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((thetaSigma_zero_iff_lattice_of_pos ht ht _).mpr hz)
  have hd := ((thetaSigma_analyticAt ht (z+b)).differentiableAt.hasDerivAt).comp z
    ((hasDerivAt_id z).add_const b)
  simp only [Function.comp_def,id_eq,mul_one] at hd ⊢
  rw [hd.deriv]
  exact thetaSigma_deriv_ne_zero_at_lattice ht hz

theorem paper_thetaGauss_divisor {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (m : ℤ) :
    AnalyticAt ℂ (thetaGauss t a m) a ∧ thetaGauss t a m a=0 ∧
      analyticOrderAt (thetaGauss t a m) a=1 ∧
      meromorphicOrderAt (thetaGauss t a m) (-(a:ℂ))=-1 := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hnaL : -(a:ℂ)∉(rhombicPeriodPair t ht).lattice := by simpa using haL
  have h2a : (a:ℂ)+a∉(rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_add] using real_not_mem_rhombic_lattice_of_pos ht
      (show 0<a+a by linarith [ha.1]) (show a+a<2 by linarith [ha.2])
  let B : ℂ → ℂ := fun z => I*Complex.exp
    (2*((a:ℂ)-(m:ℂ))*thetaZeta t z+2*(m:ℂ)*thetaEtaExpression t*z)
  have hB {z : ℂ} (hz : z∉(rhombicPeriodPair t ht).lattice) : AnalyticAt ℂ B z := by
    exact analyticAt_const.mul (((analyticAt_const.mul (thetaZeta_analyticAt_of_pos ht hz)).add
      (analyticAt_const.mul analyticAt_id)).cexp)
  have hBn (z : ℂ) : B z≠0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  have hsm (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => thetaSigma t (w-a)) z :=
    (thetaSigma_analyticAt ht (z-a)).comp (f := fun w : ℂ => w-a)
      (analyticAt_id.sub analyticAt_const)
  have hsp (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => thetaSigma t (w+a)) z :=
    (thetaSigma_analyticAt ht (z+a)).comp (f := fun w : ℂ => w+a)
      (analyticAt_id.add analyticAt_const)
  have hsm0 : analyticOrderAt (fun w : ℂ => thetaSigma t (w-a)) a=1 := by
    simpa only [sub_eq_add_neg] using sigma_translate_order ht (-a) a (by simp)
  have hsp0 : analyticOrderAt (fun w : ℂ => thetaSigma t (w+a)) (-(a:ℂ))=1 :=
    sigma_translate_order ht a (-a) (by simp)
  have han := paper_thetaGauss_analytic ht a m haL h2a
  have he : thetaGauss t a m=(B*(fun w : ℂ => thetaSigma t (w-a)))/
      (fun w : ℂ => thetaSigma t (w+a)) := by
    funext w
    rw [thetaGauss]
    rfl
  refine ⟨han,?_,?_,?_⟩
  · rw [thetaGauss,sub_self,thetaSigma_zero,mul_zero,zero_div]
  · have hne := mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp h2a
    rw [he,div_eq_mul_inv,analyticOrderAt_mul ((hB haL).mul (hsm a)) ((hsp a).inv hne),
      analyticOrderAt_mul (hB haL) (hsm a),(hB haL).analyticOrderAt_eq_zero.mpr (hBn a),hsm0,
      ((hsp a).inv hne).analyticOrderAt_eq_zero.mpr (inv_ne_zero hne)]
    simp
  · have hn : thetaSigma t (-(a:ℂ)-a)≠0 := by
      apply mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp
      simpa only [show -(a:ℂ)-a=-(a+a) by ring,neg_mem_iff] using h2a
    rw [he,meromorphicOrderAt_div ((hB hnaL).mul (hsm (-a))).meromorphicAt
      (hsp (-a)).meromorphicAt,
      ((hB hnaL).mul (hsm (-a))).meromorphicOrderAt_eq,
      ((hB hnaL).mul (hsm (-a))).analyticOrderAt_eq_zero.mpr (mul_ne_zero (hBn (-a)) hn),
      (hsp (-a)).meromorphicOrderAt_eq,hsp0]
    simp

theorem paper_thetaGauss_vertical_reflection {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ)
    {z : ℂ} (hm : z-a∉(rhombicPeriodPair t ht).lattice)
    (hp : z+a∉(rhombicPeriodPair t ht).lattice) :
    thetaGauss t a m (-conj z)*conj (thetaGauss t a m z)=1 := by
  have h := thetaGauss_neg_product ht a m hm hp
  have hc := congrArg conj h
  rw [show -(conj z)=conj (-z) by simp,thetaGauss_conj]
  simpa only [map_mul,map_neg,map_one,neg_mul,neg_neg] using congrArg Neg.neg hc

theorem paper_thetaGauss_one {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (m : ℤ) :
    thetaGauss t a m 1=I := by
  have hr : 1-(a:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
      real_not_mem_rhombic_lattice_of_pos ht (show 0<1-a by linarith [ha.2])
        (show 1-a<2 by linarith [ha.1])
  have hnr := mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp hr
  have hs := thetaSigma_add_two t (-(1-(a:ℂ)))
  rw [show -(1-(a:ℂ))+2=1+a by ring,show -(1-(a:ℂ))+1=a by ring,thetaSigma_neg,
    neg_mul_neg] at hs
  rw [thetaGauss,thetaZeta_one,hs,show 2*((a:ℂ)-m)*thetaEtaExpression t+
    2*m*thetaEtaExpression t*1=2*thetaEtaExpression t*a by ring]
  field_simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_thetaGauss_add_lattice
#print axioms TwoAxisHelicoid.paper_thetaGauss_divisor
#print axioms TwoAxisHelicoid.paper_thetaGauss_vertical_reflection
#print axioms TwoAxisHelicoid.paper_thetaGauss_one
