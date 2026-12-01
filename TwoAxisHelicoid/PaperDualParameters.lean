import TwoAxisHelicoid.PaperComplexJacobiSeries
import TwoAxisHelicoid.PaperGlobalJacobiProduct
import TwoAxisHelicoid.PaperComparisonChord

/-! The free-abscissa parameters of Definition-Proposition 10.1, and the
full-domain factorization of Proposition 10.9 with the actual differential. -/

namespace TwoAxisHelicoid
open Complex Set
set_option maxHeartbeats 800000
attribute [local irreducible] thetaA paperComplexJacobiSum

noncomputable def paperDualEpsilon (t a : ℝ) : ℝ := Real.pi*(a-1/2)/t
noncomputable def paperDualBeta (t a : ℝ) : ℝ := Real.exp (-dualProductKappa t a)

theorem paper_proposition_10_1_parameters {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) :
    0<leftNome t ∧ leftNome t<1 ∧
    (leftNome t)^2<dualProductR t a ∧ dualProductR t a<1 ∧
    (leftNome t)^2<paperDualBeta t a ∧ paperDualBeta t a<1 ∧
    0<dualProductKappa t a ∧
    dualProductR t a*paperDualBeta t a=(leftNome t)^2 ∧
    dualProductR t a=leftNome t*Real.exp (-paperDualEpsilon t a) ∧
    paperDualBeta t a=leftNome t*Real.exp (paperDualEpsilon t a) ∧
    dualProductKappa t a=leftKappa0 t-paperDualEpsilon t a := by
  have kpos : 0<dualProductKappa t a :=
    div_pos (mul_pos Real.pi_pos (sub_pos.mpr ha.2)) ht
  refine ⟨leftNome_pos t,leftNome_lt_one ht,?_,?_,?_,?_,kpos,?_,?_,?_,?_⟩
  · rw [leftNome_sq ht,dualProductR,Real.exp_lt_exp]
    exact (div_lt_div_iff_of_pos_right ht).mpr (by nlinarith [Real.pi_pos,ha.2])
  · rw [dualProductR,Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos,ha.1]) ht
  · rw [leftNome_sq ht,paperDualBeta,Real.exp_lt_exp]
    unfold dualProductKappa
    have hh : -Real.pi < -(Real.pi*(1-a)) := by nlinarith [Real.pi_pos,ha.1]
    simpa only [neg_div] using (div_lt_div_iff_of_pos_right ht).mpr hh
  · rw [paperDualBeta,Real.exp_lt_one_iff]
    exact neg_neg_of_pos kpos
  · rw [dualProductR,paperDualBeta,← Real.exp_add,leftNome_sq ht]
    congr 1
    unfold dualProductKappa
    ring
  · rw [dualProductR,leftNome,← Real.exp_add]
    congr 1
    unfold paperDualEpsilon
    ring
  · rw [paperDualBeta,leftNome,← Real.exp_add]
    congr 1
    unfold dualProductKappa paperDualEpsilon
    ring
  · unfold dualProductKappa leftKappa0 paperDualEpsilon
    ring

theorem paper_dual_nome_literal {t : ℝ} (ht : 0<t) :
    jacobiNome (1/t)=-((leftNome t)^2:ℝ) := by
  rw [jacobiNome_eq_neg_exp,leftNome_sq ht,
    show -Real.pi*(1/t) = -Real.pi/t by ring]

/-- The actual vertical equation is the literal complex bilateral sum. -/
theorem paper_lemma_10_3_bilateral {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) :
    thetaG t a=(Real.pi^2/t^2:ℝ)*
      paperComplexJacobiSum (jacobiNome (1/t)) (dualProductR t a) := by
  have hr : (dualProductR t a:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [paperComplexJacobiSum_eq_jacobiSecondE
    (jacobiNome_norm_lt_one (one_div_pos.mpr ht)) (jacobiNome_ne_zero _)
    hr]
  rw [jacobiNome_eq_neg_exp,show -Real.pi*(1/t) = -Real.pi/t by ring,
    ← Complex.ofReal_neg,jacobiSecondE_ofReal]
  simpa only [dualProductR,Complex.ofReal_mul] using thetaG_eq_jacobiRealE ht ha.1 ha.2

/-- Full Proposition 10.9 factorization: independent t,a and every w off the
reciprocal lattice, with no annulus or vertical-root hypothesis. -/
theorem paper_proposition_10_9_factorization {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) {w : ℂ}
    (hw : w∉(rhombicPeriodPair (1/t) (one_div_pos.mpr ht)).lattice) :
    I*t*thetaA t a ((I*t)*w)=paperComparisonFunction t a w*
      jacobiProductError (jacobiNome (1/t)) (dualProductR t a)
        (dualProductKappa t a) (jacobiExp w) := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  rw [thetaA_reciprocal_theta ht haL hw,
    paper_dualThetaA_eq_product_global ht ha.1 ha.2 hw,dualProductIntegrand_factor]
  simp only [paperComparisonFunction,mul_assoc]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_proposition_10_1_parameters
#print axioms TwoAxisHelicoid.paper_lemma_10_3_bilateral
#print axioms TwoAxisHelicoid.paper_proposition_10_9_factorization
