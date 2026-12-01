import TwoAxisHelicoid.VerticalZeroDomain
import TwoAxisHelicoid.VerticalRegularity

/-! The complete two-sided bracketing implication of 9.4(3), including
existence of the root domain from a sign-changing bracket alone. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
set_option maxHeartbeats 1200000

theorem vertical_derivative_negative {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    deriv (fun b : ℝ => (thetaG t b).re) a=((rhombicPeriodPair t ht).derivWeierstrassP a).re ∧
    deriv (fun b : ℝ => (thetaG t b).re) a<0 := by
  rw [(thetaG_real_a_hasDerivAt ht ha.1 (by linarith [ha.2])).deriv]
  exact ⟨thetaGa_re_eq_wp_deriv ht ha.1 (by linarith [ha.2]),thetaGa_re_neg_unit ht ha.1 ha.2⟩

theorem vertical_sign_bracket {t lo hi : ℝ} (ht : 0<t)
    (hlo : lo∈Ioo (0:ℝ) 1) (hhi : hi∈Ioo (0:ℝ) 1)
    (hpos : 0<(thetaG t lo).re) (hneg : (thetaG t hi).re<0) :
    t<ellipticVerticalUpper ∧ lo<verticalA t ∧ verticalA t<hi := by
  have order : lo<hi := by
    by_contra h
    have hm := (thetaG_strictAnti_unit_of_pos ht).antitoneOn hhi hlo (le_of_not_gt h)
    change (thetaG t lo).re≤(thetaG t hi).re at hm
    linarith
  have hc : ContinuousOn (fun a : ℝ => (thetaG t a).re) (Icc lo hi) := by
    intro a ha
    exact (thetaG_real_a_hasDerivAt ht (hlo.1.trans_le ha.1)
      (lt_trans (ha.2.trans_lt hhi.2) (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hzero⟩ := intermediate_value_Icc' order.le hc ⟨hneg.le,hpos.le⟩
  change (thetaG t a).re=0 at hzero
  have haunit : a∈Ioo (0:ℝ) 1 := ⟨hlo.1.trans_le ha.1,ha.2.trans_lt hhi.2⟩
  have hz : thetaG t a=0 := by
    apply Complex.ext
    · exact hzero
    · exact thetaG_real t a
  have domain := thetaG_zero_height_domain ht haunit hz
  have hae : a=verticalA t := verticalA_unique ⟨ht,domain⟩ haunit hz
  refine ⟨domain,?_,?_⟩
  · rw [← hae]
    have hne : lo≠a := by intro he;rw [he,hzero] at hpos;exact lt_irrefl _ hpos
    exact lt_of_le_of_ne ha.1 hne
  · rw [← hae]
    have hne : a≠hi := by intro he;rw [← he,hzero] at hneg;exact lt_irrefl _ hneg
    exact lt_of_le_of_ne ha.2 hne

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vertical_derivative_negative
#print axioms TwoAxisHelicoid.Paper.vertical_sign_bracket
