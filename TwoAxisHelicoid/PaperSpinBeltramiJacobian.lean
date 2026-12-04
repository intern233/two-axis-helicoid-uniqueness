import TwoAxisHelicoid.PaperSpinBeltramiPlaneHomeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper

theorem spinPlaneTorus_continuous : Continuous spinPlaneTorus := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (p:=(1:ℝ))).comp Complex.continuous_re
  · exact (AddCircle.continuous_mk' (p:=(1:ℝ))).comp Complex.continuous_im

theorem spinPlaneSynthesis_joint : Continuous (fun p : SpinWienerSeries × ℂ => spinPlaneSynthesis p.1 p.2) :=
  continuous_eval.comp ((spinWienerSynthesis.continuous.comp continuous_fst).prodMk (spinPlaneTorus_continuous.comp continuous_snd))

theorem spinPlaneSynthesis_norm (a : SpinWienerSeries) (z : ℂ) : ‖spinPlaneSynthesis a z‖ ≤ ‖a‖ := by
  rw [← (spinPlaneSynthesis_hasSum a z).tsum_eq,spinWiener_norm]
  have hs : Summable (fun k=>‖a k * spinPlaneCharacter k z‖) := by
    simpa only [norm_mul,spinPlaneCharacter_norm,mul_one] using spinWiener_summable a
  simpa only [norm_mul,spinPlaneCharacter_norm,mul_one] using norm_tsum_le_tsum_norm hs

theorem spinSmallBeltramiDz_joint :
    Continuous (fun p : SpinSmallBeltrami × ℂ => spinPlaneBeltramiDz p.1.1 p.2) := by
  have h : Continuous (fun a : SpinSmallBeltrami => spinBeltramiSolution a.1) := continuous_iff_continuousAt.mpr
    (fun a => (spinBeltramiSolution_continuousAt (spinSmallBeltrami_norm_lt_one a)).comp continuous_subtype_val.continuousAt)
  exact continuous_const.add (spinPlaneSynthesis_joint.comp
    (((spinBeurlingTransform.continuous.comp h).comp continuous_fst).prodMk continuous_snd))

theorem spinSmallBeltramiDz_ne (a : SpinSmallBeltrami) (z : ℂ) : spinPlaneBeltramiDz a.1 z ≠ 0 := by
  let b := spinBeltramiSolution a.1
  have h := (spinPlaneSynthesis_norm (spinBeurlingTransform b) z).trans
    ((spinBeurlingTransform.le_opNorm b).trans (mul_le_of_le_one_left (norm_nonneg b) spinBeurlingTransform_norm))
  have hb := spinSmallBeltrami_solution_bound a
  change 2*‖b‖ ≤ _ at hb
  intro he
  change 1 + spinPlaneSynthesis (spinBeurlingTransform b) z = 0 at he
  have hz : spinPlaneSynthesis (spinBeurlingTransform b) z = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  rw [hz,norm_neg,norm_one] at h
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmallBeltramiDz_joint
#print axioms TwoAxisHelicoid.Paper.spinSmallBeltramiDz_ne
