import TwoAxisHelicoid.PaperThePositiveActualFullTurnComplexDifferenceHasAQuantitativeInteriorOscillationAndDerivativeBoundOnEveryEmbeddedLogarithmicDisk
import TwoAxisHelicoid.PaperTheGenuineHerglotzBoundaryProbabilityOnTheRightHalfPlaneSeparatesTheAffineAtomAndTheNormalizedCauchyKernelOnTheActualRealBoundaryLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem a_positive_holomorphic_full_turn_increment_on_the_right_halfplane_has_at_every_logarithmic_position_an_inverse_quadratic_lower_bound_given_by_its_own_reference_gap
    (D:ℂ→ℂ)(an:AnalyticOnNhd ℂ D {z|0<z.re})(pos:∀z:ℂ,0<z.re → 0<(D z).re){w:ℂ}(hw:0<w.re):
    (D 1).re*w.re ≤ 2*‖w+1‖^2*(D w).re:=by
  let j:=diskHerglotzCayley w
  have hj:j∈ball (0:ℂ) 1:=diskHerglotzCayley_mem hw
  have rn(z:ℂ)(hz:z∈ball (0:ℂ) 1):1-z≠0:=by
    intro e
    have :=mem_ball_zero_iff.mp hz
    rw [←sub_eq_zero.mp e] at this
    simp at this
  have rp(z:ℂ)(hz:z∈ball (0:ℂ) 1):0<(rightHerglotzCayley z).re:=by
    rw [rightHerglotzCayley_re]
    exact div_pos (by nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]) (Complex.normSq_pos.mpr (rn z hz))
  have a:AnalyticOnNhd ℂ (D∘rightHerglotzCayley) (ball (0:ℂ) 1):=by
    intro z hz
    exact (an _ (rp z hz)).comp ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (rn z hz))
  have hr:=positive_disk_inner_contact_value zero_lt_one hj a.differentiableOn (fun z hz=>pos _ (rp z hz))
  have ji:rightHerglotzCayley j=w:=rightHerglotzCayley_disk_inverse hw
  have ho:(1-‖j‖)*(D 1).re≤4*(D w).re:=by simpa only [Function.comp_apply,dist_zero_right,rightHerglotzCayley_disk_inverse hw,ji,show rightHerglotzCayley 0=1 by simp [rightHerglotzCayley],mul_one] using hr
  have wn:w+1≠0:=by intro e;have re:=congrArg Complex.re e;simp at re;linarith
  have normj:‖j‖*‖w+1‖=‖w-1‖:=by dsimp [j,diskHerglotzCayley];rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr wn)]
  have delta:‖w+1‖^2-‖w-1‖^2=4*w.re:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,add_zero,sub_zero];ring
  have q:2*w.re ≤ (1-‖j‖)*‖w+1‖^2:=by
    have sub:1-‖j‖^2≤2*(1-‖j‖):=by nlinarith [sq_nonneg (1-‖j‖)]
    have scaled:=mul_le_mul_of_nonneg_right sub (sq_nonneg ‖w+1‖)
    rw [←normj,mul_pow] at delta
    linarith only [scaled,delta]
  have p1:0≤(D 1).re:=(pos 1 (by norm_num)).le
  have q':=mul_le_mul_of_nonneg_left q p1
  have h':=mul_le_mul_of_nonneg_right ho (sq_nonneg ‖w+1‖)
  nlinarith only [q',h']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_holomorphic_full_turn_increment_on_the_right_halfplane_has_at_every_logarithmic_position_an_inverse_quadratic_lower_bound_given_by_its_own_reference_gap
