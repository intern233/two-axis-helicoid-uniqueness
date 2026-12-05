import TwoAxisHelicoid.PaperTrueSeparationOfTwoShallowOrderedMinimalLogarithmicGraphsSatisfiesUniformInteriorHarnackAboveEveryWeakSeparationFloorByPhysicalVerticalTranslation
import TwoAxisHelicoid.PaperActualSignedAngularVelocitiesOfAllShallowPhysicalMinimalGraphsHaveUniformScaleIndependentOscillationContractionOnEveryNestedLogarithmicDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_positive_gap_between_two_shallow_true_minimal_sheets_is_bounded_below_by_one_minus_the_universal_oscillation_factor_to_the_nth_power_times_the_central_gap_on_each_nested_logarithmic_subdisk
    (f g:ℂ→ℝ)(a:ℂ){R:ℝ}(rp:0<R)
    (fld:∀z∈ball a R,ContDiffAt ℝ 2 f z ∧ SublinearSepLogMinimal f z ∧ sublinearSepGradSq f z≤Real.exp (2*z.re)/4)
    (gl:∀z∈ball a R,ContDiffAt ℝ 2 g z ∧ SublinearSepLogMinimal g z ∧ sublinearSepGradSq g z≤Real.exp (2*z.re)/4)
    (ord:∀z∈ball a R,f z≤g z)(k:ℕ):
    ∀z∈ball a (R/4^k),(1-angularVelocityOscillationFactor^k)*(g a-f a)≤g z-f z:=by
  let θ:=angularVelocityOscillationFactor
  let C:=angularVelocityHarnackBound
  have cp:0<C:=lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  have big:minimalGraphSeparationHarnackConstant≤C:=le_max_right _ _
  induction k with
  | zero =>
    intro z hz
    simpa only [pow_zero,sub_self,zero_mul] using sub_nonneg.mpr (ord z (by simpa only [pow_zero,div_one] using hz))
  | succ k ih =>
    let r:=R/4^k
    let b:=(1-θ^k)*(g a-f a)
    have pr:0<r:=by dsimp only [r];positivity
    have sub:ball a r⊆ball a R:=ball_subset_ball (div_le_self rp.le (one_le_pow₀ (by norm_num)))
    have oo:2*(r/2)=r:=by ring
    intro z hz
    have inner:z∈ball a ((r/2)/2):=by
      convert hz using 2
      dsimp only [r];rw [pow_succ];ring
    have iz:z∈ball a r:=ball_subset_ball (by linarith : (r/2)/2≤r) inner
    have hb:=( the_actual_separation_of_any_two_true_shallow_minimal_logarithmic_sheets_obeys_the_uniform_harnack_inequality_above_any_signed_weak_floor f g a (half_pos pr) b (fun w hw=>fld _ (sub (oo ▸ hw))) (fun w hw=>gl _ (sub (oo ▸ hw))) (fun w hw=>ih _ (show w∈ball a r from oo ▸ hw)) (mem_ball_self (by positivity)) inner)
    have mk:g a-f a-b≤C*(g z-f z-b):=hb.trans (mul_le_mul_of_nonneg_right big (sub_nonneg.mpr (ih _ iz)))
    have lower:(g a-f a-b)/C≤g z-f z-b:=(div_le_iff₀ cp).mpr (by simpa only [mul_comm C _] using mk)
    have id:(1-θ^(k+1))*(g a-f a)=b+(g a-f a-b)/C:=by
      dsimp only [θ,b,angularVelocityOscillationFactor,C]
      rw [pow_succ];ring
    rw [id]
    linarith only [lower]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_positive_gap_between_two_shallow_true_minimal_sheets_is_bounded_below_by_one_minus_the_universal_oscillation_factor_to_the_nth_power_times_the_central_gap_on_each_nested_logarithmic_subdisk
