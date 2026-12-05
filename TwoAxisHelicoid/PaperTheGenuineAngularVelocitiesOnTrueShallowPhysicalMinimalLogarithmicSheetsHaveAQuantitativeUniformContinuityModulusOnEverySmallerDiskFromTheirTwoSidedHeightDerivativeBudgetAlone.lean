import TwoAxisHelicoid.PaperActualSignedAngularVelocitiesOfAllShallowPhysicalMinimalGraphsHaveUniformScaleIndependentOscillationContractionOnEveryNestedLogarithmicDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_angular_velocity_oscillates_by_at_most_a_universal_geometric_factor_to_the_nth_power_on_each_four_to_the_minus_n_subdisk_of_a_true_shallow_physical_sheet
    (h:ℂ→ℝ)(a:ℂ){R:ℝ}(rp:0<R)(s:ℝ)(su:|s|=1)
    (field:∀z∈ball a R,ContDiffAt ℝ 2 h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    {l u:ℝ}(bounds:∀z∈ball a R,fderiv ℝ h z (s • I)∈Icc l u)
    (n:ℕ){p q:ℂ}(hp:p∈ball a (R/4^n))(hq:q∈ball a (R/4^n)):
    |fderiv ℝ h p (s • I)-fderiv ℝ h q (s • I)|≤angularVelocityOscillationFactor^n*(u-l):=by
  let A(z:ℂ):=fderiv ℝ h z (s • I)
  have shrink(k:ℕ):∃v w:ℝ,w-v=angularVelocityOscillationFactor^k*(u-l) ∧ ∀z∈ball a (R/4^k),A z∈Icc v w:=by
    induction k with
    | zero => exact ⟨l,u,by simp,by simpa only [pow_zero,div_one] using bounds⟩
    | succ k ih =>
      obtain ⟨v,w,width,budget⟩:=ih
      have rad:0<R/4^k:=by positivity
      have smaller:R/4^k≤R:=(div_le_self rp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤4)))
      obtain ⟨v',w',_,_,sz,bd⟩:=every_two_sided_angular_velocity_budget_for_a_true_shallow_minimal_graph_shrinks_by_one_universal_factor_on_each_fourfold_smaller_concentric_logarithmic_disk h a rad s su (fun z hz=>field _ (ball_subset_ball smaller hz)) v w budget
      refine ⟨v',w',?_,?_⟩
      · rw [sz,width,pow_succ];ring
      · convert bd using 3; rw [pow_succ,div_mul_eq_div_div]
  obtain ⟨v,w,sz,bd⟩:=shrink n
  rw [←sz]
  have pp:=bd _ hp
  have qq:=bd _ hq
  change |A p-A q|≤w-v
  exact abs_le.mpr ⟨by linarith only [pp.1,qq.2],by linarith only [pp.2,qq.1]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_angular_velocity_oscillates_by_at_most_a_universal_geometric_factor_to_the_nth_power_on_each_four_to_the_minus_n_subdisk_of_a_true_shallow_physical_sheet
