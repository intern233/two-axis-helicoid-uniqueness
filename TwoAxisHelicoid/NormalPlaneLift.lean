import TwoAxisHelicoid.ProjectedTangentVelocity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

private noncomputable def normalLiftBump : ContDiffBump (1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

/-- A smooth reciprocal used only near an aligned pair of unit normals.
It vanishes near zero, so the lifted tangent field is globally defined. -/
noncomputable def normalLiftCutoff (d : ℝ) : ℝ := normalLiftBump d * d⁻¹

theorem normalLiftCutoff_smooth : ContDiff ℝ ∞ normalLiftCutoff := by
  apply contDiff_iff_contDiffAt.mpr
  intro d
  by_cases zero : d = 0
  · subst d
    have germ : normalLiftCutoff =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1/4 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1/4)] with w hw
      have far : (1/2 : ℝ) ≤ dist w 1 := by
        rw [Real.dist_eq]
        linarith [hw.2, neg_le_abs (w-1)]
      rw [normalLiftCutoff, normalLiftBump.zero_of_le_dist far, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq germ
  · exact normalLiftBump.contDiff.contDiffAt.mul (contDiffAt_id.inv zero)

theorem normalLiftCutoff_eq_inverse {d : ℝ} (near : |d - 1| ≤ 1/4) :
    normalLiftCutoff d = d⁻¹ := by
  rw [normalLiftCutoff, normalLiftBump.one_of_mem_closedBall
    (by simpa only [mem_closedBall, Real.dist_eq, normalLiftBump] using near), one_mul]

theorem normalLiftCutoff_bound (d : ℝ) : |normalLiftCutoff d| ≤ 2 := by
  by_cases zero : normalLiftBump d = 0
  · simp only [normalLiftCutoff, zero, zero_mul, abs_zero]
    norm_num
  · have inside : d ∈ ball (1 : ℝ) (1/2) := by
      change d ∈ ball 1 normalLiftBump.rOut
      rw [← normalLiftBump.support_eq]
      exact zero
    have half : (1/2 : ℝ) < d := by
      have h : |d - 1| < 1/2 := by simpa only [mem_ball, Real.dist_eq] using inside
      linarith [(abs_lt.mp h).1]
    have positive : 0 < d := by linarith
    rw [normalLiftCutoff, abs_mul, abs_of_nonneg normalLiftBump.nonneg,
      abs_of_nonneg (inv_nonneg.mpr positive.le)]
    calc
      _ ≤ 1 * d⁻¹ := mul_le_mul_of_nonneg_right normalLiftBump.le_one (inv_nonneg.mpr positive.le)
      _ ≤ 2 := by rw [one_mul, inv_eq_one_div]; exact (div_le_iff₀ positive).mpr (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth bounded lift of vectors in the reference plane to the
moving tangent plane. Near aligned normals it is the exact right inverse
of orthogonal projection onto the reference plane. -/
noncomputable def normalPlaneLift (n₀ n : E) : E →L[ℝ] E :=
  normalLiftCutoff ⟪n₀,n⟫ • (⟪n₀,n⟫ • ContinuousLinearMap.id ℝ E -
    (ContinuousLinearMap.toSpanSingleton ℝ n₀).comp (innerSL ℝ n))

theorem normalPlaneLift_apply (n₀ n u : E) :
    normalPlaneLift n₀ n u = normalLiftCutoff ⟪n₀,n⟫ • (⟪n₀,n⟫ • u - ⟪n,u⟫ • n₀) := by
  simp only [normalPlaneLift, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply]

theorem normalPlaneLift_smooth (n₀ : E) : ContDiff ℝ ∞ (normalPlaneLift n₀) := by
  have inner : ContDiff ℝ ∞ (fun n : E => ⟪n₀,n⟫) := (innerSL ℝ n₀).contDiff
  have rank : ContDiff ℝ ∞ (fun n : E =>
      (ContinuousLinearMap.toSpanSingleton ℝ n₀).comp (innerSL ℝ n)) :=
    contDiff_const.clm_comp (innerSL ℝ (E := E)).contDiff
  exact (normalLiftCutoff_smooth.comp inner).smul ((inner.smul contDiff_const).sub rank)

theorem normalPlaneLift_tangent (n₀ n u : E) : ⟪normalPlaneLift n₀ n u,n⟫ = 0 := by
  rw [normalPlaneLift_apply, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm n u]
  ring

theorem normalPlaneLift_norm_le {n₀ n : E} (reference : ‖n₀‖ = 1) (unit : ‖n‖ = 1) :
    ‖normalPlaneLift n₀ n‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  have d : |⟪n₀,n⟫| ≤ 1 := by simpa only [reference, unit, mul_one] using abs_real_inner_le_norm n₀ n
  have nu : |⟪n,u⟫| ≤ ‖u‖ := by simpa only [unit, one_mul] using abs_real_inner_le_norm n u
  have sum := norm_sub_le (⟪n₀,n⟫ • u) (⟪n,u⟫ • n₀)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, reference, mul_one] at sum
  have inside : ‖⟪n₀,n⟫ • u - ⟪n,u⟫ • n₀‖ ≤ 2 * ‖u‖ := by
    linarith [mul_le_mul_of_nonneg_right d (norm_nonneg u)]
  rw [normalPlaneLift_apply, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 2 * ‖⟪n₀,n⟫ • u - ⟪n,u⟫ • n₀‖ :=
      mul_le_mul_of_nonneg_right (normalLiftCutoff_bound _) (norm_nonneg _)
    _ ≤ 4 * ‖u‖ := by linarith

theorem normalPlaneLift_projects_to_reference {n₀ n u : E} (reference : ‖n₀‖ = 1)
    (tangent : ⟪u,n₀⟫ = 0) (near : |⟪n₀,n⟫ - 1| ≤ 1/4) :
    projectedTangentVelocity (normalPlaneLift n₀ n u) n₀ = u := by
  have positive : 0 < ⟪n₀,n⟫ := by linarith [(abs_le.mp near).1]
  have product : normalLiftCutoff ⟪n₀,n⟫ * ⟪n₀,n⟫ = 1 := by
    rw [normalLiftCutoff_eq_inverse near, inv_mul_cancel₀ positive.ne']
  rw [projectedTangentVelocity, normalPlaneLift_apply, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, tangent, real_inner_self_eq_norm_sq, reference]
  simp only [mul_zero, one_pow, mul_one, zero_sub, mul_neg, neg_smul, sub_neg_eq_add,
    smul_sub, smul_smul]
  rw [product, one_smul]
  abel

theorem unit_normal_close_implies_lift_cutoff {n₀ n : E} (reference : ‖n₀‖ = 1)
    (near : ‖n - n₀‖ ≤ 1/4) : |⟪n₀,n⟫ - 1| ≤ 1/4 := by
  have bound := abs_real_inner_le_norm n₀ (n - n₀)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, reference, one_pow, one_mul] at bound
  exact bound.trans near

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normalLiftCutoff_smooth
#print axioms TwoAxisHelicoid.normalPlaneLift_tangent
#print axioms TwoAxisHelicoid.normalPlaneLift_norm_le
#print axioms TwoAxisHelicoid.normalPlaneLift_projects_to_reference
