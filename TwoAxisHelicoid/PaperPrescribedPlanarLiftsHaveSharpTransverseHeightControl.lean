import TwoAxisHelicoid.PaperRadialLiftProjectionInNearlyConstantGaussDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Integration of the true lifted tangent field gives exact planar displacement
and bounds the signed height error by its actual tilt times path scale. -/
theorem a_lifted_planar_segment_has_exact_projection_and_tilt_controlled_height
    {Z V:ℝ→E3}{m u:E3}(mu:‖m‖=1)(vu:∀t∈Icc (0:ℝ) 1,‖V t‖=1)
    (tangent:inner ℝ u m=0){η:ℝ}(small:η≤1/4)
    (close:∀t∈Icc (0:ℝ) 1,‖V t-m‖≤η)
    (der:∀t∈Icc (0:ℝ) 1,HasDerivAt Z (normalPlaneLift m (V t) u) t):
    fixedNormalProjection m (Z 1-Z 0)=u ∧ |inner ℝ m (Z 1-Z 0)|≤4*η*‖u‖:=by
  refine ⟨radial_lift_displacement_projects_exactly mu tangent der (fun t ht=>(close t ht).trans small),?_⟩
  let h:=fun t=>inner ℝ m (Z t)
  let v:=fun t=>normalPlaneLift m (V t) u
  have hd(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt h (inner ℝ m (v t)) t:=
    (innerSL ℝ m).hasFDerivAt.comp_hasDerivAt t (der t ht)
  have speed(t:ℝ)(ht:t∈Ico (0:ℝ) 1):‖inner ℝ m (v t)‖≤4*η*‖u‖:=by
    have mem:=Ico_subset_Icc_self ht
    have along:inner ℝ (V t) (v t)=0:=(real_inner_comm _ _).trans (normalPlaneLift_tangent m (V t) u)
    have normv:‖v t‖≤4*‖u‖:=((normalPlaneLift m (V t)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le mu (vu t mem)) (norm_nonneg _))
    rw [Real.norm_eq_abs,show inner ℝ m (v t)=inner ℝ (m-V t) (v t) by rw [inner_sub_left,along,sub_zero]]
    calc |inner ℝ (m-V t) (v t)|≤‖m-V t‖*‖v t‖:=abs_real_inner_le_norm _ _
         _≤η*(4*‖u‖):=mul_le_mul (by simpa only [norm_sub_rev] using close t mem) normv (norm_nonneg _) ((norm_nonneg _).trans (close t mem))
         _=4*η*‖u‖:=by ring
  have b:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(hd t ht).hasDerivWithinAt) speed 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [h,inner_sub_right,Real.norm_eq_abs,sub_zero,mul_one] using b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_lifted_planar_segment_has_exact_projection_and_tilt_controlled_height
