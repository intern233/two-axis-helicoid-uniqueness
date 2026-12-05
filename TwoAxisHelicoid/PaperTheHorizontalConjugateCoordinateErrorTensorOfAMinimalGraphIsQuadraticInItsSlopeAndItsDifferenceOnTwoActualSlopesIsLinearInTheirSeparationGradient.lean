import TwoAxisHelicoid.PaperPhysicalGraphFluxIdentity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
def horizontalGraphAreaFactor(p:ℂ):ℝ:=Real.sqrt (1+‖p‖^2)
def horizontalGraphConjugateError(p v:ℂ):ℂ:=((1-(horizontalGraphAreaFactor p)⁻¹)/2) • v-((horizontalGraphAreaFactor p)⁻¹/2*inner ℝ p v) • p
theorem horizontalGraphAreaFactor_ge_one(p:ℂ):1≤horizontalGraphAreaFactor p:=by
  have h:=Real.sq_sqrt (show 0≤1+‖p‖^2 by positivity)
  have hh:=Real.sqrt_nonneg (1+‖p‖^2)
  dsimp only [horizontalGraphAreaFactor]
  nlinarith [sq_nonneg ‖p‖]
theorem horizontalGraphAreaFactor_inverse_bounds(p q:ℂ):
    |(horizontalGraphAreaFactor p)⁻¹-(horizontalGraphAreaFactor q)⁻¹|≤(‖p‖+‖q‖)*‖p-q‖/2:=by
  let a:=horizontalGraphAreaFactor p
  let b:=horizontalGraphAreaFactor q
  have ap:1≤a:=horizontalGraphAreaFactor_ge_one p
  have bp:1≤b:=horizontalGraphAreaFactor_ge_one q
  have asq:a^2=1+‖p‖^2:=Real.sq_sqrt (by positivity)
  have bsq:b^2=1+‖q‖^2:=Real.sq_sqrt (by positivity)
  have split:(a-b)*(a+b)=(‖p‖-‖q‖)*(‖p‖+‖q‖):=by nlinarith
  have diff:|a-b|≤(‖p‖+‖q‖)*‖p-q‖/2:=by
    have e:=congrArg abs split
    simp only [abs_mul,abs_of_nonneg (by linarith :0≤a+b),abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q))] at e
    have sub:=abs_norm_sub_norm_le p q
    nlinarith [mul_le_mul_of_nonneg_right sub (add_nonneg (norm_nonneg p) (norm_nonneg q)),mul_le_mul_of_nonneg_left (show 2≤a+b by linarith) (abs_nonneg (a-b))]
  change |a⁻¹-b⁻¹|≤_
  have eq:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp
  have den:1≤a*b:=by nlinarith [mul_nonneg (sub_nonneg.mpr ap) (sub_nonneg.mpr bp)]
  rw [eq,abs_div,abs_of_pos (by linarith :0<a*b),abs_sub_comm b a]
  apply le_trans _ diff
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left den (abs_nonneg (a-b))]
/-- The differential of the antiholomorphic horizontal correction has a universal Lipschitz bound proportional to the sum of the two slopes. Thus pointwise information about the positive physical height separation controls the difference of the two horizontal corrections, without any division by that separation. -/
theorem the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum
    (p q v:ℂ)(qs:‖q‖≤1):
    ‖horizontalGraphConjugateError p v-horizontalGraphConjugateError q v‖≤2*(‖p‖+‖q‖)*‖p-q‖*‖v‖:=by
  let a:=(horizontalGraphAreaFactor p)⁻¹
  let b:=(horizontalGraphAreaFactor q)⁻¹
  have ap:0≤a:=inv_nonneg.mpr (by linarith [horizontalGraphAreaFactor_ge_one p])
  have bp:0≤b:=inv_nonneg.mpr (by linarith [horizontalGraphAreaFactor_ge_one q])
  have a1:a≤1:=inv_le_one_of_one_le₀ (horizontalGraphAreaFactor_ge_one p)
  have h:=horizontalGraphAreaFactor_inverse_bounds p q
  change |a-b|≤_ at h
  have decomp:horizontalGraphConjugateError p v-horizontalGraphConjugateError q v=
      ((b-a)/2) • v-(a/2*inner ℝ p v) • (p-q)-(a/2*inner ℝ (p-q) v) • q-((a-b)/2*inner ℝ q v) • q:=by
    simp only [horizontalGraphConjugateError,a,b,inner_sub_left,smul_sub]
    module
  have est(u z:ℂ):|inner ℝ u z|≤‖u‖*‖z‖:=abs_real_inner_le_norm _ _
  have n1:‖((b-a)/2) • v‖≤((‖p‖+‖q‖)*‖p-q‖/4)*‖v‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_sub_comm b a,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg v)
  have n2:‖(a/2*inner ℝ p v) • (p-q)‖≤(‖p‖*‖v‖/2)*‖p-q‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :0≤a/2)]
    gcongr
    calc
      a/2*|inner ℝ p v|≤(1/2)* (‖p‖*‖v‖):=mul_le_mul (by linarith) (est p v) (abs_nonneg _) (by norm_num)
      _=_:=by ring
  have n3:‖(a/2*inner ℝ (p-q) v) • q‖≤(‖p-q‖*‖v‖/2)*‖q‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :0≤a/2)]
    gcongr
    have :=mul_le_mul (show a/2≤1/2 by linarith) (est (p-q) v) (abs_nonneg _) (by norm_num)
    linarith
  have n4:‖((a-b)/2*inner ℝ q v) • q‖≤((‖p‖+‖q‖)*‖p-q‖/4)*‖v‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have e:|inner ℝ q v|≤‖v‖:=by nlinarith [est q v,mul_le_mul_of_nonneg_right qs (norm_nonneg v)]
    calc
      _≤(|a-b|/2*‖v‖)*1:=mul_le_mul (mul_le_mul_of_nonneg_left e (by positivity)) qs (norm_nonneg _) (by positivity)
      _≤_:=by rw [mul_one];exact mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg v)
  rw [decomp]
  have t(A B C D:ℂ):‖A-B-C-D‖≤‖A‖+‖B‖+‖C‖+‖D‖:=by
    linarith [norm_sub_le A B,norm_sub_le (A-B) C,norm_sub_le (A-B-C) D]
  apply le_trans (t _ _ _ _)
  nlinarith [n1,n2,n3,n4,mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q)) (norm_nonneg (p-q))) (norm_nonneg v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum
