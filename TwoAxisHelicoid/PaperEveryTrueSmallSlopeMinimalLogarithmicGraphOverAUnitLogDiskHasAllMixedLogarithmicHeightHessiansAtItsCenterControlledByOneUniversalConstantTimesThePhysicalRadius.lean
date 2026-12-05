import TwoAxisHelicoid.PaperTheMixedCartesianHessianOfAGenuineSmallSlopeMinimalGraphIsControlledAtItsCenterInEveryPairOfDirectionsByTheRadiusOfItsActualGraphDisk
import TwoAxisHelicoid.PaperTheFirstAndMixedSecondLogarithmicJetsOfAnyPhysicalHeightGraphAreTheExactCartesianBranchJetsUnderItsExponentialProjection
import TwoAxisHelicoid.LogarithmicGraphRegularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem the_actual_mixed_logarithmic_height_hessian_of_any_minimal_logarithmic_graph_is_bounded_by_one_universal_constant_times_the_physical_radius_on_each_unit_log_disk {u:ℂ→ℝ}{a:ℂ}
    (smooth:∀z∈ball a 1,ContDiffAt ℝ ∞ u z)
    (minimal:∀z∈ball a 1,coordinateMeanCurvature (logarithmicGraph u) z=0)
    (slope:∀d:ℂ,|fderiv ℝ u a d|≤(Real.exp a.re/4)*‖d‖):
    ∀b c:ℂ,‖b‖≤1 → ‖c‖≤1 → |fderiv ℝ (fun z=>fderiv ℝ u z c) a b|≤90000*Real.exp a.re:=by
  let r:=‖Complex.exp a‖
  have rp:0<r:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
  let v:=u ∘ logarithmicGraphBranch a
  have data:=logarithmic_minimal_graph_cartesian_branch smooth minimal
  have z0:(0:ℂ)∈ball 0 (r/2):=mem_ball_self (half_pos rp)
  have sv(z:ℂ)(hz:z∈ball 0 (r/2)):ContDiffAt ℝ ∞ v z:=(data _ hz).1
  have mv(z:ℂ)(hz:z∈ball 0 (r/2)):MinimalGraphEquation v z:=(data _ hz).2.1
  have near:u=ᶠ[𝓝 a] fun z=>v (Complex.exp z-Complex.exp a):=by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one : a∈ball a 1)] with z hz
    change u z=u (logarithmicGraphBranch a _)
    rw [sublinear_sep_branch_exp hz]
  obtain ⟨first,second⟩:=a_height_germ_in_exponential_projection_coordinates_has_the_exact_first_and_mixed_second_logarithmic_derivatives_of_its_cartesian_branch (sv _ z0) near
  have cart(d:ℂ):|fderiv ℝ v 0 d|≤‖d‖/4:=by
    have eq:=first (d/Complex.exp a)
    rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _)] at eq
    rw [←eq]
    apply (slope _).trans
    rw [norm_div,←Complex.norm_exp]
    change r/4*(‖d‖/r)≤‖d‖/4
    field_simp
    exact le_rfl
  have small:(fderiv ℝ v 0 1)^2+(fderiv ℝ v 0 I)^2≤1/4:=by
    have e₁:=cart 1
    have e₂:=cart I
    rw [norm_one] at e₁
    rw [Complex.norm_I] at e₂
    nlinarith only [sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4) |>.mpr e₁,sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4) |>.mpr e₂,sq_abs (fderiv ℝ v 0 1),sq_abs (fderiv ℝ v 0 I)]
  intro b c bb cc
  have normB(t:ℂ)(ht:‖t‖≤1):‖t*Complex.exp a‖≤r:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right ht rp.le).trans_eq (one_mul _)
  have mixed:=a_minimal_graph_over_a_true_cartesian_disk_has_every_mixed_second_directional_derivative_bounded_in_terms_of_the_disk_radius_even_for_different_directions (half_pos rp) sv mv small rp _ _ (normB b bb) (normB c cc)
  have ca:=cart (c*(b*Complex.exp a))
  have bd:‖c*(b*Complex.exp a)‖≤r:=by rw [norm_mul];exact (mul_le_mul cc (normB b bb) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [second,←Complex.norm_exp]
  apply (abs_add_le _ _).trans
  change _≤90000*r
  have ar:2*(7*(3072/(r/2)))*r^2=86016*r:=by field_simp;ring
  rw [ar] at mixed
  linarith only [mixed,ca,bd,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_mixed_logarithmic_height_hessian_of_any_minimal_logarithmic_graph_is_bounded_by_one_universal_constant_times_the_physical_radius_on_each_unit_log_disk
