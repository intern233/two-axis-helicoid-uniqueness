import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfAPhysicalLogarithmicHeightAndItsFullTurnDifferenceHaveSquaredNormExactlyTheNormalizedLogarithmicGradientSquaredDividedByTheSquaredExponentialRadius
import TwoAxisHelicoid.PaperTheTrueFullGradientOfTheSeparationOfAnyTwoOrderedSmallSlopeLogarithmicMinimalGraphsIsPointwiseBoundedByAUniversalConstantTimesTheirPositiveHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius (h₁ h₂:ℂ→ℝ){R:ℝ}(rp:0<R)(z:ℂ):
    let f:=fun w=>h₁ w/R
    let g:=fun w=>h₂ w/R
    (∀h∈({f,g}:Set (ℂ→ℝ)),∀w∈ball z 1,ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ sublinearSepGradSq h w≤Real.exp (2*w.re)/4) →
    (∀w∈ball z 1,f w<g w) →
    ‖materialCartesianSlopeOfLogHeight h₂ R z-materialCartesianSlopeOfLogHeight h₁ R z‖≤
      2*sublinearSepSheetGradientConstant*(g z-f z)/Real.exp z.re:=by
  intro f g field ord
  have center:z∈ball z 1:=mem_ball_self zero_lt_one
  have dif(h:ℂ→ℝ)(d:DifferentiableAt ℝ (fun w=>h w/R) z):DifferentiableAt ℝ h z:=by
    have e:(fun w=>h w/R*R)=h:=funext fun w=>div_mul_cancel₀ _ rp.ne'
    exact e ▸ d.mul_const R
  have d₁:=dif h₁ ((field f (by simp) z center).1.differentiableAt (by simp))
  have d₂:=dif h₂ ((field g (by simp) z center).1.differentiableAt (by simp))
  have est:=the_logarithmic_gradient_of_an_ordered_minimal_graph_separation_on_a_true_unit_log_disk_is_linearly_controlled_by_the_actual_height_difference_at_its_center field ord
  have id:=(the_genuine_material_cartesian_slope_of_a_height_difference_is_the_difference_of_the_two_genuine_cartesian_slopes rp z d₂ d₁).symm
  rw [id]
  let w:=fun a=>h₂ a-h₁ a
  have eq:(fun a=>w a/R)=(fun a=>g a-f a):=by funext a;dsimp only [w,g,f];ring
  have ds:DifferentiableAt ℝ w z:=d₂.sub d₁
  have norm:‖materialCartesianSlopeOfLogHeight w R z‖^2=sublinearSepGradSq (fun a=>g a-f a) z/(Real.exp z.re)^2:=by rw [the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius rp z ds,eq]
  change ‖materialCartesianSlopeOfLogHeight w R z‖≤_
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) sublinearSepSheetGradientConstant_pos.le) (sub_nonneg.mpr (ord z center).le)) (Real.exp_pos _).le)).mp
  rw [norm,div_pow];exact div_le_div_of_nonneg_right est (sq_nonneg _)

theorem a_linear_normalized_log_height_gradient_bound_gives_a_true_cartesian_slope_bound_at_the_actual_horizontal_radius (h:ℂ→ℝ){R K:ℝ}(rp:0<R)(kp:0≤K)(z:ℂ)
    (dh:DifferentiableAt ℝ (fun w=>h w/R) z)(pos:0≤h z/R)
    (grad:∀v:ℂ,|fderiv ℝ (fun w=>h w/R) z v|≤K*(h z/R)*‖v‖):
    ‖materialCartesianSlopeOfLogHeight h R z‖≤2*K*(h z/R)/Real.exp z.re:=by
  have e:(fun w=>h w/R*R)=h:=funext fun w=>div_mul_cancel₀ _ rp.ne'
  have dh':DifferentiableAt ℝ h z:=e ▸ dh.mul_const R
  have kz:=mul_nonneg kp pos
  have step(v:ℂ)(one:‖v‖=1):(fderiv ℝ (fun w=>h w/R) z v)^2≤(K*(h z/R))^2:=by
    have h':|fderiv ℝ (fun w=>h w/R) z v|≤K*(h z/R):=by simpa only [one,mul_one] using grad v
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) kz).mpr h'
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (by linarith only [kz]:0≤2*K*(h z/R)) (Real.exp_pos _).le)).mp
  rw [the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius rp z dh',div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold sublinearSepGradSq
  nlinarith only [step 1 norm_one,step I Complex.norm_I,sq_nonneg (K*(h z/R))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius
#print axioms TwoAxisHelicoid.Paper.a_linear_normalized_log_height_gradient_bound_gives_a_true_cartesian_slope_bound_at_the_actual_horizontal_radius
