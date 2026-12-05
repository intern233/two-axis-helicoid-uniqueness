import TwoAxisHelicoid.PaperOnAnyActualShallowCartesianMinimalGraphDiskTheTrueGaussDerivativeInItsDominantHorizontalCoordinateIsBoundedLinearlyByItsSlopeSupremumDividedByThePhysicalRadius
import TwoAxisHelicoid.PaperOnTheActualLogarithmicProjectionTheHorizontalConjugateCorrectionAndItsOneTurnDifferenceAreControlledByTheTruePhysicalSlopesAndTrueSeparationGradient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ComplexConjugate ContDiff
/-- In unscaled spatial log coordinates the Cauchy--Riemann defect costs the
cube of the slope supremum, even though the graph projection is not itself
an isothermal chart. The loss of radius cancels the spatial log derivative. -/
theorem on_each_true_cartesian_graph_disk_of_one_eighth_the_projection_radius_the_actual_logarithmic_gauss_field_has_linear_gradient_and_cubic_cauchy_riemann_error
    (G Q:ℂ→ℂ)(h:ℂ→ℝ){z:ℂ}{M:ℝ}(rp:0<‖Q z‖)(small:M≤1/3)
    (dq:DifferentiableAt ℝ Q z)(logDer:∀v:ℂ,fderiv ℝ Q z v=v*Q z)
    (smooth:∀w∈ball (Q z) (‖Q z‖/8),ContDiffAt ℝ ∞ h w)
    (minimal:∀w∈ball (Q z) (‖Q z‖/8),MinimalGraphEquation h w)
    (slopes:∀w∈ball (Q z) (‖Q z‖/8),‖utsMgGrad h w‖≤M)
    (identity:G=ᶠ[𝓝 z](fun w=>conj (utsMgGauss (utsMgGrad h (Q w))))):
    DifferentiableAt ℝ G z ∧ ‖fderiv ℝ G z‖≤4096*M ∧
      ‖I*fderiv ℝ G z 1-fderiv ℝ G z I‖≤8192*M^3:=by
  let f:=fun w=>conj (utsMgGauss (utsMgGrad h w))
  let p:=utsMgGrad h (Q z)
  have r':0<‖Q z‖/8:=by positivity
  obtain ⟨c,cut,df,read⟩:=on_a_cartesian_minimal_graph_disk_the_actual_stereographic_normal_has_a_complex_differential_factor_for_its_dominant_horizontal_form_bounded_by_the_slope_supremum_over_radius h r' small smooth minimal slopes
  have dg:=((df.hasFDerivAt.comp z dq.hasFDerivAt).congr_of_eventuallyEq identity)
  have law(v:ℂ):fderiv ℝ G z v=(v*Q z-horizontalGraphConjugateError p (v*Q z))*c:=by
    rw [dg.fderiv,ContinuousLinearMap.comp_apply,logDer,read,dominantHorizontalGraphForm_apply]
  have ps:‖p‖≤M:=slopes _ (mem_ball_self r')
  have mp:0≤M:=(norm_nonneg p).trans ps
  have mult:‖c‖*‖Q z‖≤2048*M:=by
    rw [div_div_eq_mul_div,le_div_iff₀ rp] at cut
    linarith only [cut]
  have err(v:ℂ):‖horizontalGraphConjugateError p (v*Q z)‖≤2*M^2*(‖v‖*‖Q z‖):=by
    apply (the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound _ _).trans
    rw [norm_mul]
    gcongr
  refine ⟨dg.differentiableAt,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_,?_⟩
  · intro v
    rw [law,norm_mul]
    have tiny:2*M^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0≤1/3+M by linarith only [mp]),sq_nonneg M]
    have d:=norm_sub_le (v*Q z) (horizontalGraphConjugateError p (v*Q z))
    rw [norm_mul] at d
    have b:=mul_le_mul_of_nonneg_right tiny (mul_nonneg (norm_nonneg v) rp.le)
    have zc:‖v*Q z-horizontalGraphConjugateError p (v*Q z)‖≤2*(‖v‖*‖Q z‖):=by linarith only [d,err v,b]
    nlinarith only [mul_le_mul_of_nonneg_right zc (norm_nonneg c),mul_le_mul_of_nonneg_right mult (norm_nonneg v)]
  · rw [law 1,law I,one_mul]
    let A:=horizontalGraphConjugateError p (Q z)
    let B:=horizontalGraphConjugateError p (I*Q z)
    have eq:I*((Q z-A)*c)-(I*Q z-B)*c=(B-I*A)*c:=by ring
    rw [eq,norm_mul]
    have d:=norm_sub_le B (I*A)
    rw [norm_mul,norm_I,one_mul] at d
    have a:=err 1
    have b:=err I
    simp only [one_mul,norm_one,norm_I] at a b
    have both:‖B-I*A‖≤4*M^2*‖Q z‖:=by dsimp only [A,B] at d ⊢;linarith only [d,a,b]
    nlinarith only [mul_le_mul_of_nonneg_right both (norm_nonneg c),mul_le_mul_of_nonneg_right mult (sq_nonneg M)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_true_cartesian_graph_disk_of_one_eighth_the_projection_radius_the_actual_logarithmic_gauss_field_has_linear_gradient_and_cubic_cauchy_riemann_error
