import TwoAxisHelicoid.PaperTheActualHerglotzBoundaryProbabilityOnTheUnitDiskRecoversTheEntireHolomorphicFunctionUpToItsSingleImaginaryConstant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
def rightHerglotzCayley(z:ℂ):ℂ:=(1+z)/(1-z)
def diskHerglotzCayley(w:ℂ):ℂ:=(w-1)/(w+1)
theorem rightHerglotzCayley_re(z:ℂ):(rightHerglotzCayley z).re=(1-‖z‖^2)/Complex.normSq (1-z):=by
  rw [rightHerglotzCayley,Complex.div_re,Complex.sq_norm]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub,Complex.normSq_apply]
  ring
theorem diskHerglotzCayley_mem {w:ℂ}(hw:0<w.re):diskHerglotzCayley w∈ball (0:ℂ) 1:=by
  have p:0<‖w+1‖:=by
    apply norm_pos_iff.mpr
    intro e
    have rr:=congrArg Complex.re e
    simp at rr
    linarith
  rw [mem_ball_zero_iff,diskHerglotzCayley,norm_div,div_lt_one p]
  have sq:‖w-1‖^2<‖w+1‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,add_zero,sub_zero]
    linarith
  nlinarith [norm_nonneg (w-1)]
theorem rightHerglotzCayley_disk_inverse {w:ℂ}(hw:0<w.re):rightHerglotzCayley (diskHerglotzCayley w)=w:=by
  have ne:w+1≠0:=by
    intro e
    have rr:=congrArg Complex.re e
    simp at rr
    linarith
  unfold rightHerglotzCayley diskHerglotzCayley
  field_simp
  ring
def herglotzBoundaryPoint(t:HerglotzAngle):ℂ:=circleMap 0 1 (t:ℝ)
def herglotzBoundaryHeight(t:HerglotzAngle):ℝ:=(rightHerglotzCayley (herglotzBoundaryPoint t)).im
/-- An actual unit-boundary kernel is the affine atom exactly at the distinguished Cayley pole. Everywhere else it is the normalized real-boundary Cauchy kernel. -/
theorem angular_herglotz_kernel_on_the_right_halfplane_is_exactly_the_affine_atom_or_the_normalized_boundary_cauchy_kernel
    {w:ℂ}(hw:0<w.re)(t:HerglotzAngle):
    angularHerglotzKernel (diskHerglotzCayley w) t=if herglotzBoundaryPoint t=1 then w else
      ((1+(herglotzBoundaryHeight t)^2:ℝ):ℂ)/(w-(herglotzBoundaryHeight t:ℂ)*I)-(herglotzBoundaryHeight t:ℂ)*I:=by
  let u:=herglotzBoundaryPoint t
  have unit:‖u‖=1:=by simp [u,herglotzBoundaryPoint,circleMap]
  have ue:u≠diskHerglotzCayley w:=by
    intro e
    have :=mem_ball_zero_iff.mp (diskHerglotzCayley_mem hw)
    rw [←e,unit] at this
    linarith
  simp only [angularHerglotzKernel,herglotzRieszKernel_def,sub_zero]
  change (u+diskHerglotzCayley w)/(u-diskHerglotzCayley w)=_
  by_cases pole:u=1
  · simp only [show herglotzBoundaryPoint t=1 from pole,ite_true,pole]
    exact rightHerglotzCayley_disk_inverse hw
  · simp only [show ¬herglotzBoundaryPoint t=1 from pole,ite_false]
    let s:=herglotzBoundaryHeight t
    have boundary:rightHerglotzCayley u=(s:ℂ)*I:=by
      apply Complex.ext
      · simp [rightHerglotzCayley_re,unit,Complex.mul_re]
      · simp [s,u,herglotzBoundaryHeight,Complex.mul_im]
    have wn:w+1≠0:=by
      intro e
      have rr:=congrArg Complex.re e
      simp at rr
      linarith
    have wi:w-(s:ℂ)*I≠0:=by
      intro e
      have rr:=congrArg Complex.re e
      simp [Complex.mul_re] at rr
      linarith
    have un:1-u≠0:=sub_ne_zero.mpr (Ne.symm pole)
    have rel:1+u=(s:ℂ)*I*(1-u):=(div_eq_iff un).mp boundary
    change (u+diskHerglotzCayley w)/(u-diskHerglotzCayley w)=((1+s^2:ℝ):ℂ)/(w-(s:ℂ)*I)-(s:ℂ)*I
    have den:u-diskHerglotzCayley w≠0:=sub_ne_zero.mpr ue
    have dz:diskHerglotzCayley w*(w+1)=w-1:=by simp [diskHerglotzCayley,wn]
    push_cast
    have cand:(1+(s:ℂ)^2)/(w-(s:ℂ)*I)-(s:ℂ)*I=(1-(s:ℂ)*I*w)/(w-(s:ℂ)*I):=by
      field_simp [wi]
      linear_combination (s:ℂ)^2*Complex.I_sq
    rw [cand]
    apply (div_eq_div_iff den wi).2
    linear_combination (w-1)*rel + (1-(s:ℂ)*I)*dz
/-- Every positive holomorphic function on the entire right halfplane has one genuine boundary probability representing all of its complex values. -/
theorem every_positive_holomorphic_right_halfplane_function_has_one_actual_boundary_probability_recovering_all_its_complex_values
    (G:ℂ→ℂ)(an:AnalyticOnNhd ℂ G {w|0<w.re})(pos:∀w,0<w.re→0<(G w).re):
    ∃μ:ProbabilityMeasure HerglotzAngle,∀w,0<w.re→G w=((G 1).im:ℂ)*I+((G 1).re:ℂ)*(∫t,angularHerglotzKernel (diskHerglotzCayley w) t ∂(μ:Measure HerglotzAngle)):=by
  have rn(z:ℂ)(hz:z∈ball (0:ℂ) 1):1-z≠0:=by
    intro ne
    have :=mem_ball_zero_iff.mp hz
    rw [←sub_eq_zero.mp ne] at this
    simp at this
  have rp(z:ℂ)(hz:z∈ball (0:ℂ) 1):0<(rightHerglotzCayley z).re:=by
    rw [rightHerglotzCayley_re]
    exact div_pos (by nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]) (Complex.normSq_pos.mpr (rn z hz))
  have a:AnalyticOnNhd ℂ (G∘rightHerglotzCayley) (ball (0:ℂ) 1):=by
    intro z hz
    exact (an _ (rp z hz)).comp ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (rn z hz))
  obtain ⟨μ,rep⟩:=every_positive_holomorphic_function_on_the_full_unit_disk_has_a_single_actual_herglotz_boundary_probability_recovering_its_full_complex_values _ a (fun z hz=>pos _ (rp z hz))
  refine ⟨μ,fun w hw=>?_⟩
  simpa only [Function.comp_apply,rightHerglotzCayley_disk_inverse hw,show rightHerglotzCayley 0=1 by simp [rightHerglotzCayley]] using rep _ (diskHerglotzCayley_mem hw)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_herglotz_kernel_on_the_right_halfplane_is_exactly_the_affine_atom_or_the_normalized_boundary_cauchy_kernel
#print axioms TwoAxisHelicoid.Paper.every_positive_holomorphic_right_halfplane_function_has_one_actual_boundary_probability_recovering_all_its_complex_values
