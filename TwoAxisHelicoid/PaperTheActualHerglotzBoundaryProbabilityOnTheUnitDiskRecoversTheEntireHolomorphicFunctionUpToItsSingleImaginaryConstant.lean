import TwoAxisHelicoid.PaperEveryPositiveHolomorphicFunctionOnTheTrueOpenUnitDiskHasAnActualBoundaryProbabilityMeasureRepresentingItsRealPartSimultaneouslyAtEveryInteriorPoint
import Mathlib.Analysis.Complex.OpenMapping
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- Integrating the actual boundary kernel against any finite probability gives a holomorphic function of the pole in the entire open disk. -/
theorem holomorphic_angular_herglotz_integral_of_any_actual_boundary_probability
    (μ:ProbabilityMeasure HerglotzAngle):DifferentiableOn ℂ (fun z=>∫t,angularHerglotzKernel z t ∂(μ:Measure HerglotzAngle)) (ball (0:ℂ) 1):=by
  intro z hz
  let γ:HerglotzAngle→ℂ:=fun t=>circleMap 0 1 (t:ℝ)
  have cc:Continuous γ:=(continuous_circleMap 0 1).comp continuous_subtype_val
  have unit(t:HerglotzAngle):‖γ t‖=1:=by simp [γ,circleMap]
  let d:ℝ:=(1-‖z‖)/2
  have dp:0<d:=by dsimp only [d];linarith [mem_ball_zero_iff.mp hz]
  have sep(w:ℂ)(hw:w∈ball z d)(t:HerglotzAngle):d≤‖γ t-w‖:=by
    have h:=norm_sub_norm_le (γ t) w
    rw [unit] at h
    have h':=norm_sub_norm_le w z
    have hw':‖w-z‖<d:=by simpa only [mem_ball,dist_eq_norm] using hw
    dsimp only [d] at *
    linarith
  have ne(w:ℂ)(hw:w∈ball z d)(t:HerglotzAngle):γ t-w≠0:=norm_pos_iff.mp (dp.trans_le (sep w hw t))
  have dw(w:ℂ)(hw:w∈ball z d):w∈ball (0:ℂ) 1:=by
    have hw':‖w-z‖<d:=by simpa only [mem_ball,dist_eq_norm] using hw
    apply mem_ball_zero_iff.mpr
    dsimp only [d] at hw'
    linarith [norm_sub_norm_le w z,mem_ball_zero_iff.mp hz]
  have int:Integrable (angularHerglotzKernel z) (μ:Measure HerglotzAngle):=(continuous_angularHerglotzKernel hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D(w:ℂ)(t:HerglotzAngle):ℂ:=2*(γ t)/(γ t-w)^2
  have dc:Continuous (D z):=(continuous_const.mul cc).div ((cc.sub continuous_const).pow 2) (fun t=>pow_ne_zero _ (ne z (mem_ball_self dp) t))
  apply DifferentiableAt.differentiableWithinAt
  apply HasDerivAt.differentiableAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=D) (bound:=fun _=>2/d^2) (ball_mem_nhds z dp) ?_ int dc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ball_mem_nhds z dp] with w hw
    exact (continuous_angularHerglotzKernel (dw w hw)).aestronglyMeasurable
  · filter_upwards with t w hw
    simp only [D,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,unit,mul_one]
    gcongr
    exact sep w hw t
  · filter_upwards with t w hw
    have der:=((hasDerivAt_id' w).const_add (γ t)).div ((hasDerivAt_id' w).const_sub (γ t)) (ne w hw t)
    simpa [angularHerglotzKernel,herglotzRieszKernel_def,D,γ,sub_zero,sub_sub,←two_mul,Pi.div_def] using der
/-- The same boundary probability simultaneously recovers the complete complex function, including its genuine harmonic conjugate, up to the uniquely normalized imaginary value at zero. -/
theorem every_positive_holomorphic_function_on_the_full_unit_disk_has_a_single_actual_herglotz_boundary_probability_recovering_its_full_complex_values
    (F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F (ball (0:ℂ) 1))(positive:∀z∈ball (0:ℂ) 1,0<(F z).re):
    ∃μ:ProbabilityMeasure HerglotzAngle,∀z∈ball (0:ℂ) 1,F z=(((F 0).im:ℂ)*I+((F 0).re:ℂ)*(∫t,angularHerglotzKernel z t ∂(μ:Measure HerglotzAngle))) :=by
  obtain ⟨μ,rep⟩:=every_positive_holomorphic_function_on_the_full_unit_disk_has_one_actual_probability_measure_representing_its_real_part_on_the_entire_disk F an positive
  refine ⟨μ,?_⟩
  let L:ℂ→ℂ:=fun z=>∫t,angularHerglotzKernel z t ∂(μ:Measure HerglotzAngle)
  let H:ℂ→ℂ:=fun z=>F z-(((F 0).im:ℂ)*I+((F 0).re:ℂ)*L z)
  have hol:DifferentiableOn ℂ H (ball (0:ℂ) 1):=an.differentiableOn.sub ((differentiableOn_const _).add ((differentiableOn_const _).mul (holomorphic_angular_herglotz_integral_of_any_actual_boundary_probability μ)))
  have vanish(z:ℂ)(hz:z∈ball (0:ℂ) 1):(H z).re=0:=by
    have int:Integrable (angularHerglotzKernel z) (μ:Measure HerglotzAngle):=(continuous_angularHerglotzKernel hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ext: (L z).re=∫t,(angularHerglotzKernel z t).re ∂(μ:Measure HerglotzAngle):=(integral_re int).symm
    simp [H,Complex.mul_re,ext,rep z hz]
  have z0:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self (by norm_num)
  have normal(t:HerglotzAngle):angularHerglotzKernel 0 t=1:=by
    have ne:circleMap (0:ℂ) 1 (t:ℝ)≠0:=by
      apply norm_pos_iff.mp
      simp [circleMap]
    simp [angularHerglotzKernel,herglotzRieszKernel_def,ne]
  have nz:H 0=0:=by
    have L0:L 0=1:=by simp [L,normal]
    simp only [H,L0,mul_one]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have a:=hol.analyticOnNhd isOpen_ball
  obtain germ|onto:=(a 0 z0).eventually_constant_or_nhds_le_map_nhds
  · have const:EqOn H (fun _=>H 0) (ball (0:ℂ) 1):=a.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (convex_ball _ _).isPreconnected z0 (germ.filter_mono nhdsWithin_le_nhds).frequently
    exact fun z hz=>sub_eq_zero.mp ((const hz).trans nz)
  · have img:H '' ball (0:ℂ) 1∈𝓝 (H 0):=onto (image_mem_map (isOpen_ball.mem_nhds z0))
    obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp img
    have hb:((ε/2:ℝ):ℂ)∈ball (H 0) ε:=by rw [nz,mem_ball_zero_iff];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ep)];linarith
    obtain ⟨z,hz,ze⟩:=sub hb
    have h:=vanish z hz
    rw [ze] at h
    simp at h
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphic_angular_herglotz_integral_of_any_actual_boundary_probability
#print axioms TwoAxisHelicoid.Paper.every_positive_holomorphic_function_on_the_full_unit_disk_has_a_single_actual_herglotz_boundary_probability_recovering_its_full_complex_values
