import TwoAxisHelicoid.PaperThePositiveRealPartOnEachInteriorCircleOfAHolomorphicDiskProducesAnActualNormalizedRadialProbabilityMeasureOnOneFixedCompactIntervalOfAngles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
open scoped Topology ENNReal BigOperators NNReal
/-- The unit boundary kernel in the fixed compact angular parameter. -/
def angularHerglotzKernel (z:ℂ)(t:HerglotzAngle):ℂ:=herglotzRieszKernel 0 z (circleMap 0 1 (t:ℝ))

theorem continuous_angularHerglotzKernel {z:ℂ}(hz:z∈ball (0:ℂ) 1):
    Continuous (angularHerglotzKernel z):=by
  let γ:HerglotzAngle→ℂ:=fun t=>circleMap 0 1 (t:ℝ)
  have cc:Continuous γ:=(continuous_circleMap 0 1).comp continuous_subtype_val
  have unit(t:HerglotzAngle):‖γ t‖=1:=by simp [γ,circleMap]
  have ne(t:HerglotzAngle):γ t-z≠0:=by
    intro e
    have a:=mem_ball_zero_iff.mp hz
    rw [←sub_eq_zero.mp e,unit] at a
    exact a.false
  exact ((cc.add (continuous_const (y:=z))).div (cc.sub continuous_const) ne).congr (fun t=>by simp [angularHerglotzKernel,herglotzRieszKernel,γ])

/-- The exact radial measures satisfy the Poisson formula with a test depending only on the interior point, not on the radial exhaustion parameter. -/
theorem every_positive_holomorphic_disk_has_on_each_interior_radius_an_actual_probability_measure_representing_its_real_part_on_the_whole_rescaled_disk_by_fixed_unit_poisson_kernels
    (F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F (ball (0:ℂ) 1))(positive:∀z∈ball (0:ℂ) 1,0<(F z).re)
    {r:ℝ}(rp:0<r)(r1:r<1):
    ∃μ:ProbabilityMeasure HerglotzAngle,∀z∈ball (0:ℂ) 1,(F ((r:ℂ)*z)).re=(F 0).re*(∫t,(angularHerglotzKernel z t).re ∂(μ:Measure HerglotzAngle)):=by
  obtain ⟨μ,law⟩:=one_positive_holomorphic_disk_has_on_every_interior_radius_a_genuine_radial_herglotz_probability_measure_on_the_fixed_compact_angle_space F an positive rp r1
  refine ⟨μ,?_⟩
  intro z hz
  let G(w:ℂ):ℝ:=(F ((r:ℂ)*w)).re
  have harm:HarmonicOnNhd G (closedBall 0 1):=by
    intro w hw
    have inc:(r:ℂ)*w∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      exact (mul_le_of_le_one_right rp.le (mem_closedBall_zero_iff.mp hw)).trans_lt r1
    exact ((an _ inc).comp (f:=fun w:ℂ=>(r:ℂ)*w) (x:=w) (analyticAt_const.mul analyticAt_id)).harmonicAt_re
  have h:=harm.circleAverage_re_herglotzRieszKernel_smul hz
  have scal(t:HerglotzAngle):(r:ℂ)*circleMap 0 1 (t:ℝ)=circleMap 0 r (t:ℝ):=by simp [circleMap]
  let k(t:HerglotzAngle):ℝ:=(angularHerglotzKernel z t).re
  let b(t:HerglotzAngle):ℝ:=(F (circleMap 0 r (t:ℝ))).re
  let A:ℝ:=(F 0).re
  have ap:0<A:=positive 0 (mem_ball_self (by norm_num))
  have area:2*Real.pi≠0:=by positivity
  have back:Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • G) 0 1=(2*Real.pi)⁻¹*(∫t:HerglotzAngle,k t*b t):=by
    rw [physical_circle_average_as_integral_on_one_compact_angle_interval,smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact .of_forall (fun t=>by change k t*(F ((r:ℂ)*circleMap 0 1 (t:ℝ))).re=k t*b t; rw [scal])
  rw [back] at h
  change G z=A*(∫t,k t ∂(μ:Measure HerglotzAngle))
  rw [←h,law k]
  calc (2*Real.pi)⁻¹*(∫t:HerglotzAngle,k t*b t)=∫t:HerglotzAngle,(2*Real.pi)⁻¹*(k t*b t):=(integral_const_mul _ _).symm
       _=∫t:HerglotzAngle,A*((b t/((2*Real.pi)*A))*k t):=by
         apply integral_congr_ae
         exact .of_forall (fun t=>by field_simp)
       _=_:=integral_const_mul _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_angularHerglotzKernel
#print axioms TwoAxisHelicoid.Paper.every_positive_holomorphic_disk_has_on_each_interior_radius_an_actual_probability_measure_representing_its_real_part_on_the_whole_rescaled_disk_by_fixed_unit_poisson_kernels
