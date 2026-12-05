import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
open scoped Topology ENNReal BigOperators NNReal
/-- A fixed compact angular parameter for the Herglotz measures, including the equal endpoints of a full turn. -/
abbrev HerglotzAngle:=Icc (0:ℝ) (2*Real.pi)

theorem physical_circle_average_as_integral_on_one_compact_angle_interval
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](f:ℂ→E)(c:ℂ)(r:ℝ):
    Real.circleAverage f c r=(2*Real.pi)⁻¹ • ∫t:HerglotzAngle,f (circleMap c r (t:ℝ)):=by
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity),←integral_Icc_eq_integral_Ioc]
  exact congrArg (fun t:E=>(2*Real.pi)⁻¹ • t) (integral_subtype measurableSet_Icc (fun t:ℝ=>f (circleMap c r t))).symm

/-- Normalizing the actual positive radial values of a holomorphic disk gives a probability measure, with the exact integral law for every real or vector valued test. -/
theorem one_positive_holomorphic_disk_has_on_every_interior_radius_a_genuine_radial_herglotz_probability_measure_on_the_fixed_compact_angle_space
    (F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F (ball (0:ℂ) 1))(positive:∀z∈ball (0:ℂ) 1,0<(F z).re)
    {r:ℝ}(rp:0<r)(r1:r<1):
    ∃μ:ProbabilityMeasure HerglotzAngle,
      ∀{E:Type}[NormedAddCommGroup E][NormedSpace ℝ E](g:HerglotzAngle→E),
      (∫t,g t ∂(μ:Measure HerglotzAngle))=
        ∫t:HerglotzAngle,((F (circleMap 0 r (t:ℝ))).re/((2*Real.pi)*(F 0).re)) • g t:=by
  let b(t:HerglotzAngle):ℝ:=(F (circleMap 0 r (t:ℝ))).re
  have zero:0<(F 0).re:=positive 0 (mem_ball_self (by norm_num))
  have inDisk(t:ℝ):circleMap 0 r t∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,Complex.norm_exp]
    simpa using r1
  have cb:Continuous b:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ct:ContinuousAt (fun v:HerglotzAngle=>circleMap 0 r (v:ℝ)) t:=((continuous_circleMap 0 r).comp continuous_subtype_val).continuousAt
    exact Complex.continuous_re.continuousAt.comp (f:=fun v:HerglotzAngle=>F (circleMap 0 r (v:ℝ))) ((an _ (inDisk (t:ℝ))).continuousAt.comp (f:=fun v:HerglotzAngle=>circleMap 0 r (v:ℝ)) ct)
  have hp(t:HerglotzAngle):0<b t:=positive _ (inDisk _)
  have harm:HarmonicOnNhd (fun z=>(F z).re) (closedBall (0:ℂ) r):=fun z hz=>(an z ((closedBall_subset_ball r1) hz)).harmonicAt_re
  have harmAbs:HarmonicOnNhd (fun z=>(F z).re) (closedBall (0:ℂ) |r|):=by rwa [abs_of_pos rp]
  have avg:=harmAbs.circleAverage_eq
  have id:(∫t,b t)=(2*Real.pi)*(F 0).re:=by
    have eq:Real.circleAverage (fun z=>(F z).re) 0 r=(F 0).re:=avg
    rw [physical_circle_average_as_integral_on_one_compact_angle_interval,smul_eq_mul] at eq
    change (2*Real.pi)⁻¹*(∫t,b t)=(F 0).re at eq
    field_simp at eq
    linarith only [eq]
  let C:ℝ:=(2*Real.pi)*(F 0).re
  have cp:0<C:=by dsimp [C];positivity
  let h(t:HerglotzAngle):ℝ:=b t/C
  have ch:Continuous h:=cb.div_const C
  have ph(t:HerglotzAngle):0≤h t:=(div_pos (hp t) cp).le
  let _ : IsFiniteMeasure (volume:Measure HerglotzAngle):=⟨by rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hb:Integrable h volume:=ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  let ν:=volume.withDensity (fun t:HerglotzAngle=>ENNReal.ofReal (h t))
  have whole:ν univ=1:=by
    rw [show ν univ=∫⁻t,ENNReal.ofReal (h t) by simp [ν,withDensity_apply],←ofReal_integral_eq_lintegral_ofReal hb (.of_forall ph)]
    have int:(∫t,h t)=1:=by rw [show (∫t,h t)=(∫t,b t)/C from integral_div C b,id];exact div_self cp.ne'
    rw [int,ENNReal.ofReal_one]
  refine ⟨⟨ν,⟨whole⟩⟩,?_⟩
  intro E _ _ g
  change (∫t,g t ∂ν)=∫t,h t • g t
  rw [show (∫t,g t ∂ν)=∫t,(ENNReal.ofReal (h t)).toReal • g t from integral_withDensity_eq_integral_toReal_smul (ch.measurable.ennreal_ofReal) (.of_forall fun _=>ENNReal.ofReal_lt_top) g]
  exact integral_congr_ae (.of_forall fun t=>congrArg (fun v:ℝ=>v • g t) (ENNReal.toReal_ofReal (ph t)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_positive_holomorphic_disk_has_on_every_interior_radius_a_genuine_radial_herglotz_probability_measure_on_the_fixed_compact_angle_space
