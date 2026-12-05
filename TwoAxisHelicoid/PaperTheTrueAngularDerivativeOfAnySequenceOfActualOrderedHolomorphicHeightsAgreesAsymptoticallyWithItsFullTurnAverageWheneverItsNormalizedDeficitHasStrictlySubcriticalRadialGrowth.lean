import TwoAxisHelicoid.PaperNormalizedActualTurnGapsFromHolomorphicHeightsOnExhaustingLogDisksForceVanishingAngularDeficitShiftAndAMovingZeroOnEveryPhysicalFullTurn
import TwoAxisHelicoid.PaperRealHarmonicAngularDeficitsWithVanishingFullTurnErrorAndAZeroInEachTrueAngularWindowConvergeToZeroWheneverTheFirstRadialModeIsExcluded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology
theorem for_a_sequence_of_genuine_ordered_holomorphic_heights_the_actual_angular_derivative_equals_its_full_turn_mean_asymptotically_after_any_locally_bounded_subcritical_radial_normalization
    {ι:Type*}(l:Ultrafilter ι)(F:ι→ℂ→ℂ)(a R:ι→ℝ)(rad:Tendsto R (l:Filter ι) atTop){C:ℝ}
    (good:∀ᶠ i in (l:Filter ι),0<a i ∧ DifferentiableOn ℂ (F i) (ball 0 (R i+2*Real.pi+1)) ∧
      (∀z∈ball 0 (R i),0<(actualComplexFullTurnGap (F i) z).re) ∧ (actualComplexFullTurnGap (F i) 0).re ≤ C*a i)
    {B k:ℝ}(bp:0<B)(kp:0≤k)(small:k<1):
    let u(i:ι)(z:ℂ):=actualSignedAngularHeightDeficit (F i) z/a i
    (∀r:ℝ,∃M:ℝ,∀ᶠ i in (l:Filter ι),∀z∈ball 0 r,|u i z|≤M) →
    (∀z:ℂ,0≤z.im → z.im≤2*Real.pi → ∀ᶠ i in (l:Filter ι),|u i z| ≤ B*Real.exp (k*|z.re|)) →
    ∀z:ℂ,Tendsto (fun i=>u i z) (l:Filter ι) (𝓝 0):=by
  intro u bounds growth
  obtain ⟨shift,mark⟩:=for_genuine_holomorphic_height_companions_with_positive_turn_gap_on_exhausting_log_disks_the_normalized_actual_angular_deficit_has_vanishing_shift_and_a_moving_zero_on_each_turn F a R rad good
  apply real_harmonic_angular_deficits_with_vanishing_turn_defect_and_a_moving_zero_on_each_angular_interval_vanish_at_every_fixed_logarithmic_position l u _ bp kp small growth shift mark
  intro r
  obtain ⟨M,b⟩:=bounds r
  refine ⟨M,?_⟩
  filter_upwards [rad.eventually_gt_atTop r,good,b] with i rt hi estimate
  refine ⟨?_,estimate⟩
  intro z hz
  let T:Set ℂ:=ball 0 (R i+2*Real.pi+1)
  have wp:0<2*Real.pi:=by positivity
  have sz:=mem_ball_zero_iff.mp hz
  have zt:z∈T:=mem_ball_zero_iff.mpr (by linarith)
  have wt:z+2*Real.pi*I∈T:=by
    apply mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt _)
    have n:‖2*(Real.pi:ℂ)*I‖=2*Real.pi:=by simp
    rw [n];linarith
  have af:AnalyticOnNhd ℂ (F i) T:=hi.2.1.analyticOnNhd isOpen_ball
  have ag:AnalyticAt ℂ (actualComplexFullTurnGap (F i)) z:= ((af _ wt).comp (f:=fun w:ℂ=>w+2*Real.pi*I) (x:=z) (analyticAt_id.add analyticAt_const)).sub (af _ zt)
  have af':AnalyticAt ℂ (deriv (F i)) z:=(af _ zt).deriv
  let c:ℂ:=((2*Real.pi:ℝ):ℂ)
  let Q(t:ℂ):=(deriv (F i) t*I-actualComplexFullTurnGap (F i) t/c)/(a i:ℂ)
  have aq:AnalyticAt ℂ Q z:=((af'.mul analyticAt_const).sub ag.div_const).div_const
  have point: (fun t=>(Q t).re)=u i:=by
    funext t;dsimp only [Q,c,u,actualSignedAngularHeightDeficit,actualAngularHeightDerivative]
    simp only [Complex.div_ofReal_re,Complex.sub_re]
  exact point ▸ aq.harmonicAt_re
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_a_sequence_of_genuine_ordered_holomorphic_heights_the_actual_angular_derivative_equals_its_full_turn_mean_asymptotically_after_any_locally_bounded_subcritical_radial_normalization
