import TwoAxisHelicoid.PaperAnEntireRealHarmonicFullTurnPeriodicLimitWithStrictlySubunitRadialGrowthIsAffineInTheLogarithmicRadiusAndHasNoAngularVariation
import TwoAxisHelicoid.HolomorphicDiskNormalFamily
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology
/-- Boundedness of the real geometric observable alone gives an actual harmonic compactness limit. A varying or uncontrolled phase of its complex companion causes no loss. -/
theorem genuinely_bounded_real_harmonic_observables_on_a_fixed_open_disk_have_a_harmonic_locally_uniform_limit_on_the_same_ultrafilter
    {ι:Type*}(l:Ultrafilter ι)(u:ι→ℂ→ℝ){c:ℂ}{r B:ℝ}
    (good:∀ᶠ i in (l:Filter ι),HarmonicOnNhd (u i) (ball c r) ∧ ∀z∈ball c r,|u i z| ≤ B):
    ∃v:ℂ→ℝ,TendstoLocallyUniformlyOn u v (l:Filter ι) (ball c r) ∧ HarmonicOnNhd v (ball c r):=by
  classical
  let F(i:ι):ℂ→ℂ:=if h:HarmonicOnNhd (u i) (ball c r) then h.exists_analyticOnNhd_ball_re_eq.choose else 0
  let Q(i:ι)(z:ℂ):=Complex.exp (F i z-(B:ℂ))
  have fact:∀ᶠ i in (l:Filter ι),AnalyticOnNhd ℂ (Q i) (ball c r) ∧ ∀z∈ball c r,‖Q i z‖=Real.exp (u i z-B) ∧ Real.exp (-2*B)≤‖Q i z‖ ∧ ‖Q i z‖ ≤ 1:=by
    filter_upwards [good] with i hi
    have s:AnalyticOnNhd ℂ (F i) (ball c r) ∧ EqOn (fun z=>(F i z).re) (u i) (ball c r):=by simpa [F,hi.1] using hi.1.exists_analyticOnNhd_ball_re_eq.choose_spec
    refine ⟨fun z hz=>((s.1 z hz).sub analyticAt_const).cexp,?_⟩
    intro z hz
    have n:‖Q i z‖=Real.exp (u i z-B):=by dsimp only [Q];rw [Complex.norm_exp,Complex.sub_re,Complex.ofReal_re,show (F i z).re=u i z from s.2 hz]
    rw [n]
    refine ⟨rfl,Real.exp_le_exp.mpr ?_,Real.exp_le_one_iff.mpr ?_⟩
    · linarith [(neg_le_abs (u i z)).trans (hi.2 z hz)]
    · linarith [(le_abs_self (u i z)).trans (hi.2 z hz)]
  obtain ⟨f,lim,af,mf⟩:=bounded_holomorphic_disk_normal_limit l Q (U:=ball c r) (fun z hz=>by
    obtain ⟨ρ,rp,sub⟩:=Metric.isOpen_iff.mp isOpen_ball z hz
    exact ⟨ρ,rp,sub,fact.mono (fun i hi=>⟨hi.1.differentiableOn.mono sub,fun w hw=>mem_closedBall_zero_iff.mpr (hi.2 _ (sub hw)).2.2⟩)⟩)
  let v(z:ℂ):=Real.log ‖f z‖+B
  have low(z:ℂ)(hz:z∈ball c r):Real.exp (-2*B) ≤ ‖f z‖:=le_of_tendsto_of_tendsto tendsto_const_nhds (lim.tendsto_at hz).norm (fact.mono (fun i hi=>(hi.2 z hz).2.1))
  let φ(w:ℂ):=Real.log (max (Real.exp (-2*B)) ‖w‖)+B
  have cf:Continuous φ:=continuous_iff_continuousAt.mpr (fun w=>((Real.continuousAt_log (ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ ‖w‖)))).comp (f:=fun t:ℂ=>max (Real.exp (-2*B)) ‖t‖) (continuous_const.max continuous_norm).continuousAt).add continuousAt_const)
  have cl:=((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous (cf.continuousOn)).comp_tendstoLocallyUniformlyOn lim mf (fact.mono (fun i hi z hz=>mem_closedBall_zero_iff.mpr (hi.2 z hz).2.2))
  refine ⟨v,?_,fun z hz=>((af z hz).harmonicAt_log_norm (norm_pos_iff.mp ((Real.exp_pos _).trans_le (low z hz)))).add (harmonicAt_const B)⟩
  apply (cl.congr_inseparable (G:=u) _).congr_right
  · intro z hz
    change Real.log (max (Real.exp (-2*B)) ‖f z‖)+B=Real.log ‖f z‖+B
    rw [max_eq_right (low z hz)]
  · filter_upwards [fact] with i hi z hz
    apply Inseparable.of_eq
    change Real.log (max (Real.exp (-2*B)) ‖Q i z‖)+B=u i z
    rw [max_eq_right (hi.2 z hz).2.1,(hi.2 z hz).1,Real.log_exp];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuinely_bounded_real_harmonic_observables_on_a_fixed_open_disk_have_a_harmonic_locally_uniform_limit_on_the_same_ultrafilter
