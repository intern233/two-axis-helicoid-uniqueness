import Mathlib.Analysis.Normed.Module.Connected
import TwoAxisHelicoid.PaperEveryNonzeroRealAnalyticPlanarDifferentialHasAnActualAnalyticSubmersionCoordinate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric
open scoped Topology ContDiff
/-- A real analytic function of one variable takes just the value at the
center at all sufficiently nearby critical points. -/
theorem all_nearby_critical_values_of_a_real_analytic_function_on_a_line_equal_its_value_at_the_center
    {f:ℝ→ℝ}{p:ℝ}(af:AnalyticAt ℝ f p):
    ∀ᶠ t in 𝓝 p,deriv f t=0→f t=f p:=by
  rcases af.deriv.eventually_eq_zero_or_eventually_ne_zero with van|isol
  · obtain ⟨r,rp,all⟩:=Metric.eventually_nhds_iff.mp (van.and af.eventually_analyticAt)
    filter_upwards [ball_mem_nhds p rp] with t ht _
    exact isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
      (fun z hz=>(all (mem_ball.mp hz)).2.differentiableAt.differentiableWithinAt)
      (fun z hz=>(all (mem_ball.mp hz)).1) ht (mem_ball_self rp)
  · filter_upwards [eventually_nhdsWithin_iff.mp isol] with t dis zero
    by_cases eq:t=p
    · rw [eq]
    · exact (dis eq zero).elim

/-- At a critical point trapped in a regular analytic zero curve, nearby
critical points have exactly the same real value. This permits nonisolated
critical points and analytic critical arcs. -/
theorem regular_analytic_trapping_of_a_planar_critical_set_gives_one_true_local_critical_value
    {f h:ℂ→ℝ}{p:ℂ}(af:AnalyticAt ℝ f p)(ah:AnalyticAt ℝ h p)(hp:h p=0)
    (dh:fderiv ℝ h p≠0)(trap:∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→h z=0):
    ∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→f z=f p:=by
  obtain ⟨e,ep,re,ainv⟩:=a_nonzero_real_analytic_scalar_differential_gives_a_true_planar_analytic_coordinate ah dh
  let j:ℝ→L[ℝ]ℂ:=(1:ℝ→L[ℝ]ℝ).smulRight I
  let t:=(e p).im
  have onLine(z:ℂ)(hz:h z=0):j (e z).im=e z:=by
    apply Complex.ext
    · change ((e z).im • I).re=(e z).re
      simp [re,hz]
    · change ((e z).im • I).im=(e z).im
      simp
  have jt:j t=e p:=onLine p hp
  let g:=e.symm ∘ j
  have ag:AnalyticAt ℝ g t:=by
    apply AnalyticAt.comp (g:=e.symm) ?_ (j.analyticAt t)
    rwa [jt]
  have back:g t=p:=by change e.symm (j t)=p;rw [jt,e.left_inv ep]
  have aF:AnalyticAt ℝ (f ∘ g) t:=(back ▸ af).comp ag
  have ct:Tendsto (fun z:ℂ=>(e z).im) (𝓝 p) (𝓝 t):=
    Complex.continuous_im.continuousAt.tendsto.comp (e.continuousAt ep).tendsto
  filter_upwards [e.open_source.mem_nhds ep,trap,af.eventually_analyticAt,
    ct.eventually ag.eventually_analyticAt,
    ct.eventually (all_nearby_critical_values_of_a_real_analytic_function_on_a_line_equal_its_value_at_the_center aF)]
    with z ze tr az dg test crit
  have atZ:g (e z).im=z:=by change e.symm (j (e z).im)=z;rw [onLine z (tr crit),e.left_inv ze]
  have chain:=((atZ ▸ az).differentiableAt.hasFDerivAt.comp (e z).im dg.differentiableAt.hasFDerivAt).hasDerivAt
  have cz:deriv (f ∘ g) (e z).im=0:=by
    rw [chain.deriv,ContinuousLinearMap.comp_apply,atZ,crit,zero_apply]
  have eq:=test cz
  simpa only [comp_apply,atZ,back] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_nearby_critical_values_of_a_real_analytic_function_on_a_line_equal_its_value_at_the_center
#print axioms TwoAxisHelicoid.Paper.regular_analytic_trapping_of_a_planar_critical_set_gives_one_true_local_critical_value
