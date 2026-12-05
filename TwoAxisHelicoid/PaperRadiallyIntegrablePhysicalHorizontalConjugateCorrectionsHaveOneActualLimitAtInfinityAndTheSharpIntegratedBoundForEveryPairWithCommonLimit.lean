import TwoAxisHelicoid.PaperTheHorizontalConjugateCoordinateErrorTensorOfAMinimalGraphIsQuadraticInItsSlopeAndItsDifferenceOnTwoActualSlopesIsLinearInTheirSeparationGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- Logarithmically parameterized radial horizontal corrections with exponentially decaying true velocity possess an actual complex limit, with the full tail estimate. -/
theorem an_integrably_decaying_genuine_log_radial_horizontal_derivative_produces_an_actual_limit_and_the_integrated_exponential_remainder
    (f:ℝ→ℂ){a C κ:ℝ}(cp:0≤C)(lp:0<κ)(dif:∀t,a≤t→DifferentiableAt ℝ f t)
    (bd:∀t,a≤t→‖deriv f t‖≤C*Real.exp (-κ*(t-a))):
    ∃b:ℂ,Tendsto f atTop (𝓝 b) ∧ ∀t,a≤t→‖f t-b‖≤C/κ*Real.exp (-κ*(t-a)):=by
  let R(t:ℝ):ℝ:=C/κ*Real.exp (-κ*(t-a))
  have rp(t:ℝ):0≤R t:=mul_nonneg (div_nonneg cp lp.le) (Real.exp_pos _).le
  have far:Tendsto (fun t:ℝ=>κ*(t-a)) atTop atTop:=by
    apply Tendsto.const_mul_atTop lp
    simpa only [sub_eq_add_neg] using (show Tendsto (fun x:ℝ=>x) atTop atTop from tendsto_id).atTop_add (tendsto_const_nhds (x:= -a))
  have decay:Tendsto R atTop (𝓝 0):=by
    have neg:Tendsto (fun t:ℝ=> -κ*(t-a)) atTop atBot:=by simpa only [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp far
    simpa only [R,Function.comp_apply,mul_zero] using (tendsto_const_nhds (x:=C/κ)).mul (Real.tendsto_exp_atBot.comp neg)
  have chord(t u:ℝ)(at':a≤t)(tu:t≤u):‖f u-f t‖≤R t:=by
    have cont:Continuous (fun x:ℝ=>C*Real.exp (-κ*(x-a))):=by fun_prop
    have bb:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=f) tu (fun x hx=>(dif _ (at'.trans hx.1)).continuousAt.continuousWithinAt) (fun x hx=>(dif _ (at'.trans hx.1.le)).differentiableWithinAt) (Eventually.of_forall (fun x hx=>bd x (at'.trans hx.1.le))) (cont.intervalIntegrable _ _)
    have pr(x:ℝ):HasDerivAt (fun z=> -R z) (C*Real.exp (-κ*(x-a))) x:=by
      have de:=(((hasDerivAt_id' x).sub_const a).const_mul (-κ)).exp.const_mul (-(C/κ))
      convert de using 1
      · ext z
        simp [R]
      · field_simp
    have integ:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=u) (f:=fun z=> -R z) (fun x _=>pr x) (cont.intervalIntegrable _ _)
    rw [integ] at bb
    linarith [rp u]
  have cauchy:CauchySeq f:=by
    apply Metric.cauchySeq_iff'.2
    intro ε ep
    obtain ⟨N,hN⟩:=((decay.eventually (gt_mem_nhds ep)).and (eventually_ge_atTop a)).exists
    exact ⟨N,fun m hm=>(show dist (f m) (f N)≤R N by rw [dist_eq_norm];exact chord _ _ hN.2 hm).trans_lt hN.1⟩
  obtain ⟨b,lim⟩:=cauchySeq_tendsto_of_complete cauchy
  refine ⟨b,lim,?_⟩
  intro t ht
  have bound:∀ᶠu in atTop,‖f u-f t‖≤R t:=by filter_upwards [eventually_ge_atTop t] with u hu using chord t u ht hu
  rw [norm_sub_rev]
  exact le_of_tendsto ((show Tendsto f atTop (𝓝 b) from lim).sub_const (f t)).norm bound
/-- The decay bound for the difference derivative controls the actual separation of two horizontal conjugate coordinates at the starting radius when their true radial limits coincide. -/
theorem two_true_horizontal_corrections_with_one_actual_radial_limit_differ_at_the_start_by_at_most_the_integrated_true_derivative_difference
    (f g:ℝ→ℂ){a C κ:ℝ}{b:ℂ}(cp:0≤C)(lp:0<κ)(fend:Tendsto f atTop (𝓝 b))(gend:Tendsto g atTop (𝓝 b))
    (dif:∀t,a≤t→DifferentiableAt ℝ (fun x=>f x-g x) t)(bd:∀t,a≤t→‖deriv (fun x=>f x-g x) t‖≤C*Real.exp (-κ*(t-a))):
    ‖f a-g a‖≤C/κ:=by
  obtain ⟨q,lim,bound⟩:=an_integrably_decaying_genuine_log_radial_horizontal_derivative_produces_an_actual_limit_and_the_integrated_exponential_remainder _ cp lp dif bd
  have z:q=0:=by simpa only [sub_self] using tendsto_nhds_unique lim (fend.sub gend)
  simpa only [z,sub_zero,sub_self,mul_zero,Real.exp_zero,mul_one] using bound a le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_integrably_decaying_genuine_log_radial_horizontal_derivative_produces_an_actual_limit_and_the_integrated_exponential_remainder
#print axioms TwoAxisHelicoid.Paper.two_true_horizontal_corrections_with_one_actual_radial_limit_differ_at_the_start_by_at_most_the_integrated_true_derivative_difference
