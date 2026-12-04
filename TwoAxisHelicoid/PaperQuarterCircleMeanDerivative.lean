import TwoAxisHelicoid.PaperPhysicalQuarterCircleCoordinates
import TwoAxisHelicoid.CompactIntegralDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

theorem real_compact_interval_integral_derivative {F D:ℝ→ℝ→ℝ}{l u x a b:ℝ}
    (hx:x∈Ioo l u)(hab:a≤b)
    (hc:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (Icc l u ×ˢ Icc a b))
    (hd:ContinuousOn (fun p:ℝ×ℝ=>D p.1 p.2) (Icc l u ×ˢ Icc a b))
    (diff:∀s∈Ioo l u,∀t∈Icc a b,HasDerivAt (fun r=>F r t) (D s t) s):
    HasDerivAt (fun r=>∫t in a..b,F r t) (∫t in a..b,D x t) x:=by
  have out:=hasDerivAt_intervalIntegral_compact (F:=fun r t=>(F r t:ℂ)) (F':=fun r t=>(D r t:ℂ)) hx hab
    (Complex.continuous_ofReal.comp_continuousOn hc) (Complex.continuous_ofReal.comp_continuousOn hd)
    (fun s hs t ht=>Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (diff s hs t ht))
  have re:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x out
  simpa only [Function.comp_def,intervalIntegral.integral_ofReal,Complex.reCLM_apply,Complex.ofReal_re] using re

/-- Radial differentiation under the actual angular integral. -/
theorem log_quarter_circle_height_mean_derivative (u:ℂ→ℝ)(x y τ:ℝ)
    (sm:∀s:ℝ,0<s→∀t∈Icc (0:ℝ) (Real.pi/2),ContDiffAt ℝ ∞ u (logFluxQuarterCircle x y τ s t))
    {r:ℝ}(rp:0<r):
    HasDerivAt (fun s=>∫t in (0:ℝ)..Real.pi/2,u (logFluxQuarterCircle x y τ s t))
      (∫t in (0:ℝ)..Real.pi/2,fderiv ℝ u (logFluxQuarterCircle x y τ r t) (logFluxQuarterRadial τ t)) r:=by
  let Q(p:ℝ×ℝ):=logFluxQuarterCircle x y τ p.1 p.2
  have cq:Continuous Q:=by change Continuous (fun p:ℝ×ℝ=>(x+p.1*Real.cos p.2) • (1:ℂ)+(y+τ*p.1*Real.sin p.2) • I);fun_prop
  have cd:Continuous (fun p:ℝ×ℝ=>logFluxQuarterRadial τ p.2):=by
    change Continuous (fun p:ℝ×ℝ=>Real.cos p.2 • (1:ℂ)+(τ*Real.sin p.2) • I);fun_prop
  apply real_compact_interval_integral_derivative (l:=r/2) (u:=2*r) ⟨half_lt_self rp,by linarith⟩ (by positivity)
  · intro p hp
    have sf:ContDiffAt ℝ ∞ u (Q p):=sm _ ((half_pos rp).trans_le hp.1.1) _ hp.2
    exact (sf.continuousAt.comp (cq.continuousAt (x:=p))).continuousWithinAt
  · intro p hp
    have sf:ContDiffAt ℝ ∞ u (Q p):=sm _ ((half_pos rp).trans_le hp.1.1) _ hp.2
    exact (((sf.continuousAt_fderiv (by simp)).comp
      (cq.continuousAt (x:=p))).clm_apply cd.continuousAt).continuousWithinAt
  · intro s hs t ht
    exact ((sm _ ((half_pos rp).trans hs.1) t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (logFluxQuarterCircle_radial_derivative x y τ s t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.real_compact_interval_integral_derivative
#print axioms TwoAxisHelicoid.Paper.log_quarter_circle_height_mean_derivative
