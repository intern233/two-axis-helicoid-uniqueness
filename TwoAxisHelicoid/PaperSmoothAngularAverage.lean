import TwoAxisHelicoid.PaperSpinSmoothParameterIntegral
import TwoAxisHelicoid.PaperQuarterCircleMeanDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- Mean over one signed angular period in logarithmic coordinates. -/
def logAngularMean (k:ℝ)(f:ℂ→ℝ)(z:ℂ):ℝ:=
  ∫t in (0:ℝ)..1,f (z+(k*t) • I)

/-- Every directional differential commutes with the one-period
angular mean. -/
theorem smooth_log_angular_mean (f:ℂ→ℝ)(k:ℝ)(sm:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (logAngularMean k f) ∧ ∀z v:ℂ,
    fderiv ℝ (logAngularMean k f) z v=∫t in (0:ℝ)..1,fderiv ℝ f (z+(k*t) • I) v:=by
  let Q(p:ℂ×ℝ):=p.1+(k*p.2) • I
  have sq:ContDiff ℝ ∞ Q:=contDiff_fst.add ((contDiff_const.mul contDiff_snd).smul contDiff_const)
  have smooth:ContDiff ℝ ∞ (logAngularMean k f):=spin_compact_parameter_integral_smooth (sm.comp sq) 0 1
  refine ⟨smooth,?_⟩
  intro z v
  let R(p:ℝ×ℝ):=z+p.1 • v+(k*p.2) • I
  have cr:Continuous R:=by dsimp [R];fun_prop
  let L(s:ℝ):=z+s • v
  have dl:HasDerivAt L v 0:=by simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have zero:L 0=z:=by simp [L]
  have dc:Continuous (fun p:ℝ×ℝ=>fderiv ℝ f (R p) v):=((sm.continuous_fderiv (by simp)).comp cr).clm_apply continuous_const
  have diff(s:ℝ)(t:ℝ):HasDerivAt (fun r:ℝ=>f (R (r,t))) (fderiv ℝ f (R (s,t)) v) s:=by
    apply (sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    simpa only [id_eq,one_smul] using ((((hasDerivAt_id s).smul_const v).const_add z).add_const ((k*t) • I))
  have d:=real_compact_interval_integral_derivative (F:=fun s t=>f (R (s,t))) (D:=fun s t=>fderiv ℝ f (R (s,t)) v)
    (l := (-1:ℝ)) (u := 1) (x := 0) (a := 0) (b := 1) (by constructor <;> norm_num) zero_le_one
    (sm.continuous.comp cr).continuousOn dc.continuousOn (fun s _ t _=>diff s t)
  have e:HasDerivAt ((logAngularMean k f) ∘ L) (fderiv ℝ (logAngularMean k f) z v) 0:=by
    rw [←zero]
    exact (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 dl
  have ret:HasDerivAt ((logAngularMean k f) ∘ L) (∫t in (0:ℝ)..1,fderiv ℝ f (z+(k*t) • I) v) 0:=by
    simpa only [Function.comp_def,logAngularMean,L,R,zero_smul,add_zero] using d
  exact e.unique ret

/-- Angular integration of the height derivative gives the actual
separation of two adjacent layers with its sign. -/
theorem log_angular_mean_angular_derivative (f:ℂ→ℝ)(k:ℝ)(sm:ContDiff ℝ ∞ f)(z:ℂ):
    k*fderiv ℝ (logAngularMean k f) z I=f (z+k • I)-f z:=by
  rw [(smooth_log_angular_mean f k sm).2,←intervalIntegral.integral_const_mul]
  let D(t:ℝ):=k*fderiv ℝ f (z+(k*t) • I) I
  have dc:Continuous D:=by
    have cc:Continuous (fun t:ℝ=>z+(k*t) • I):=by fun_prop
    exact continuous_const.mul (((sm.continuous_fderiv (by simp)).comp cc).clm_apply continuous_const)
  have der(t:ℝ):HasDerivAt (fun t:ℝ=>f (z+(k*t) • I)) (D t) t:=by
    have inner:HasDerivAt (fun t:ℝ=>z+(k*t) • I) (k • I) t:=by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul k).smul_const I).const_add z
    simpa only [Function.comp_def,D,map_smul,smul_eq_mul] using ((sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t inner)
  have th:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) (dc.intervalIntegrable 0 1)
  simpa only [D,mul_one,mul_zero,zero_smul,add_zero] using th
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_log_angular_mean
#print axioms TwoAxisHelicoid.Paper.log_angular_mean_angular_derivative
