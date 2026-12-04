import TwoAxisHelicoid.PaperSmoothAngularAverage

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- The constant-magnitude error of a linear differential identity
does not increase under a full angular turn average. -/
theorem log_angular_mean_linear_differential_error (f g:ℂ→ℝ)(k c d E:ℝ)(z v w:ℂ)
    (sf:ContDiff ℝ ∞ f)(sg:ContDiff ℝ ∞ g)
    (point:∀t∈Icc (0:ℝ) 1,|c*fderiv ℝ f (z+(k*t) • I) v+d*fderiv ℝ g (z+(k*t) • I) w|≤E):
    |c*fderiv ℝ (logAngularMean k f) z v+d*fderiv ℝ (logAngularMean k g) z w|≤E:=by
  let L(t:ℝ):=z+(k*t) • I
  let a(t:ℝ):=fderiv ℝ f (L t) v
  let b(t:ℝ):=fderiv ℝ g (L t) w
  have cc:Continuous L:=by dsimp [L];fun_prop
  have ca:Continuous a:=((sf.continuous_fderiv (by simp)).comp cc).clm_apply continuous_const
  have cb:Continuous b:=((sg.continuous_fderiv (by simp)).comp cc).clm_apply continuous_const
  have ce:Continuous (fun t:ℝ=>c*a t+d*b t):=(continuous_const.mul ca).add (continuous_const.mul cb)
  rw [(smooth_log_angular_mean f k sf).2,(smooth_log_angular_mean g k sg).2]
  change |c*(∫t in (0:ℝ)..1,a t)+d*(∫t in (0:ℝ)..1,b t)|≤E
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((ca.intervalIntegrable _ _).const_mul c) ((cb.intervalIntegrable _ _).const_mul d)]
  calc
    _≤∫t in (0:ℝ)..1,|c*a t+d*b t|:=intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _≤∫_ in (0:ℝ)..1,E:=intervalIntegral.integral_mono_on zero_le_one (ce.abs.intervalIntegrable _ _) intervalIntegrable_const point
    _=E:=by simp

/-- The true gap of neighboring heights is controlled above by the
outward averaged signed flux derivative, with the same integrated
Cauchy--Riemann error. -/
theorem angular_separation_le_mean_flux_derivative (f g:ℂ→ℝ)(k σ E:ℝ)(z:ℂ)
    (sf:ContDiff ℝ ∞ f)(sg:ContDiff ℝ ∞ g)
    (bound:∀t∈Icc (0:ℝ) 1,|σ*fderiv ℝ g (z+(k*t) • I) 1+fderiv ℝ f (z+(k*t) • I) I|≤E):
    f z-f (z+k • I)≤(σ*k)*fderiv ℝ (logAngularMean k g) z 1+|k| *E:=by
  have err:=log_angular_mean_linear_differential_error g f k σ 1 E z 1 I sg sf (by simpa only [one_mul] using bound)
  rw [one_mul] at err
  have derivative:=log_angular_mean_angular_derivative f k sf z
  have absbd:|k*(σ*fderiv ℝ (logAngularMean k g) z 1+fderiv ℝ (logAngularMean k f) z I)|≤|k| *E:=by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left err (abs_nonneg k)
  have lower:=(abs_le.mp absbd).1
  linarith only [lower,derivative]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_angular_mean_linear_differential_error
#print axioms TwoAxisHelicoid.Paper.angular_separation_le_mean_flux_derivative
