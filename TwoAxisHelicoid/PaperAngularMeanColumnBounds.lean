import TwoAxisHelicoid.PaperSmoothAngularAverage

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

theorem signed_angular_translate_tail {k:ℝ}(kn:k≠0)(z:ℂ)(hy:2 < z.im/k)
    (t:ℝ)(ht:0≤t):2 < (z+(k*t) • I).im/k:=by
  have eq:(z+(k*t) • I).im/k=z.im/k+t:=by
    simp only [Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one,add_div,mul_div_cancel_left₀ _ kn]
  rw [eq];linarith

theorem angular_mean_pos_on_tail (f:ℂ→ℝ){k:ℝ}(kn:k≠0)(sf:Continuous f)
    (pos:∀z:ℂ,2 < z.re → 2 < z.im/k → 0 < f z)
    (z:ℂ)(hx:2 < z.re)(hy:2 < z.im/k):0 < logAngularMean k f z:=by
  have cc:Continuous (fun t:ℝ=>z+(k*t) • I):=by fun_prop
  have p(t:ℝ)(ht:0≤t):0 < f (z+(k*t) • I):=pos _ (by simpa using hx) (signed_angular_translate_tail kn z hy t ht)
  exact intervalIntegral.integral_pos zero_lt_one (sf.comp cc).continuousOn
    (fun t ht=>(p t ht.1.le).le) ⟨0,⟨le_rfl,zero_le_one⟩,p 0 le_rfl⟩

theorem angular_mean_bounded_on_column (g:ℂ→ℝ){k x y M:ℝ}(kn:k≠0)(sg:Continuous g)
    (col:∀z:ℂ,z.re=x → 2 < z.im/k → |g z|≤M)(hy:2 < y/k):
    |logAngularMean k g ⟨x,y⟩|≤M:=by
  let z:ℂ:=⟨x,y⟩
  have cc:Continuous (fun t:ℝ=>z+(k*t) • I):=by fun_prop
  calc
    _ ≤ ∫t in (0:ℝ)..1,|g (z+(k*t) • I)|:=intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫_ in (0:ℝ)..1,M:=intervalIntegral.integral_mono_on zero_le_one
      ((sg.comp cc).abs.intervalIntegrable _ _) intervalIntegrable_const
      (fun t ht=>col _ (by simp [z]) (signed_angular_translate_tail kn z hy t ht.1))
    _ = M:=by simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_mean_bounded_on_column
#print axioms TwoAxisHelicoid.Paper.angular_mean_pos_on_tail
