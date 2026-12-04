import TwoAxisHelicoid.PaperAngularMeanColumnBounds
import TwoAxisHelicoid.PaperAngularMeanFluxError
import TwoAxisHelicoid.PaperQuarterMeanFluxConstraint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- On a complete signed quadrant a bounded vertical flux column and a
positive height force an upper bound on the angularly averaged radial
flux at arbitrarily large radii. -/
theorem averaged_flux_radial_upper_subsequence (f g:ℂ→ℝ){k τ σ C d x y M:ℝ}
    (sf:ContDiff ℝ ∞ f)(sg:ContDiff ℝ ∞ g)(kn:k≠0)(τn:|τ|=1)(σn:|σ|=1)
    (tk:0 < τ/k)(sk:k=|k| *τ)(hx:2 < x)(hy:2 < y/k)(hc:0≤C)(hd:0 < d)
    (col:∀z:ℂ,z.re=x → 2 < z.im/k → |g z|≤M)
    (data:∀z:ℂ,2 < z.re → 2 < z.im/k → 0 < f z ∧
      |σ*fderiv ℝ g z 1+fderiv ℝ f z I|≤C*Real.exp (-d*z.re) ∧
      |σ*fderiv ℝ g z I-fderiv ℝ f z 1|≤C*Real.exp (-d*z.re)):
    ∀T:ℝ,∃r:ℝ,T≤r ∧ (σ*k)*logAngularMean k g ⟨x+r,y⟩≤|k| *(M+C*Real.pi/d+1):=by
  have sF:=(smooth_log_angular_mean f k sf).1
  have sG:=(smooth_log_angular_mean g k sg).1
  have q:=positive_quarter_circle_flux_constraint (logAngularMean k f) (logAngularMean k g)
    (x:=x) (y:=y) (τ:=τ) (σ:=σ) (by linarith) hc hd τn (by
      intro r hr t ht
      let z:=logFluxQuarterCircle x y τ r t
      have re:z.re=x+r*Real.cos t:=by simp [z,logFluxQuarterCircle,-Complex.ofReal_cos,-Complex.ofReal_sin]
      have im:z.im=y+τ*r*Real.sin t:=by simp [z,logFluxQuarterCircle,-Complex.ofReal_cos,-Complex.ofReal_sin]
      have cos₀:=Real.cos_nonneg_of_mem_Icc (show t∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
      have sin₀:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
      have zx:2 < z.re:=by rw [re];linarith [mul_nonneg hr.le cos₀]
      have zy:2 < z.im/k:=by
        rw [im,add_div,show τ*r*Real.sin t/k=(τ/k)*r*Real.sin t by ring]
        linarith [mul_nonneg (mul_nonneg tk.le hr.le) sin₀]
      refine ⟨angular_mean_pos_on_tail f kn sf.continuous (fun z a b=>(data z a b).1) z zx zy,sF.contDiffAt,sG.contDiffAt,?_,?_⟩
      · have b:=log_angular_mean_linear_differential_error g f k σ 1 (C*Real.exp (-d*z.re)) z 1 I sg sf (by
          intro t ht
          have a:=data (z+(k*t) • I) (by simpa using zx) (signed_angular_translate_tail kn z zy t ht.1)
          simpa only [one_mul,Complex.add_re,Complex.smul_re,Complex.I_re,smul_zero,add_zero] using a.2.1)
        simpa only [one_mul,re] using b
      · have b:=log_angular_mean_linear_differential_error g f k σ (-1) (C*Real.exp (-d*z.re)) z I 1 sg sf (by
          intro t ht
          have a:=data (z+(k*t) • I) (by simpa using zx) (signed_angular_translate_tail kn z zy t ht.1)
          simpa only [neg_one_mul,sub_eq_add_neg,Complex.add_re,Complex.smul_re,Complex.I_re,smul_zero,add_zero] using a.2.2)
        simpa only [neg_one_mul,sub_eq_add_neg,re] using b)
  intro T
  obtain ⟨r,hr,pr,lb⟩:=q.2 1 zero_lt_one T
  have vy:2 < (y+τ*r)/k:=by rw [add_div,show τ*r/k=(τ/k)*r by ring];linarith [mul_pos tk pr]
  have bv:=angular_mean_bounded_on_column g kn sg.continuous col vy
  have sv:(σ*τ)*logAngularMean k g ⟨x,y+τ*r⟩≤M:=by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,σn,τn,one_mul,one_mul];exact bv
  have bound:(σ*τ)*logAngularMean k g ⟨x+r,y⟩≤M+C*Real.pi/d+1:=by linarith
  have id:σ*k=|k| *(σ*τ):=by calc
    σ*k=σ*(|k| *τ):=congrArg (σ*·) sk
    _ = _:=by ring
  refine ⟨r,hr.le,?_⟩
  rw [id,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg k)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.averaged_flux_radial_upper_subsequence
