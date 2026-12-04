import TwoAxisHelicoid.PaperAveragedQuarterRadialFlux
import TwoAxisHelicoid.PaperPositiveSeparationFluxIntegral

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- The ordered one-turn separation of a logarithmic multigraph has
finite radial integral under the two Cauchy--Riemann error bounds and
a bounded flux column. -/
theorem ordered_quadrant_separation_integral_bounded (f g:ℂ→ℝ){k τ σ C d x y M:ℝ}
    (sf:ContDiff ℝ ∞ f)(sg:ContDiff ℝ ∞ g)(kn:k≠0)(τn:|τ|=1)(σn:|σ|=1)
    (tk:0 < τ/k)(sk:k=|k| *τ)(hx:2 < x)(hy:2 < y/k)(hc:0≤C)(hd:0 < d)
    (col:∀z:ℂ,z.re=x → 2 < z.im/k → |g z|≤M)
    (data:∀z:ℂ,2 < z.re → 2 < z.im/k → 0 < f (z+k • I) ∧ f (z+k • I) < f z ∧
      |σ*fderiv ℝ g z 1+fderiv ℝ f z I|≤C*Real.exp (-d*z.re) ∧
      |σ*fderiv ℝ g z I-fderiv ℝ f z 1|≤C*Real.exp (-d*z.re)):
    ∃B:ℝ,∀t:ℝ,0≤t → (∫s in (0:ℝ)..t, f ⟨x+s,y⟩-f ((⟨x+s,y⟩:ℂ)+k • I))≤B:=by
  let z(s:ℝ):ℂ:=⟨x+s,y⟩
  have dz(s:ℝ):HasDerivAt z 1 s:=by
    have eq:z=(fun s:ℝ=>(⟨x,y⟩:ℂ)+Complex.ofRealCLM s):=by funext s;apply Complex.ext <;> simp [z]
    rw [eq]
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x:=s)).const_add (⟨x,y⟩:ℂ)
  have cz:Continuous z:=continuous_iff_continuousAt.mpr (fun s=>(dz s).continuousAt)
  let w(s:ℝ):=f (z s)-f (z s+k • I)
  let V(s:ℝ):=(σ*k)*logAngularMean k g (z s)
  let D(s:ℝ):=(σ*k)*fderiv ℝ (logAngularMean k g) (z s) 1
  have sg':=(smooth_log_angular_mean g k sg).1
  have cw:Continuous w:=(sf.continuous.comp cz).sub (sf.continuous.comp (cz.add continuous_const))
  have cd:Continuous D:=continuous_const.mul (((sg'.continuous_fderiv (by simp)).comp cz).clm_apply continuous_const)
  have der(s:ℝ):HasDerivAt V (D s) s:=by
    exact ((sg'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (dz s)).const_mul (σ*k)
  have xz(s:ℝ)(ps:0 ≤ s):2 < (z s).re:=by dsimp [z];linarith
  have cp:=mul_nonneg (abs_nonneg k) hc
  have compare(s:ℝ)(ps:0 ≤ s):w s≤D s+|k| *C*Real.exp (-d*s):=by
    have crit:=angular_separation_le_mean_flux_derivative f g k σ (C*Real.exp (-d*(x+s))) (z s) sf sg (by
      intro t ht
      have a:=data (z s+(k*t) • I) (by simpa using xz s ps) (signed_angular_translate_tail kn (z s) hy t ht.1)
      simpa only [z,Complex.add_re,Complex.smul_re,Complex.I_re,smul_zero,add_zero] using a.2.2.1)
    have ep:Real.exp (-d*(x+s))≤Real.exp (-d*s):=Real.exp_le_exp.mpr (by nlinarith [mul_pos hd (show 0 < x by linarith)])
    change w s≤D s+|k| *(C*Real.exp (-d*(x+s))) at crit
    rw [←mul_assoc] at crit
    exact crit.trans (add_le_add_right (mul_le_mul_of_nonneg_left ep cp) _)
  have along:=averaged_flux_radial_upper_subsequence f g sf sg kn τn σn tk sk hx hy hc hd col (by
    intro u a b
    obtain ⟨p,o,ex,ey⟩:=data u a b
    exact ⟨p.trans o,ex,ey⟩)
  exact ⟨_,positive_separation_integral_bounded_by_flux w V D cp hd cw.continuousOn cd.continuousOn
    (fun s ps=>sub_nonneg.mpr (data (z s) (xz s ps) hy).2.1.le) (fun s _=>der s) compare along⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ordered_quadrant_separation_integral_bounded
