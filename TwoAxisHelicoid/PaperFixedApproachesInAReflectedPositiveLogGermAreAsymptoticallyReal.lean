import TwoAxisHelicoid.PaperDerivativeOfAnAnalyticallyReflectedPositiveHeightAtTheSeam
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- A fixed interior approach in logarithmic half-plane coordinates
forces derivative one and approaches the inward real normal to first order. -/
theorem fixed_approach_to_a_positive_reflection_germ_is_asymptotically_normal
    {ι:Type*}{l:Filter ι}[l.NeBot]{F:ℂ→ℂ}{c:ℝ}(cn:0≤c)(der:HasDerivAt F (c:ℂ) 0)(fz:F 0=0)
    {s:ι→ℂ}(sl:Tendsto s l (𝓝 0))(sp:∀ᶠ k in l,0<(s k).re)(fixed:∀ᶠ k in l,F (conj (s k))=s k):
    c=1 ∧ Tendsto (fun k=>|(s k).im|/(s k).re) l (𝓝 0):=by
  have nz:∀ᶠ k in l,s k≠0:=sp.mono fun k hp e=>by simp [e] at hp
  have cs:Tendsto (fun k=>conj (s k)) l (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,nz.mono fun k h=>?_⟩
    · change Tendsto (conj ∘ s) l (𝓝 0)
      simpa only [map_zero] using (Complex.continuous_conj.tendsto 0).comp sl
    · simpa using h
  have ql:Tendsto (fun k=>s k/conj (s k)) l (𝓝 (c:ℂ)):=by
    apply (der.tendsto_slope_zero.comp cs).congr'
    filter_upwards [fixed] with k fix
    simp only [Function.comp_apply,zero_add,fz,sub_zero,fix,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have qn:∀ᶠ k in l,‖s k/conj (s k)‖=1:=nz.mono fun k h=>by rw [norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr h)]
  have cc:c=1:=by
    have result:=tendsto_nhds_unique ql.norm (tendsto_const_nhds.congr' (qn.mono fun k eq=>eq.symm))
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg cn] using result
  have one:Tendsto (fun k=>s k/conj (s k)) l (𝓝 (1:ℂ)):=by simpa only [cc,ofReal_one] using ql
  have err:Tendsto (fun k=>‖s k/conj (s k)-1‖) l (𝓝 (0:ℝ)):=by simpa using (one.sub_const 1).norm
  have identity(z:ℂ)(zn:z≠0):‖z/conj z-1‖=2*|z.im|/‖z‖:=by
    have nz':conj z≠0:=by simpa using zn
    rw [div_sub_one nz',norm_div,norm_conj]
    have sub:z-conj z=((2*z.im:ℝ):ℂ)*I:=by apply Complex.ext <;> simp;ring
    rw [sub,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have imag:Tendsto (fun k=>|(s k).im|/‖s k‖) l (𝓝 (0:ℝ)):=by
    have a:Tendsto (fun k=>‖s k/conj (s k)-1‖/2) l (𝓝 (0:ℝ)):=by simpa using err.div_const 2
    exact a.congr' (nz.mono fun k h=>by rw [identity _ h];ring)
  have bound:∀ᶠ k in l,‖s k‖≤2*(s k).re:=by
    filter_upwards [imag.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/2)),sp,nz] with k small pos h
    have hh:=(div_lt_iff₀ (norm_pos_iff.mpr h)).mp small
    have norm:=Complex.norm_le_abs_re_add_abs_im (s k)
    rw [abs_of_pos pos] at norm;linarith
  refine ⟨cc,?_⟩
  apply squeeze_zero' (sp.mono fun k h=>div_nonneg (abs_nonneg _) h.le) _ (show Tendsto (fun k=>2*(|(s k).im|/‖s k‖)) l (𝓝 0) by simpa using imag.const_mul 2)
  filter_upwards [bound,sp,nz] with k h p z
  rw [←mul_div_assoc,div_le_div_iff₀ p (norm_pos_iff.mpr z)]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (s k).im)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.fixed_approach_to_a_positive_reflection_germ_is_asymptotically_normal
