import TwoAxisHelicoid.ExponentialPowerRay
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

/-- For a purely oscillatory exponential with growing polynomial weight,
asymptotic integration divides the leading coefficient by the complex
frequency. A first derivative of the analytic amplitude at the reciprocal
origin suffices. -/
theorem oscillatory_power_primitive_ratio {W : ℝ → ℂ} (n : ℤ) (positive : 0<n)
    {μ : ℂ} (imag : μ.re=0) (nz : μ≠0) {A : ℝ → ℂ} {a : ℂ} (da : HasDerivAt A a 0)
    (dw : ∀ᶠ t in atTop, HasDerivAt W (exponentialPowerRay n μ t*A t⁻¹) t) :
    Tendsto (fun t => W t/exponentialPowerRay n μ t) atTop (𝓝 (A 0/μ)) := by
  let U := exponentialPowerRay n μ
  let b := A 0/μ
  let e := (a-(n:ℂ)*b)/μ
  let s (t : ℝ) := ((t⁻¹:ℝ):ℂ)
  let P (t : ℝ) := U t*(b+s t*e)
  let E (t : ℝ) := slope A 0 t⁻¹-a-((n:ℂ)-1)*s t*e
  let D (t : ℝ) := U t*s t*E t
  let V (t : ℝ) := ((n:ℝ)/t)*‖U t‖
  have pn : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
  have invN : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero,(eventually_gt_atTop (0:ℝ)).mono (fun t ht => inv_ne_zero ht.ne')⟩
  have zs : Tendsto s atTop (𝓝 0) := by
    simpa only [s,Function.comp_def,ofReal_zero] using (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have er : Tendsto E atTop (𝓝 0) := by
    have lim := ((da.tendsto_slope.comp invN).sub_const a).sub ((zs.const_mul ((n:ℂ)-1)).mul_const e)
    simpa only [Function.comp_apply,sub_self,mul_zero,zero_mul,sub_zero] using lim
  have escape : Tendsto (fun t => ‖U t‖) atTop atTop := by
    apply (tendsto_rpow_atTop pn).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [exponentialPowerRay_norm n μ ht,imag,zero_mul,Real.exp_zero,mul_one,Real.rpow_intCast]
  have ub (t : ℝ) (ht : 0<t) : U t≠0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (zpow_ne_zero n ht.ne')) (exp_ne_zero _)
  have small : Tendsto (fun t => ‖D t‖/V t) atTop (𝓝 0) := by
    have lim := er.norm.div_const (n:ℝ)
    rw [norm_zero,zero_div] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp only [D,V,s]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    field_simp [ht.ne',pn.ne',norm_ne_zero_iff.mpr (ub t ht)]
  have regular : ∀ᶠ t in atTop, HasDerivAt (fun x => W x-P x) (D t) t ∧
      HasDerivAt (fun x => ‖U x‖) (V t) t ∧ 0<V t := by
    filter_upwards [dw,eventually_gt_atTop (0:ℝ)] with t dW ht
    obtain ⟨u,ur⟩ := exponentialPowerRay_derivatives n μ ht
    have dS : HasDerivAt s (-(s t)^2) t := by
      convert (hasDerivAt_inv ht.ne').ofReal_comp using 1
      dsimp only [s]
      push_cast
      ring
    have dp := u.mul ((dS.mul_const e).const_add b)
    have lead : μ*b=A 0 := by dsimp [b]; field_simp
    have next : μ*e=a-(n:ℂ)*b := by dsimp [e]; field_simp
    have st : s t≠0 := ofReal_ne_zero.mpr (inv_ne_zero ht.ne')
    have sv : s t*slope A 0 t⁻¹=A t⁻¹-A 0 := by
      rw [slope_def_module,sub_zero,Complex.real_smul]
      rw [Complex.ofReal_inv]
      change s t*((s t)⁻¹*(A t⁻¹-A 0))=_
      rw [←mul_assoc,mul_inv_cancel₀ st,one_mul]
    have eq : U t*A t⁻¹-(((((n:ℝ)/t:ℝ):ℂ)+μ)*U t*(b+s t*e)+U t*(-(s t)^2*e))=D t := by
      have cast : (((n:ℝ)/t:ℝ):ℂ)=(n:ℂ)*s t := by simp [s,div_eq_mul_inv]
      rw [cast]
      dsimp only [D,E]
      linear_combination (norm := ring_nf) -(U t)*sv - (U t)*lead - (U t)*(s t)*next
    exact ⟨eq ▸ dW.sub dp,by simpa [U,V,imag] using ur,
      mul_pos (div_pos pn ht) (norm_pos_iff.mpr (ub t ht))⟩
  have negligible := growing_primitive_negligible escape regular small
  have ratio : Tendsto (fun t => (W t-P t)/U t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_div] using negligible)
  have pl : Tendsto (fun t => b+s t*e) atTop (𝓝 b) := by
    simpa only [zero_mul,add_zero] using (zs.mul_const e).const_add b
  have sum := ratio.add pl
  rw [zero_add] at sum
  apply sum.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (W t-P t)/U t+(b+s t*e)=W t/U t
  dsimp only [P]
  field_simp [ub t ht]
  ring

end TwoAxisHelicoid
