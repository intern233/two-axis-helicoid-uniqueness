import TwoAxisHelicoid.PaperOnALogarithmicGaussLevelAvoidingTheOuterRimOfAPunctureTheTrueHeightIsProperAsSoonAsItsAbsoluteValueEscapesUniformlyOnThatExactLevel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- At a genuine turn of the real physical height on a regular real
Gauss-logarithm level, the two complex differentials have real ratio. -/
theorem a_local_extremum_of_one_holomorphic_real_height_on_a_regular_real_level_of_another_forces_their_complex_derivative_ratio_to_be_real
    {Ω:Set ℂ}(op:IsOpen Ω)(J H:ℂ→ℂ)(c:ℝ):
    let L:=(fun z:Ω=>(J z.val).re) ⁻¹' {c}
    ∀z:L,AnalyticAt ℂ J z.val.val → AnalyticAt ℂ H z.val.val →
    (IsLocalMin (fun w:L=>(H w.val.val).re) z ∨ IsLocalMax (fun w:L=>(H w.val.val).re) z) →
      (deriv H z.val.val / deriv J z.val.val).im=0:=by
  classical
  intro L z aj ah turn
  let x:=z.val.val
  by_cases zero:deriv J x=0
  · change (deriv H x/deriv J x).im=0;rw [zero,div_zero,zero_im]
  let A:=J x
  let g:=aj.hasStrictDerivAt.localInverse _ _ _ zero
  have left:∀ᶠ u in 𝓝 x,g (J u)=u:=aj.hasStrictDerivAt.eventually_left_inverse zero
  have right:∀ᶠ u in 𝓝 A,J (g u)=u:=aj.hasStrictDerivAt.eventually_right_inverse zero
  have gx:g A=x:=left.self_of_nhds
  have gd:HasDerivAt g (deriv J x)⁻¹ A:=(aj.hasStrictDerivAt.to_localInverse zero).hasDerivAt
  let w:=fun v:ℂ=>A+I*v
  have at0:w 0=A:=by simp [w]
  have dw:HasDerivAt w I 0:=by
    dsimp only [w]
    convert! ((hasDerivAt_const (0:ℂ) A).add ((hasDerivAt_const (0:ℂ) I).mul (hasDerivAt_id (0:ℂ)))) using 1
    simp
  let f:=g ∘ w
  have fv:f 0=x:=(congrArg g at0).trans gx
  have df:HasDerivAt f ((deriv J x)⁻¹*I) 0:=(at0.symm ▸ gd).comp 0 dw
  let p:=fun t:ℝ=>f (t:ℂ)
  have pc:Tendsto p (𝓝 0) (𝓝 x):=fv ▸ df.comp_ofReal.continuousAt.tendsto
  have wc:Tendsto (fun t:ℝ=>w (t:ℂ)) (𝓝 0) (𝓝 A):=at0 ▸ dw.comp_ofReal.continuousAt.tendsto
  have ok:∀ᶠ t in 𝓝 (0:ℝ),p t∈Ω ∧ (J (p t)).re=c:=by
    filter_upwards [pc (op.mem_nhds z.val.property),wc right] with t inΩ val
    exact ⟨inΩ,(congrArg re val).trans (by simpa [w,A,Complex.mul_re] using (show (J x).re=c from z.property))⟩
  let γ:ℝ→L:=fun t=>if hv:p t∈Ω ∧ (J (p t)).re=c then ⟨⟨p t,hv.1⟩,hv.2⟩ else z
  have eq:(fun t=>(γ t).val.val)=ᶠ[𝓝 (0:ℝ)] p:=ok.mono fun t ht=>by simp [γ,ht]
  have toγ:Tendsto γ (𝓝 0) (𝓝 z):=tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr (pc.congr' eq.symm))
  let V:=fun t:ℝ=>(H (p t)).re
  have hd:HasDerivAt (H ∘ f) (deriv H x*((deriv J x)⁻¹*I)) 0:=(show HasDerivAt H (deriv H x) (f 0) by rw [fv]; exact ah.differentiableAt.hasDerivAt).comp 0 df
  have vd:HasDerivAt V (deriv H x*((deriv J x)⁻¹*I)).re 0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd.comp_ofReal
  have extrem:IsLocalMin V 0 ∨ IsLocalMax V 0:=by
    rcases turn with low|high
    · left
      filter_upwards [toγ low,eq] with t ht same
      change (H (p 0)).re≤(H (p t)).re
      change (H x).re≤(H (γ t).val.val).re at ht
      simpa only [p,Complex.ofReal_zero,fv,same] using ht
    · right
      filter_upwards [toγ high,eq] with t ht same
      change (H (p t)).re≤(H (p 0)).re
      change (H (γ t).val.val).re≤(H x).re at ht
      simpa only [p,Complex.ofReal_zero,fv,same] using ht
  have dz:deriv V 0=0:=extrem.elim (fun l=>l.deriv_eq_zero) (fun l=>l.deriv_eq_zero)
  rw [vd.deriv,←mul_assoc,←div_eq_mul_inv,Complex.mul_I_re,neg_eq_zero] at dz
  exact dz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_local_extremum_of_one_holomorphic_real_height_on_a_regular_real_level_of_another_forces_their_complex_derivative_ratio_to_be_real
