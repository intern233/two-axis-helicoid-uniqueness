import TwoAxisHelicoid.PaperPhysicalQuadraticSupportHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The real first and second derivatives of a physical affine height
plus a conjugate height, evaluated in the original complex disk chart. -/
theorem physical_affine_height_conjugate_jets {Z:ℂ→E3}{F:ℂ→ℂ}{z:ℂ}(m n:E3)(t:ℝ)
    (zs:ContDiffAt ℝ ∞ Z z)(an:AnalyticAt ℂ F z)(re:(fun u=>(F u).re)=ᶠ[𝓝 z] fun u=>inner ℝ (Z u) m):
    let V(u:ℂ):=inner ℝ (Z u) n+t*(F u).im
    (∀v:ℂ,fderiv ℝ V z v=inner ℝ (fderiv ℝ Z z v) n-t*inner ℝ (fderiv ℝ Z z (I*v)) m) ∧
    ∀u v:ℂ,fderiv ℝ (fderiv ℝ V) z u v=
      inner ℝ (fderiv ℝ (fderiv ℝ Z) z u v) n-t*inner ℝ (fderiv ℝ (fderiv ℝ Z) z u (I*v)) m:=by
  intro V
  have vs:ContDiffAt ℝ ∞ V z:=(zs.inner ℝ contDiffAt_const).add (contDiffAt_const.mul ((Complex.imCLM.contDiff.contDiffAt).comp z (an.restrictScalars (𝕜:=ℝ)).contDiffAt))
  have localZ:∀ᶠ w in 𝓝 z,ContDiffAt ℝ 2 Z w:=(zs.of_le (by simp)).eventually (by norm_num)
  have first(v:ℂ):(fun w=>fderiv ℝ V w v)=ᶠ[𝓝 z] fun w=>inner ℝ (fderiv ℝ Z w v) n-t*inner ℝ (fderiv ℝ Z w (I*v)) m:=by
    filter_upwards [localZ,an.eventually_analyticAt,re.eventuallyEq_nhds] with w smooth hol reEq
    have dz:=(smooth.differentiableAt (by norm_num)).hasFDerivAt
    have df:=(hol.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have real:=Complex.reCLM.hasFDerivAt.comp w df
    have imag:=Complex.imCLM.hasFDerivAt.comp w df
    have h: (v*deriv F w).im= -inner ℝ (fderiv ℝ Z w (I*v)) m:=by
      have eq:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L (I*v)) reEq.fderiv_eq
      have rd:HasFDerivAt (fun u=>(F u).re) _ w:=real
      have md:HasFDerivAt (fun u=>inner ℝ (Z u) m) _ w:=dz.inner ℝ (hasFDerivAt_const m w)
      rw [rd.fderiv,md.fderiv] at eq
      change ((I*v)*deriv F w).re=inner ℝ (Z w) 0+inner ℝ (fderiv ℝ Z w (I*v)) m at eq
      rw [mul_assoc,I_mul_re,inner_zero_right,zero_add] at eq
      linarith
    have dv:HasFDerivAt V _ w:=(dz.inner ℝ (hasFDerivAt_const n w)).add (imag.const_smul t)
    rw [dv.fderiv]
    change inner ℝ (Z w) 0+inner ℝ (fderiv ℝ Z w v) n+t*(v*deriv F w).im=_
    rw [h,inner_zero_right,zero_add];ring
  refine ⟨fun v=>(first v).self_of_nhds,?_⟩
  have dZ:=(zs.fderiv_right (m:=1) (by simp)).differentiableAt (by norm_num)
  have dd(v:ℂ):HasFDerivAt (fun w=>fderiv ℝ Z w v) ((ContinuousLinearMap.apply ℝ E3 v).comp (fderiv ℝ (fderiv ℝ Z) z)) z:=
    (ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp z dZ.hasFDerivAt
  intro u v
  have d:HasFDerivAt (fun w=>inner ℝ (fderiv ℝ Z w v) n-t*inner ℝ (fderiv ℝ Z w (I*v)) m) _ z:=
    ((dd v).inner ℝ (hasFDerivAt_const n z)).sub (((dd (I*v)).inner ℝ (hasFDerivAt_const m z)).const_smul t)
  have eq:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L u) (first v).fderiv_eq
  rw [d.fderiv] at eq
  change fderiv ℝ (fun w=>fderiv ℝ V w v) z u=inner ℝ (fderiv ℝ Z z v) 0+inner ℝ (fderiv ℝ (fderiv ℝ Z) z u v) n-
    t*(inner ℝ (fderiv ℝ Z z (I*v)) 0+inner ℝ (fderiv ℝ (fderiv ℝ Z) z u (I*v)) m) at eq
  simpa only [parabolic_hessian_apply (vs.of_le (by simp)) u v,inner_zero_right,zero_add] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_affine_height_conjugate_jets
