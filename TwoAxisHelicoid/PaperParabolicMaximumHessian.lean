import TwoAxisHelicoid.PaperParabolicSeparationOperator
import Mathlib.Analysis.Calculus.DerivativeTest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped ContDiff

theorem parabolic_second_scalar_nonpos {f:ℝ→ℝ} {x:ℝ} (hi:IsLocalMax f x) (hc:ContinuousAt f x):
    deriv (deriv f) x≤0:=by
  by_contra! wrong
  have lo:=isLocalMin_of_deriv_deriv_pos wrong hi.deriv_eq_zero hc
  have eq:f=ᶠ[𝓝 x] (fun _=>f x):=by filter_upwards [hi,lo] with y u v using u.antisymm v
  have e:=eq.deriv.deriv_eq
  simp only [deriv_const'] at e
  linarith

theorem parabolic_hessian_apply {f:ℂ→ℝ} {z:ℂ} (sm:ContDiffAt ℝ 2 f z) (u v:ℂ):
    fderiv ℝ (fun w=>fderiv ℝ f w v) z u=fderiv ℝ (fderiv ℝ f) z u v:=by
  let A:(ℂ→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ v
  have ds:DifferentiableAt ℝ (fderiv ℝ f) z:=(sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact congrArg (fun L:ℂ→L[ℝ]ℝ=>L u) (A.hasFDerivAt.comp z ds.hasFDerivAt).fderiv

theorem parabolic_local_maximum_hessian {f:ℂ→ℝ} {z:ℂ} (sm:ContDiffAt ℝ 2 f z) (hi:IsLocalMax f z) (v:ℂ):
    fderiv ℝ (fderiv ℝ f) z v v≤0:=by
  let γ (t:ℝ):ℂ:=z+t • v
  have line (t:ℝ):HasDerivAt γ v t:=by
    convert (show HasDerivAt (fun x:ℝ=>z+id x • v) (0+(1:ℝ) • v) t from (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const v)) using 1 <;> simp [γ]

  have origin:γ 0=z:=by simp [γ]
  have tend:Tendsto γ (𝓝 0) (𝓝 z):=origin ▸ (line 0).continuousAt.tendsto
  have atmax:IsLocalMax (f ∘ γ) 0:=by
    change ∀ᶠ t:ℝ in 𝓝 0,f (γ t)≤f (γ 0)
    rw [origin];exact tend hi
  have con:ContinuousAt (f ∘ γ) 0:=(origin.symm ▸ sm.continuousAt).comp (line 0).continuousAt
  have nonpos:=parabolic_second_scalar_nonpos atmax con
  have de:deriv (f ∘ γ)=ᶠ[𝓝 (0:ℝ)] fun t=>fderiv ℝ f (γ t) v:=by
    filter_upwards [tend (sm.eventually (by norm_num))] with t dt
    change ContDiffAt ℝ 2 f (γ t) at dt
    exact (((dt.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (line t)).deriv
  have df:DifferentiableAt ℝ (fderiv ℝ f) (γ 0):=by rw [origin];exact (sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  let A:(ℂ→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ v
  have eq:=((A.hasFDerivAt.comp (γ 0) df.hasFDerivAt).comp_hasDerivAt 0 (line 0)).deriv
  have e:deriv (fun t=>fderiv ℝ f (γ t) v) 0=fderiv ℝ (fderiv ℝ f) z v v:=by
    change _=fderiv ℝ (fderiv ℝ f) (γ 0) v v at eq
    rwa [←origin]
  rw [de.deriv_eq,e] at nonpos
  exact nonpos

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_local_maximum_hessian
