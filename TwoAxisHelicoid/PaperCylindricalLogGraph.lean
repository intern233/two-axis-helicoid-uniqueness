import TwoAxisHelicoid.ConformalGraphDifference
import TwoAxisHelicoid.PaperRadialLogTiltIdentity
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology
open scoped Topology ContDiff

def cylinderLogArgument (w:ℂ) : ℝ:=w.re^2+w.im^2-1
def cylinderLogGraph (ε:ℝ) (w:ℂ) : ℝ:=-ε*Real.log (cylinderLogArgument w)

private theorem argument_deriv (w:ℂ) : HasFDerivAt cylinderLogArgument
    ((2*w.re) • reCLM + (2*w.im) • imCLM) w:=by
  have d:=((reCLM.hasFDerivAt.pow 2).add (imCLM.hasFDerivAt.pow 2)).sub_const (1:ℝ) (x:=w)
  change HasFDerivAt (fun z:ℂ=>z.re^2+z.im^2-1) _ w
  simpa [two_nsmul,two_mul] using d

theorem cylinderLogGraph_analytic (ε:ℝ) {w:ℂ} (hp:0<cylinderLogArgument w) : AnalyticAt ℝ (cylinderLogGraph ε) w:=by
  have a:AnalyticAt ℝ cylinderLogArgument w:=((reCLM.analyticAt w).pow 2 |>.add ((imCLM.analyticAt w).pow 2)).sub analyticAt_const
  exact analyticAt_const.mul ((analyticAt_log hp).comp a)

private theorem graph_d (ε:ℝ) {w:ℂ} (hp:0<cylinderLogArgument w) (u:ℂ):
    fderiv ℝ (cylinderLogGraph ε) w u=(-2*ε)*(w.re*u.re+w.im*u.im)/cylinderLogArgument w:=by
  let Q:=cylinderLogArgument
  have d:=((Real.hasDerivAt_log hp.ne').hasFDerivAt.comp w (argument_deriv w)).const_mul (-ε)
  change fderiv ℝ (fun z=> -ε * (Real.log ∘ cylinderLogArgument) z) w u=_
  rw [d.fderiv]
  simp [ContinuousLinearMap.comp_apply,smul_eq_mul,div_eq_mul_inv]
  ring

private theorem graph_dd (ε:ℝ) {w:ℂ} (hp:0<cylinderLogArgument w) (u v:ℂ) :
    fderiv ℝ (fderiv ℝ (cylinderLogGraph ε)) w v u =
      (-2*ε)*((v.re*u.re+v.im*u.im)*cylinderLogArgument w-
        (w.re*u.re+w.im*u.im)*(2*(w.re*v.re+w.im*v.im)))/(cylinderLogArgument w)^2:=by
  let Q:=cylinderLogArgument
  let f:=cylinderLogGraph ε
  let N:=fun z:ℂ=>z.re*u.re+z.im*u.im
  let V:=fun z:ℂ=>fderiv ℝ f z u
  have af:AnalyticAt ℝ f w:=cylinderLogGraph_analytic ε hp
  have eval: fderiv ℝ V w v=fderiv ℝ (fderiv ℝ f) w v u:=by
    exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp w af.fderiv.differentiableAt.hasFDerivAt).fderiv) v
  have equal:V=ᶠ[𝓝 w] fun z=>(-2*ε)*N z/Q z:=by
    filter_upwards [((argument_deriv w).continuousAt.eventually (lt_mem_nhds hp))] with z hz
    exact graph_d ε hz u
  have dn:HasFDerivAt N (u.re • reCLM + u.im • imCLM) w:=
    (reCLM.hasFDerivAt.mul_const u.re).add (imCLM.hasFDerivAt.mul_const u.im)
  have d:=(dn.const_mul (-2*ε)).mul ((hasDerivAt_inv hp.ne').hasFDerivAt.comp w (argument_deriv w))
  change fderiv ℝ (fderiv ℝ f) w v u=_
  rw [←eval,equal.fderiv_eq]
  change fderiv ℝ ((fun z=>(-2*ε*N z)) * ((fun t:ℝ=>t⁻¹) ∘ cylinderLogArgument)) w v=_
  rw [d.fderiv]
  simp [smul_eq_mul,N,div_eq_mul_inv]
  field_simp [hp.ne']
  ring

/-- The radial logarithmic graph is strictly mean-convex outside the cylinder
of squared radius two. Its error term, cubic in the amplitude, is explicit. -/
theorem cylinderLogGraph_operator {ε:ℝ} {w:ℂ} (hq:0<cylinderLogArgument w) :
    cartesianMinimalGraphOperator (cylinderLogGraph ε) w =
       4*ε/(cylinderLogArgument w)^2-
       8*ε^3*(w.re^2+w.im^2)/(cylinderLogArgument w)^3 := by
  simp only [cartesianMinimalGraphOperator,graph_d _ hq,graph_dd _ hq,one_re,one_im,I_re,I_im]
  field_simp [hq.ne']
  dsimp [cylinderLogArgument]
  ring

theorem cylinderLogGraph_operator_pos {ε:ℝ} {w:ℂ} (ep:0<ε) (es:ε≤1/4)
    (r:2≤w.re^2+w.im^2) : 0<cartesianMinimalGraphOperator (cylinderLogGraph ε) w:=by
  have q:0<cylinderLogArgument w:=by dsimp [cylinderLogArgument]; linarith
  rw [cylinderLogGraph_operator q]
  have small:ε^2≤(1/4:ℝ)^2:=pow_le_pow_left₀ ep.le es 2
  have qr:w.re^2+w.im^2≤2*cylinderLogArgument w:=by dsimp [cylinderLogArgument]; linarith
  have key:0<cylinderLogArgument w-2*ε^2*(w.re^2+w.im^2):=by
    nlinarith only [q,qr,mul_le_mul_of_nonneg_right small (show 0≤w.re^2+w.im^2 by positivity)]
  have prod:=mul_pos (show 0<4*ε by positivity) key
  field_simp [q.ne']
  nlinarith only [prod]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cylinderLogGraph_operator
#print axioms TwoAxisHelicoid.Paper.cylinderLogGraph_operator_pos

