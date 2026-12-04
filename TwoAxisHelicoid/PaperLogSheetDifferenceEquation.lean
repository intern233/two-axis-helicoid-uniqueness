import TwoAxisHelicoid.PaperConormalLogEquation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

def logSheetPrincipal (u:ℂ→ℝ)(z:ℂ):Fin 2→Fin 2→ℝ:=
  let e:=Real.exp (-2*z.re)
  let p:=parabolicD 0 u z
  let q:=parabolicD 1 u z
  ![![1+e*q^2,-e*p*q],![-e*p*q,1+e*p^2]]

def logSheetDrift (u v:ℂ→ℝ)(z:ℂ):Fin 2→ℝ:=
  let e:=Real.exp (-2*z.re)
  let p:=parabolicD 0 u z
  let q:=parabolicD 1 u z
  let r:=parabolicD 0 v z
  let s:=parabolicD 1 v z
  let h₀₀:=parabolicD 0 (parabolicD 0 v) z
  let h₁₁:=parabolicD 1 (parabolicD 1 v) z
  let hm:=parabolicD 0 (parabolicD 1 v) z+parabolicD 1 (parabolicD 0 v) z
  ![e*((p+r)*h₁₁-q*hm+(p^2+p*r+r^2+q^2)),e*((q+s)*h₀₀-r*hm+r*(q+s))]

/-- Subtraction of two actual smooth logarithmic minimal equations,
including the first order terms coming from the lower graph Hessian
and the polar metric. -/
theorem physical_log_minimal_difference_equation {u v:ℂ→ℝ}{z:ℂ}
    (su:ContDiffAt ℝ ∞ u z)(sv:ContDiffAt ℝ ∞ v z)
    (eu:physicalLogMinimalEquation u z)(ev:physicalLogMinimalEquation v z):
    parabolicOp (logSheetPrincipal u) (logSheetDrift u v) (fun w=>u w-v w) z=0:=by
  let w:=fun t=>u t-v t
  have sub(i:Fin 2)(t:ℂ)(a:DifferentiableAt ℝ u t)(b:DifferentiableAt ℝ v t):
      parabolicD i w t=parabolicD i u t-parabolicD i v t:=by
    change fderiv ℝ (u-v) t (parabolicBasis i)=_
    rw [(a.hasFDerivAt.sub b.hasFDerivAt).fderiv];rfl
  have ord(i:Fin 2):parabolicD i w z=parabolicD i u z-parabolicD i v z:=sub i z
    (su.differentiableAt (by simp)) (sv.differentiableAt (by simp))
  have hess(i j:Fin 2):parabolicD i (parabolicD j w) z=
      parabolicD i (parabolicD j u) z-parabolicD i (parabolicD j v) z:=by
    have e:parabolicD j w=ᶠ[𝓝 z] fun t=>parabolicD j u t-parabolicD j v t:=by
      have s1:ContDiffAt ℝ 1 u z:=su.of_le (by simp)
      have s2:ContDiffAt ℝ 1 v z:=sv.of_le (by simp)
      filter_upwards [s1.eventually (by simp),s2.eventually (by simp)] with t a b
      exact sub j t (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)
    have du:=(parabolicD_smooth_infty su j).differentiableAt (by simp)
    have dv:=(parabolicD_smooth_infty sv j).differentiableAt (by simp)
    rw [parabolicD,e.fderiv_eq]
    change fderiv ℝ (parabolicD j u-parabolicD j v) z (parabolicBasis i)=_
    rw [(du.hasFDerivAt.sub dv.hasFDerivAt).fderiv];rfl
  change parabolicOp (logSheetPrincipal u) (logSheetDrift u v) w z=0
  simp only [parabolicOp,Fin.sum_univ_two,logSheetPrincipal,logSheetDrift,Matrix.cons_val_zero,Matrix.cons_val_one,
    hess,ord]
  dsimp only [physicalLogMinimalEquation] at eu ev
  linear_combination eu-ev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_log_minimal_difference_equation
