import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TwoAxisHelicoid.AnalyticSelectedScalarInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TwoAxisHelicoid.AnalyticOpenInverse
import TwoAxisHelicoid.PlaneOrientationRay
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex
open scoped Topology ContDiff
/-- A nonzero scalar analytic differential is literally the real component
of a local analytic coordinate and of the actual inverse chart. -/
theorem a_nonzero_real_analytic_scalar_differential_gives_a_true_planar_analytic_coordinate
    {f:ℂ→ℝ}{p:ℂ}(af:AnalyticAt ℝ f p)(nonzero:fderiv ℝ f p≠0):
    ∃e:OpenPartialHomeomorph ℂ ℂ,p∈e.source ∧ (∀z,(e z).re=f z) ∧
      AnalyticAt ℝ e.symm (e p):=by
  let D:=fderiv ℝ f p
  have decomp(u:ℂ):D u=u.re*D 1+u.im*D I:=by
    have basis:u.re • (1:ℂ)+u.im • I=u:=by apply Complex.ext <;> simp
    conv_lhs=>rw [←basis,map_add,map_smul,map_smul]
    rfl
  have select:∃B:ℂ→L[ℝ]ℝ,∀u:ℂ,D u=0→B u=0→u=0:=by
    by_cases d:D 1=0
    · have nz:D I≠0:=by
        intro h;apply nonzero
        ext u
        change D u=0
        simpa only [d,h,mul_zero,add_zero] using decomp u
      refine ⟨Complex.reCLM,?_⟩
      intro u du bu
      change u.re=0 at bu
      have e:=decomp u
      rw [du,bu,zero_mul,zero_add] at e
      exact Complex.ext bu ((mul_eq_zero.mp e.symm).resolve_right nz)
    · refine ⟨Complex.imCLM,?_⟩
      intro u du bu
      change u.im=0 at bu
      have e:=decomp u
      rw [du,bu,zero_mul,add_zero] at e
      exact Complex.ext ((mul_eq_zero.mp e.symm).resolve_right d) bu
  obtain ⟨B,kernel⟩:=select
  let G:=fun z:ℂ=>Complex.equivRealProdCLM.symm (f z,B z)
  let L:=Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (D.prod B)
  have gi:Injective L:=by
    intro x y same
    have dv:D (x-y)=0:=by
      rw [map_sub,sub_eq_zero];exact congrArg Complex.re same
    have bv:B (x-y)=0:=by
      rw [map_sub,sub_eq_zero];exact congrArg Complex.im same
    exact sub_eq_zero.mp (kernel _ dv bv)
  let H:=ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr gi) (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp gi))
  have dg:HasFDerivAt G (H:ℂ→L[ℝ]ℂ) p:=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (af.differentiableAt.hasFDerivAt.prodMk B.hasFDerivAt)
  have ag:ContDiffAt ℝ ω G p:=Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    (af.contDiffAt.prodMk B.contDiff.contDiffAt)
  let e:=ag.toOpenPartialHomeomorph G dg (by simp)
  exact ⟨e,ag.mem_toOpenPartialHomeomorph_source dg (by simp),fun _=>rfl,(ag.to_localInverse dg (by simp)).analyticAt⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_real_analytic_scalar_differential_gives_a_true_planar_analytic_coordinate
