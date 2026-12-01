import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology ContDiff

/-- A selected scalar inverse is analytic when the equation is locally
analytic with nonzero derivative and uniqueness holds in an open
interval. Continuity of the selected inverse is derived, not assumed. -/
theorem analytic_selected_scalar_inverse {F u : ℝ → ℝ} {I J : Set ℝ} {b : ℝ}
    (openI : IsOpen I) (openJ : IsOpen J) (inside : b∈J)
    (selection : ∀ t∈J, u t∈I ∧ F (u t)=t) (injective : InjOn F I)
    (analytic : AnalyticAt ℝ F (u b)) (nonzero : deriv F (u b)≠0) :
    AnalyticAt ℝ u b := by
  let D := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv F (u b)) nonzero)
  have derivative : HasFDerivAt F (D : ℝ →L[ℝ] ℝ) (u b) := by
    convert analytic.differentiableAt.hasDerivAt.hasFDerivAt using 1
    ext
    simp [D,ContinuousLinearEquiv.unitsEquivAut_apply,mul_comm]
  have smooth : ContDiffAt ℝ ω F (u b) := analytic.contDiffAt
  let e := smooth.toOpenPartialHomeomorph F derivative (by simp)
  have source : u b∈e.source := smooth.mem_toOpenPartialHomeomorph_source derivative (by simp)
  have center : F (u b)=b := (selection b inside).2
  have target : b∈e.target := center ▸ e.map_source source
  have back : e.symm b=u b :=
    (congrArg e.symm center.symm).trans (e.left_inv source)
  have ainv : AnalyticAt ℝ e.symm b := by
    rw [←center]
    exact (smooth.to_localInverse derivative (by simp)).analyticAt
  have nearby : ∀ᶠ t in 𝓝 b, e.symm t∈I := by
    apply (e.continuousAt_symm target).eventually
    rw [back]
    exact openI.mem_nhds (selection b inside).1
  have equal : u=ᶠ[𝓝 b] e.symm := by
    filter_upwards [openJ.mem_nhds inside,e.open_target.mem_nhds target,nearby] with t tj te ti
    apply injective (selection t tj).1 ti
    exact (selection t tj).2.trans (e.right_inv te).symm
  exact ainv.congr equal.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analytic_selected_scalar_inverse
