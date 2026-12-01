import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A genuine smooth global inverse of an analytic bijection on an open
real domain. No inverse continuity or inverse regularity is assumed. -/
noncomputable section
namespace TwoAxisHelicoid
open Set Filter
open scoped Topology ContDiff

theorem analytic_open_bijection_smooth_inverse {U:Set ℝ} {f:ℝ → ℝ}
    (openU:IsOpen U) (bij:BijOn f U univ) (analytic:AnalyticOnNhd ℝ f U)
    (regular:∀ x∈U,deriv f x≠0) :
    ∃ g:ℝ → ℝ,(∀ y,g y∈U ∧ f (g y)=y) ∧ (∀ x∈U,g (f x)=x) ∧
      ContDiffOn ℝ ∞ f U ∧ ContDiff ℝ ∞ g := by
  classical
  have surj (y:ℝ):∃ x∈U,f x=y:=bij.surjOn (mem_univ y)
  choose g hg using surj
  have left (x:ℝ) (hx:x∈U):g (f x)=x:=bij.injOn (hg (f x)).1 hx (hg (f x)).2
  refine ⟨g,hg,left,analytic.contDiffOn openU.uniqueDiffOn,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  have comp:AnalyticAt ℝ (g ∘ f) (g y):=by
    apply analyticAt_id.congr
    filter_upwards [openU.mem_nhds (hg y).1] with x hx
    exact (left x hx).symm
  have inv:AnalyticAt ℝ g (f (g y)):=
    (analyticAt_comp_iff_of_deriv_ne_zero (analytic _ (hg y).1) (regular _ (hg y).1)).mp comp
  rw [(hg y).2] at inv
  exact inv.contDiffAt

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.analytic_open_bijection_smooth_inverse
