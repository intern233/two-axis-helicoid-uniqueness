import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Comp
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem spin_smooth_inverse_chart_neighborhood (e : OpenPartialHomeomorph E F) {x:E} (src : x∈e.source)
    (sm : ∀ᶠ w in 𝓝 x,ContDiffAt ℝ ∞ e w) {A:E ≃L[ℝ] F} (da : HasFDerivAt e (A:E→L[ℝ]F) x) :
    ∀ᶠ z in 𝓝 (e x),ContDiffAt ℝ ∞ e.symm z := by
  have ix : (fderiv ℝ e x).IsInvertible := ⟨A,da.fderiv.symm⟩
  have good : ∀ᶠ w in 𝓝 x,(fderiv ℝ e w).IsInvertible :=
    (sm.self_of_nhds.fderiv_right (m:=0) (by simp)).continuousAt ix.eventually_nhds
  rw [←e.map_nhds_eq src,Filter.eventually_map]
  filter_upwards [good,sm,e.open_source.mem_nhds src] with w iw sw ws
  obtain ⟨L,eq⟩ := iw
  have dl : HasFDerivAt e (L:E→L[ℝ]F) w := eq ▸ (sw.differentiableAt (by simp)).hasFDerivAt
  apply e.contDiffAt_symm (e.map_source ws) (f₀':=L)
  · rwa [e.left_inv ws]
  · rwa [e.left_inv ws]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_smooth_inverse_chart_neighborhood
