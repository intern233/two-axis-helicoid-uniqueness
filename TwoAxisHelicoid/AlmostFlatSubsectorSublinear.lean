import TwoAxisHelicoid.AlmostFlatSubsectorStrip
import TwoAxisHelicoid.SublinearSeparationEnergyBound

/-!
# From an almost flat multigraph to the input of CM I Prop II.2.12

An `AlmostFlatMultigraph` with `ε ≤ 1/2` is a `SublinearSepMinimalGraph` on its
log-polar region: the graph function is smooth, its graph has zero mean
curvature, and its Cartesian slope is at most `1/2`
(`|∇_w u|² ≤ e^{2 re w}/4`). This is the format consumed by the sublinear
separation estimate (`TwoAxisHelicoid/SublinearSeparation*`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set

/-- An almost flat multigraph with `ε ≤ 1/2` is a `SublinearSepMinimalGraph`. -/
theorem AlmostFlatMultigraph.sublinearSep {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P}
    {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) (hε : 0 ≤ ε) (small : ε ≤ 1 / 2) :
    SublinearSepMinimalGraph u (almostFlatLogRegion ρ₁ ρ₂ α N) where
  smooth := graph.smooth
  minimal := graph.minimal
  gradient w hw := by
    have h := graph.gradient w hw
    have e := Real.exp_pos (2 * w.re)
    have sq : ε ^ 2 ≤ 1 / 4 := by nlinarith
    calc fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := h
      _ ≤ 1 / 4 * Real.exp (2 * w.re) := mul_le_mul_of_nonneg_right sq e.le
      _ = Real.exp (2 * w.re) / 4 := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.AlmostFlatMultigraph.sublinearSep
