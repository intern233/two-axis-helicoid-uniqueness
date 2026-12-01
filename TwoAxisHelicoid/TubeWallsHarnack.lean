import TwoAxisHelicoid.TubeWallsPinchFree
import TwoAxisHelicoid.MinimalGraphDivergenceDifference

/-!
# Harnack control of the gap between pinch-free walls

A thin wrapper. R1 (`f6_walls_pinch_free`) orders the walls on the whole set `V`.
For minimal walls with slopes at most `1/2`, the separation is then a positive
solution of the divergence-form difference equation, and the planar Harnack
inequality of the CM II step (`minimal_graph_separation_harnack`,
MinimalGraphDivergenceDifference) bounds it on every half disk inside `V`. This
gives CM I Corollary II.3.1's "separation `≤ ω^C δ R₂` (by the Harnack inequality)"
without embeddedness of the stable disk.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- **Harnack for the gap between pinch-free walls.** -/
theorem f6_walls_separation_harnack {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ}
    (hp₀ : p₀ ∈ V) (ordered : u₁ p₀ < u₃ p₀) (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀))
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₃ : ∀ z ∈ U, ContDiffAt ℝ 2 u₃ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₃ : ∀ z ∈ U, MinimalGraphEquation u₃ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₃ : ∀ z ∈ U, fderiv ℝ u₃ z 1 ^ 2 + fderiv ℝ u₃ z Complex.I ^ 2 ≤ 1 / 4)
    {c : ℂ} {ρ : ℝ} (radius : 0 < ρ) (inside : closedBall c ρ ⊆ U) (covered : ball c ρ ⊆ V)
    {z w : ℂ} (hz : z ∈ ball c (ρ / 2)) (hw : w ∈ ball c (ρ / 2)) :
    u₃ z - u₁ z ≤ minimalGraphSeparationHarnackConstant * (u₃ w - u₁ w) :=
  minimal_graph_separation_harnack walls.openU radius inside smooth₁ smooth₃ minimal₁ minimal₃
    gradient₁ gradient₃
    (fun y hy => (f6_walls_pinch_free walls scale connected hp₀ ordered present y (covered hy)).1)
    hz hw

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.f6_walls_separation_harnack
