import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

namespace TwoAxisHelicoid
open Set Metric

/-- A linear-weight point selection on a compact metric ball. The selected
ball stays in the original ball, its radius times the selected value retains
the initial scale, and the function increases by at most a factor of two.

This is the elementary point-selection step used in curvature blow-up
arguments. It is not a curvature bound and assumes no geometric estimate.
A related squared-weight formalization is available in
`DifferentialGeometry.Geometry.Metric.PointPicking` at upstream commit
`13c41a632efb8fbf93101c8a20f2a9214ab33240`. -/
theorem compact_ball_linear_point_selection
    {E : Type*} [PseudoMetricSpace E] {q : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (compact : IsCompact (closedBall q (2 * R)))
    (continuous : ContinuousOn f (closedBall q (2 * R))) (positive : 0 < f q) :
    ∃ (p : E) (r : ℝ),
      0 < r ∧ r ≤ R ∧ closedBall p r ⊆ closedBall q (2 * R) ∧
      R * f q ≤ r * f p ∧ 0 < f p ∧
      ∀ y ∈ closedBall p r, f y ≤ 2 * f p := by
  let w : E → ℝ := fun y => (2 * R - dist y q) * f y
  have cw : ContinuousOn w (closedBall q (2 * R)) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).continuousOn).mul continuous
  have center : q ∈ closedBall q (2 * R) := mem_closedBall_self (by linarith)
  obtain ⟨p, member, maximal⟩ := compact.exists_isMaxOn ⟨q, center⟩ cw
  have distance : dist p q ≤ 2 * R := mem_closedBall.mp member
  have initial : 2 * R * f q ≤ (2 * R - dist p q) * f p := by
    have h : w q ≤ w p := maximal center
    simpa only [w, dist_self, sub_zero] using h
  have weighted_positive : 0 < (2 * R - dist p q) * f p :=
    (mul_pos (by linarith) positive).trans_le initial
  have fp : 0 < f p := by
    by_contra no
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr distance) (le_of_not_gt no)
    exact (not_le_of_gt weighted_positive) nonpositive
  have slack : 0 < 2 * R - dist p q :=
    (mul_pos_iff_of_pos_right fp).mp weighted_positive
  let r : ℝ := (2 * R - dist p q) / 2
  have rp : 0 < r := div_pos slack (by norm_num)
  have rR : r ≤ R := by dsimp [r]; linarith [dist_nonneg (x := p) (y := q)]
  have twice : 2 * r = 2 * R - dist p q := by dsimp [r]; ring
  have inside (y : E) (hy : y ∈ closedBall p r) : y ∈ closedBall q (2 * R) := by
    have bound : dist y p ≤ r := mem_closedBall.mp hy
    apply mem_closedBall.mpr
    linarith [dist_triangle y p q]
  refine ⟨p, r, rp, rR, inside, ?_, fp, ?_⟩
  · nlinarith [initial]
  · intro y hy
    by_cases nonnegative : 0 ≤ f y
    · have gap : r ≤ 2 * R - dist y q := by
        have bound : dist y p ≤ r := mem_closedBall.mp hy
        linarith [dist_triangle y p q]
      have lower := mul_le_mul_of_nonneg_right gap nonnegative
      have upper : (2 * R - dist y q) * f y ≤ (2 * R - dist p q) * f p :=
        maximal (inside y hy)
      have comparison : r * f y ≤ r * (2 * f p) := by nlinarith [lower, upper]
      exact (mul_le_mul_iff_right₀ rp).mp comparison
    · exact (le_of_lt (lt_of_not_ge nonnegative)).trans (by linarith)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_ball_linear_point_selection
