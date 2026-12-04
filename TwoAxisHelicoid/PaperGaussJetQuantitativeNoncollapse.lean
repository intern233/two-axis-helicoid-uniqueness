import TwoAxisHelicoid.HolomorphicDerivativeNoncollapse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set
/-- A uniform nonzero lower curvature jet persists on an explicit disk, with arbitrary positive normalization. -/
theorem bounded_holomorphic_derivative_preserves_half_lower_bound
    {g : ℂ → ℂ} {r B d : ℝ} (_dp:0<d) (positiveR : 0<r) (positiveB : 0<B)
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B)
    (center : d≤‖deriv g 0‖)
    {z : ℂ} (inside : ‖z‖<min (r/4) ((d*r^2)/(32*B))) :
    d/2≤‖deriv g z‖ := by
  have half : ball (0:ℂ) (r/2)⊆ball (0:ℂ) r := ball_subset_ball (by linarith)
  have zero : (0:ℂ)∈ball (0:ℂ) (r/2) := mem_ball_self (by linarith)
  have derivativeBound (w : ℂ) (hw : w∈ball (0:ℂ) (r/2)) : ‖deriv g w‖≤4*B/r :=
    bounded_holomorphic_inner_derivative positiveR analytic bound hw
  have holomorphic : DifferentiableOn ℂ (deriv g) (ball 0 (r/2)) :=
    (analytic.deriv.mono half).differentiableOn
  have maps : MapsTo (deriv g) (ball 0 (r/2)) (closedBall (deriv g 0) (8*B/r)) := by
    intro w hw
    apply mem_closedBall.mpr
    calc
      dist (deriv g w) (deriv g 0)≤‖deriv g w‖+‖deriv g 0‖ := dist_le_norm_add_norm _ _
      _ ≤ 4*B/r+4*B/r := add_le_add (derivativeBound w hw) (derivativeBound 0 zero)
      _ = 8*B/r := by ring
  have zhalf : z∈ball (0:ℂ) (r/2) := mem_ball_zero_iff.mpr
    (lt_of_lt_of_le (inside.trans_le (min_le_left _ _)) (by linarith))
  have difference := dist_le_div_mul_dist_of_mapsTo_ball holomorphic maps zhalf
  rw [dist_zero_right] at difference
  have coefficient : (8*B/r)/(r/2)=16*B/r^2 := by field_simp;ring
  rw [coefficient] at difference
  have close : dist (deriv g z) (deriv g 0)≤d/2 := by
    have small := (lt_div_iff₀ (by positivity : 0<32*B)).mp
      (inside.trans_le (min_le_right _ _))
    have estimate : (16*B/r^2)*‖z‖≤d/2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos positiveR)).mpr
      nlinarith only [small]
    exact difference.trans estimate
  have triangle := dist_triangle (deriv g 0) (deriv g z) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (deriv g 0) (deriv g z)] at triangle
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_holomorphic_derivative_preserves_half_lower_bound
