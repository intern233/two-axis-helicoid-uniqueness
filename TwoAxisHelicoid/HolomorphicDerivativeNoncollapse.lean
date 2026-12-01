import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Metric Set

/-- Uniform first-derivative control on the inner half disk, directly
from Cauchy's estimate and a bound on the holomorphic function itself. -/
theorem bounded_holomorphic_inner_derivative
    {g : ℂ → ℂ} {r B : ℝ} (positiveR : 0<r)
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B) {z : ℂ} (inside : z∈ball 0 (r/2)) :
    ‖deriv g z‖≤4*B/r := by
  have inclusion : closedBall z (r/4)⊆ball (0:ℂ) r := by
    intro w hw
    have triangle := dist_triangle w z 0
    have hw' := mem_closedBall.mp hw
    have hz' := mem_ball.mp inside
    exact mem_ball.mpr (by linarith)
  have differentiated : DiffContOnCl ℂ g (ball z (r/4)) := by
    refine ⟨?_,?_⟩
    · intro w hw
      exact (analytic w (inclusion (ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt
    · rw [closure_ball z (by linarith : r/4≠0)]
      exact analytic.continuousOn.mono inclusion
  have estimate := norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0<r/4)
    differentiated (fun w hw => bound w (inclusion (sphere_subset_closedBall hw)))
  convert estimate using 1
  ring

/-- A normalized nonzero holomorphic first jet cannot disappear in a
uniformly sized inner disk. This quantitative estimate will supply a
positive local curvature mass for normalized minimal disks. -/
theorem bounded_holomorphic_derivative_noncollapse
    {g : ℂ → ℂ} {r B : ℝ} (positiveR : 0<r) (positiveB : 0<B)
    (analytic : AnalyticOnNhd ℂ g (ball 0 r))
    (bound : ∀ z∈ball 0 r,‖g z‖≤B)
    (center : (1:ℝ)/4≤‖deriv g 0‖)
    {z : ℂ} (inside : ‖z‖<min (r/4) (r^2/(128*B))) :
    (1:ℝ)/8≤‖deriv g z‖ := by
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
  have close : dist (deriv g z) (deriv g 0)≤1/8 := by
    have small := (lt_div_iff₀ (by positivity : 0<128*B)).mp
      (inside.trans_le (min_le_right _ _))
    have estimate : (16*B/r^2)*‖z‖≤1/8 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos positiveR)).mpr
      nlinarith only [small]
    exact difference.trans estimate
  have triangle := dist_triangle (deriv g 0) (deriv g z) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (deriv g 0) (deriv g z)] at triangle
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.bounded_holomorphic_derivative_noncollapse
