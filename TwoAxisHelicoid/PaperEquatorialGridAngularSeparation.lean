import TwoAxisHelicoid.PaperNonzeroEquatorialGrid

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace

/-- Avoiding proportional balls on a dense equatorial grid forces
a fixed positive angular distance from the equator. -/
theorem angular_separation_of_equatorial_grid_balls (m:E3)(unit:‖m‖=1)
    (g:ℕ→E3)(dense:∀x:E3,inner ℝ x m=0→∀r:ℝ,0<r→∃k:ℕ,dist (g k) x<r)
    {δ:ℝ}(dp:0<δ)(dl:δ≤1)(w:E3)(miss:∀k,δ*‖g k‖≤dist w (g k)):
    δ/8*‖w‖≤|inner ℝ w m|:=by
  by_contra! near
  have wp:0<‖w‖:=by
    by_contra! no
    have ze:‖w‖=0:=le_antisymm no (norm_nonneg _)
    rw [ze,mul_zero] at near
    exact (abs_nonneg _).not_gt near
  let p:=w-inner ℝ w m • m
  have hp:inner ℝ p m=0:=by
    dsimp [p]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  have pd:dist w p=|inner ℝ w m|:=by
    rw [dist_eq_norm,show w-p=inner ℝ w m • m by dsimp [p];abel,norm_smul,unit,mul_one,Real.norm_eq_abs]
  obtain ⟨k,kd⟩:=dense p hp (δ/8*‖w‖) (by positivity)
  have close:dist w (g k)<δ/4*‖w‖:=by linarith [dist_triangle w p (g k),show dist p (g k)=dist (g k) p from dist_comm _ _]
  have scale:δ/4*‖w‖≤‖w‖/4:=by nlinarith [mul_le_mul_of_nonneg_right dl wp.le]
  have ng:‖w‖/2≤‖g k‖:=by
    have triangle:=dist_triangle w (g k) 0
    rw [dist_zero_right,dist_zero_right] at triangle
    linarith
  nlinarith [mul_le_mul_of_nonneg_left ng dp.le,miss k,mul_pos dp wp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_separation_of_equatorial_grid_balls
