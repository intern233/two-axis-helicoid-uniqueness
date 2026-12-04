import TwoAxisHelicoid.PaperHalfspaceAnchoredExhaustion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem closed_ball_below_center_height_lies_in_open_halfspace {m w:E3} (unit:‖m‖=1)
    {d:ℝ} (lt:d < inner ℝ w m) : closedBall w d⊆{v:E3|0 < inner ℝ v m}:=by
  intro v vin
  have estimate:=abs_real_inner_le_norm (w-v) m
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm,dist_comm] at estimate
  have vd:dist v w≤d:=vin
  change 0 < inner ℝ v m
  linarith [le_abs_self (inner ℝ w m-inner ℝ v m)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_ball_below_center_height_lies_in_open_halfspace
