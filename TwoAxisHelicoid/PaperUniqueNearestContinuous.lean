import TwoAxisHelicoid.TubeNearestPoint
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- A selected nearest point in a fixed closed set depends continuously
on the query wherever its nearest point is unique. -/
theorem continuous_on_unique_nearest_projection {E:Type*} [MetricSpace E] [ProperSpace E]
    {C U:Set E} (closed:IsClosed C) (π:E→E)
    (mem:∀ y∈U,π y∈C) (nearest:∀ y∈U,∀ q∈C,dist y (π y)≤dist y q)
    (unique:∀ y∈U,∀ q∈C,dist y q=dist y (π y)→q=π y) : ContinuousOn π U := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  let F:=C∩(ball (π x) ε)ᶜ
  by_cases empty:F.Nonempty
  · have fc:IsClosed F:=closed.inter isOpen_ball.isClosed_compl
    obtain ⟨w,wf,wh⟩:=fc.exists_infDist_eq_dist empty x
    have farther:dist x (π x)<dist x w:=by
      apply lt_of_le_of_ne (nearest x hx w wf.1)
      intro e
      exact wf.2 ((unique x hx w wf.1 e.symm) ▸ (mem_ball_self ep))
    refine ⟨(dist x w-dist x (π x))/3,div_pos (sub_pos.mpr farther) (by norm_num),?_⟩
    intro y hy near
    by_contra! far
    have yf:π y∈F:=⟨mem y hy,fun h=>not_lt_of_ge far (mem_ball.mp h)⟩
    have low:dist x w≤dist x (π y):=wh ▸ infDist_le_dist_of_mem yf
    have r:=nearest y hy (π x) (mem x hx)
    have a:=dist_triangle x y (π y)
    have b:=dist_triangle y x (π x)
    rw [dist_comm x y] at a
    linarith
  · exact ⟨1,zero_lt_one,fun {y} hy _=>by
      by_contra! far
      exact empty ⟨π y,mem y hy,fun h=>not_lt_of_ge far (mem_ball.mp h)⟩⟩
end
end TwoAxisHelicoid.Paper
