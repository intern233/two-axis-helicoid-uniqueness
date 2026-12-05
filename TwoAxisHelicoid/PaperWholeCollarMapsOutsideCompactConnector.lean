import TwoAxisHelicoid.PaperAlternatingPointsOnRoundIdealCircle
import Mathlib.Topology.Semicontinuity.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
/-- Near the whole ideal boundary the image lies uniformly outside any
fixed smaller concentric disk, including across the two chosen ends. -/
theorem round_boundary_coordinate_uniform_outer_collar {p q:ℂ} (qn:q≠0)
    (pq:p≠q) (norm:‖p‖=‖q‖) {b:ℝ} (small:b<1):
    ∃t>‖q‖,∀z:ℂ,‖q‖≤‖z‖→‖z‖<t→b<‖roundBoundaryTwoPointCoordinate p q z‖:=by
  let f:=roundBoundaryTwoPointCoordinate p q
  let A:=closedBall (0:ℂ) (‖q‖+1) ∩ {z:ℂ|‖q‖≤‖z‖}
  have ac:IsCompact A:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have cf:ContinuousOn f A:=fun z hz=>(round_boundary_two_point_continuousAt qn pq norm hz.2).continuousWithinAt
  let K:=A ∩ {z:ℂ|‖f z‖≤b}
  have kc:IsCompact K:=cf.norm.lowerSemicontinuousOn.isCompact_inter_preimage_Iic ac b
  by_cases ne:K.Nonempty
  · obtain ⟨z,zk,least⟩:=kc.exists_isMinOn ne continuous_norm.continuousOn
    have strict:‖q‖<‖z‖:=lt_of_le_of_ne zk.1.2 (by
      intro eq
      have one:=round_boundary_two_point_on_circle qn pq norm eq
      have bound:‖roundBoundaryTwoPointCoordinate p q z‖≤b:=zk.2
      exact small.not_ge (one ▸ bound))
    refine ⟨min ‖z‖ (‖q‖+1),lt_min strict (by linarith),?_⟩
    intro x hx lo
    by_contra! low
    have xk:x∈K:=⟨⟨mem_closedBall_zero_iff.mpr (lo.le.trans (min_le_right _ _)),hx⟩,low⟩
    exact (lo.trans_le (min_le_left _ _)).not_ge (least xk)
  · exact ⟨‖q‖+1,by linarith,fun z hz ht=>lt_of_not_ge (fun hh=>ne ⟨z,⟨mem_closedBall_zero_iff.mpr ht.le,hz⟩,hh⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_boundary_coordinate_uniform_outer_collar
