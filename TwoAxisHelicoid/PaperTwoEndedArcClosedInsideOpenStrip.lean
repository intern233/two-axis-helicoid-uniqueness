import TwoAxisHelicoid.RectangleIntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
/-- A continuous two-ended arc has no extra finite cluster points beyond its
two limiting endpoints. No embeddedness of the arc is required. -/
theorem closure_range_real_curve_with_two_limits {E:Type*} [MetricSpace E]
    (f:ℝ→E) (cf:Continuous f) {p q:E} (lo:Tendsto f atBot (𝓝 p)) (hi:Tendsto f atTop (𝓝 q)):
    closure (range f)⊆range f∪{p,q}:=by
  intro z zc
  by_contra! outside
  have miss:z∉range f:=fun h=>outside (Or.inl h)
  have zp:z≠p:=fun h=>outside (Or.inr (Or.inl h))
  have zq:z≠q:=fun h=>outside (Or.inr (Or.inr h))
  let δ:=min (dist z p) (dist z q)/3
  have dp:0<δ:=div_pos (lt_min (dist_pos.mpr zp) (dist_pos.mpr zq)) (by norm_num)
  obtain ⟨a,al⟩:=eventually_atBot.mp (lo.eventually (ball_mem_nhds p dp))
  obtain ⟨b,bl⟩:=eventually_atTop.mp (hi.eventually (ball_mem_nhds q dp))
  let K:=f '' Icc a b
  have kc:IsCompact K:=isCompact_Icc.image cf
  have zk:z∉K:=fun ⟨t,_,eq⟩=>miss ⟨t,eq⟩
  have near:ball z δ ∩ Kᶜ∈𝓝 z:=inter_mem (ball_mem_nhds z dp) (kc.isClosed.isOpen_compl.mem_nhds zk)
  obtain ⟨y,⟨small,nk⟩,⟨t,rfl⟩⟩:=(mem_closure_iff_nhds.mp zc _ near)
  have far{w:E}(h:dist (f t) w<δ)(l:3*δ≤dist z w):False:=by
    have le:=dist_triangle z (f t) w
    rw [dist_comm z (f t)] at le
    exact (by linarith [mem_ball.mp small])
  by_cases ta:t≤a
  · exact far (al t ta) (by dsimp [δ];linarith [min_le_left (dist z p) (dist z q)])
  by_cases tb:b≤t
  · exact far (bl t tb) (by dsimp [δ];linarith [min_le_right (dist z p) (dist z q)])
  exact nk ⟨t,⟨le_of_not_ge ta,le_of_not_ge tb⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closure_range_real_curve_with_two_limits
