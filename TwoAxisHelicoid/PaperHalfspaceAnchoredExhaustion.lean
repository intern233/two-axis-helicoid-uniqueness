import TwoAxisHelicoid.PaperCompactInNormalRayBall

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- All sufficiently large balls centered along the normal ray exhaust
the halfspace while leaving room for an entire fixed ball around a
prescribed physical point. The positive missing boundary height is uniform. -/
theorem halfspace_exhausting_balls_leave_fixed_anchor_room {m w:E3} (unit:‖m‖=1)
    {K:Set E3} (kc:IsCompact K) (kn:K.Nonempty) (inside:∀ z∈K,0 < inner ℝ z m)
    {d:ℝ} (dp:0≤d) (room:d < inner ℝ w m) :
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ t:ℝ in atTop,0<t-δ ∧ K⊆ball (t • m) (t-δ) ∧
      dist w (t • m)+d<t-δ := by
  obtain ⟨t₀,r,tpos,rpos,rt,near⟩:=compact_strict_halfspace_subset_ball_on_normal_ray kc kn unit inside
  let h:=inner ℝ w m
  let δ:=min ((t₀-r)/2) ((h-d)/2)
  have bp:0<δ:=lt_min (by linarith) (by dsimp [h];linarith)
  have cut:δ<t₀-r:=(min_le_left _ _).trans_lt (by linarith)
  have gap:0<h-(d+δ):=by have :=min_le_right ((t₀-r)/2) ((h-d)/2);dsimp [δ] at *;linarith
  let B:=(‖w‖^2+1)/(2*(h-(d+δ)))
  refine ⟨δ,bp,?_⟩
  filter_upwards [eventually_gt_atTop t₀,eventually_gt_atTop (d+δ),eventually_gt_atTop B] with t large high bound
  have tpos':0<t:=tpos.trans large
  have left:0<t-(d+δ):=sub_pos.mpr high
  have product:‖w‖^2+1<t*(2*(h-(d+δ))):=(div_lt_iff₀ (by positivity)).mp bound
  have size:dist w (t • m)<t-(d+δ):=by
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) left.le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos tpos',unit,mul_one]
    change ‖w‖^2-2*(t*h)+t^2<(t-(d+δ))^2
    nlinarith [sq_nonneg (d+δ)]
  refine ⟨by linarith only [high,dp],?_,by linarith⟩
  intro z zk
  have old:dist z (t₀ • m)<r:=near zk
  have shift:dist (t₀ • m) (t • m)=t-t₀:=by
    rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr large.le),unit,mul_one]
    ring
  exact (dist_triangle z (t₀ • m) (t • m)).trans_lt (by rw [shift];linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.halfspace_exhausting_balls_leave_fixed_anchor_room
