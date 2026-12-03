import TwoAxisHelicoid.DiskMobiusDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology

/-- Every compact test support in a canonical uniformization fits in two concentric parameter disks whose larger closed disk stays in the full target. -/
theorem canonical_compact_test_has_nested_radii {Ω K:Set ℂ} (domain:Ω=univ ∨ Ω=ball 0 1)
    (kc:IsCompact K) (inside:K⊆Ω):∃ r R:ℝ,0<r ∧ r<R ∧ K⊆ball 0 r ∧ closedBall (0:ℂ) R⊆Ω := by
  rcases domain with rfl|rfl
  · obtain ⟨r,rp,sub⟩:=kc.isBounded.subset_ball_lt 0 (0:ℂ)
    exact ⟨r,r+1,rp,by linarith,sub,subset_univ _⟩
  · rcases K.eq_empty_or_nonempty with rfl|ne
    · exact ⟨1/4,1/2,by norm_num,by norm_num,empty_subset _,closedBall_subset_ball (by norm_num)⟩
    · obtain ⟨z,hz,extreme⟩:=kc.exists_isMaxOn ne (show ContinuousOn (fun z:ℂ=>‖z‖) K from continuous_norm.continuousOn)
      have small:‖z‖<1:=by simpa only [mem_ball,dist_zero_right] using inside hz
      obtain ⟨r,larger,rs⟩:=exists_between small
      obtain ⟨R,largerR,Rs⟩:=exists_between rs
      refine ⟨r,R,(norm_nonneg z).trans_lt larger,largerR,?_,closedBall_subset_ball Rs⟩
      intro w hw
      simp only [mem_ball,dist_zero_right]
      exact (extreme hw).trans_lt larger

end TwoAxisHelicoid.Paper
