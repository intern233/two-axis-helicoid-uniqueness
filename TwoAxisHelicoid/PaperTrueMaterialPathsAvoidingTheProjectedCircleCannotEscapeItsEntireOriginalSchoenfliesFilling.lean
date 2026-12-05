import TwoAxisHelicoid.PaperAnyActualClosedCircularProjectionFillsItsTrueProjectedCenterWithTheFullOriginalMaterialHeightBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- The only way to leave the interior of an actual material disk is to
meet its actual rim. The condition is on the full track in the surface,
not merely on either endpoint. -/
theorem a_connected_material_set_avoiding_a_true_round_rim_stays_in_its_original_filling
    {M:Type*}[TopologicalSpace M][T2Space M](F:ℂ→M)(embed:IsOpenEmbedding F)
    (T:Set M)(conn:IsPreconnected T)(meets:(T∩F '' ball (0:ℂ) 1).Nonempty)
    (miss:Disjoint T (F '' sphere (0:ℂ) 1)):
    T⊆F '' ball (0:ℂ) 1:=by
  let U:=F '' ball (0:ℂ) 1
  let K:=F '' closedBall (0:ℂ) 1
  have op:IsOpen U:=embed.isOpenMap _ isOpen_ball
  have kc:IsClosed K:=((isCompact_closedBall _ _).image embed.continuous).isClosed
  have sub:U⊆K:=image_mono ball_subset_closedBall
  have cover:T⊆U∪Kᶜ:=by
    intro q qt
    by_cases mem:q∈K
    · left
      obtain ⟨z,zc,rfl⟩:=mem
      refine ⟨z,mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp zc) ?_),rfl⟩
      intro eq
      exact Set.disjoint_left.mp miss qt ⟨z,mem_sphere_zero_iff_norm.mpr eq,rfl⟩
    · exact Or.inr mem
  exact conn.subset_left_of_subset_union op kc.isOpen_compl (Set.disjoint_left.mpr (fun _ h n=>n (sub h))) cover meets

/-- Sharp spatial form for physical short paths: a projected rim a fixed
distance from the target cannot be crossed by a path in a smaller ball. -/
theorem true_material_points_joined_inside_a_ball_not_meeting_the_rim_share_the_same_disk_interior
    {M:Type*}[TopologicalSpace M][T2Space M](F:ℂ→M)(embed:IsOpenEmbedding F)
    (X:M→E3){o:E3}{ρ:ℝ}(rim:∀t:sphere (0:ℂ) 1,X (F (t:ℂ))∉ball o ρ)
    {u v:M}(uInterior:u∈F '' ball (0:ℂ) 1)(join:JoinedIn (X ⁻¹' ball o ρ) u v):
    v∈F '' ball (0:ℂ) 1:=by
  obtain ⟨γ,inBall⟩:=join
  have pathIn:range γ⊆F '' ball (0:ℂ) 1:=by
    apply a_connected_material_set_avoiding_a_true_round_rim_stays_in_its_original_filling F embed (range γ)
      (isPreconnected_range γ.continuous)
    · exact ⟨u,⟨0,γ.source⟩,uInterior⟩
    · apply Set.disjoint_left.mpr
      rintro q ⟨t,rfl⟩ ⟨z,zs,eq⟩
      exact rim ⟨z,zs⟩ (eq.symm ▸ inBall t)
  exact pathIn ⟨1,γ.target⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_material_points_joined_inside_a_ball_not_meeting_the_rim_share_the_same_disk_interior
