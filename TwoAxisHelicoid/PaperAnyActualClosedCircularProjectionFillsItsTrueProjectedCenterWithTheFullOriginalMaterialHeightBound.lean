import TwoAxisHelicoid.PaperWindingOneCircleBoundsFullCore
import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- An arbitrary continuous filling of the prescribed round boundary
hits the projected center at an interior parameter. -/
theorem every_continuous_disk_whose_boundary_is_a_positive_round_parameter_hits_its_center
    {f:ℂ→ℂ}(cont:ContinuousOn f (closedBall (0:ℂ) 1)){c:ℂ}{r:ℝ}(rp:0<r)
    (edge:∀t:sphere (0:ℂ) 1,f (t:ℂ)=c+r • (t:ℂ)):
    ∃z∈ball (0:ℂ) 1,f z=c:=by
  have all:∃z∈closedBall (0:ℂ) 1,f z=c:=by
    by_contra! misses
    let F:=fun z:ℂ=>planeOrientationDirection (f z-c)
    have cf:ContinuousOn F (closedBall 0 1):=fun z hz=>
      (planeOrientationDirection_continuousAt (sub_ne_zero.mpr (misses _ hz))).comp_continuousWithinAt (f:=fun z:ℂ=>f z-c) ((cont z hz).sub continuousWithinAt_const)
    have deg:=disk_boundary_winding_zero (p:=0) (r:=1) (by norm_num) cf
    have evalRay(x:OrientationCircle):F (orientationRay x)=x:=by
      let t:sphere (0:ℂ) 1:=⟨orientationRay x,mem_sphere_zero_iff_norm.mpr (orientationRay_norm x)⟩
      change planeOrientationDirection (f (t:ℂ)-c)=x
      rw [edge t,add_sub_cancel_left]
      exact planeOrientationDirection_scaled_ray rp x
    have iden:(fun x:OrientationCircle=>F (0+(1:ℝ) • orientationRay x))=id:=by funext x;simp [evalRay]
    rw [iden] at deg
    exact zero_ne_one (deg.unique orientationCircle_degree_id)
  obtain ⟨z,zc,eq⟩:=all
  refine ⟨z,mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp zc) ?_),eq⟩
  intro norm1
  let t:sphere (0:ℂ) 1:=⟨z,mem_sphere_zero_iff_norm.mpr norm1⟩
  have w:=edge t
  change f z=c+r • z at w
  rw [eq,eq_comm,add_eq_left] at w
  have z0:z=0:=(smul_eq_zero.mp w).resolve_left rp.ne'
  simp [z0] at norm1

/-- A material disk clipped by a single-valued round projected loop
has a point over the center in its open interior. Its whole filling
is trapped between the actual minimum and maximum of any designated
linear physical height on the loop. -/
theorem an_actual_embedded_filling_of_a_round_projected_loop_stays_in_its_full_boundary_slab_and_hits_the_center
    (s:PaperSurface)(F:ℂ→s.carrier)(openF:IsOpenEmbedding F)
    (P:s.carrier→ℂ)(cp:Continuous P){c:ℂ}{r:ℝ}(rp:0<r)
    (circ:∀t:sphere (0:ℂ) 1,P (F (t:ℂ))=c+r • (t:ℂ))
    (H:E3→L[ℝ]ℝ){b B:ℝ}
    (slab:∀t:sphere (0:ℂ) 1,H (coordinateToEuclidean (s.position (F (t:ℂ))))∈Icc b B):
    (∃z∈ball (0:ℂ) 1,P (F z)=c) ∧
      ∀z∈closedBall (0:ℂ) 1,H (coordinateToEuclidean (s.position (F z)))∈Icc b B:=by
  refine ⟨every_continuous_disk_whose_boundary_is_a_positive_round_parameter_hits_its_center
    (cp.comp openF.continuous).continuousOn rp circ,?_⟩
  let K:=F '' closedBall (0:ℂ) 1
  have compact:IsCompact K:=(isCompact_closedBall _ _).image openF.continuous
  have edge(q:s.carrier)(qk:q∈K)(outside:q∉interior K):
      ∃t:sphere (0:ℂ) 1,F (t:ℂ)=q:=by
    obtain ⟨z,zc,rfl⟩:=qk
    have non:z∉ball (0:ℂ) 1:=by
      intro h
      apply outside
      apply (interior_maximal (image_mono ball_subset_closedBall) (openF.isOpenMap _ isOpen_ball))
      exact mem_image_of_mem F h
    refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp zc).antisymm ?_)⟩,rfl⟩
    exact le_of_not_gt (fun lt=>non (mem_ball_zero_iff.mpr lt))
  let t:sphere (0:ℂ) 1:=⟨1,by simp⟩
  have anchor:F (t:ℂ)∈K:=mem_image_of_mem _ (sphere_subset_closedBall t.property)
  have lo:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s H compact
    ⟨_,anchor,(slab t).1⟩ (b:=b) (by
      intro q h off;obtain ⟨v,rfl⟩:=edge q h off;exact (slab v).1)
  have hi:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s (-H) compact
    (b:=-B) ⟨_,anchor,by simpa using (slab t).2⟩ (by
      intro q h off;obtain ⟨v,rfl⟩:=edge q h off;simpa using (slab v).2)
  intro z zc
  have mem:F z∈K:=mem_image_of_mem _ zc
  exact ⟨lo _ mem,by simpa using hi _ mem⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_embedded_filling_of_a_round_projected_loop_stays_in_its_full_boundary_slab_and_hits_the_center
