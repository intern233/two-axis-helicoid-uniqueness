import TwoAxisHelicoid.PaperAUnivalentOmittedValueBoundsRelativeMotionInTheInnerComplexDisk
import TwoAxisHelicoid.PaperAnyInjectivePlanarDiskAvoidingThePunctureHasAZeroCenteredRiemannCoordinate
import TwoAxisHelicoid.PaperHolomorphicChangesOfTargetPreserveTheActualPlanarDistortionInequality
import TwoAxisHelicoid.PaperUniformBoundedDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Topology Function
open scoped Topology ContDiff
/-- Bound displacement relative to the actual central distance from the
puncture for every embedded disk of bounded distortion. Neither a bound on
the target nor a positive lower bound on the central distance is required. -/
theorem every_large_bounded_distortion_puncture_avoiding_disk_has_small_relative_central_oscillation
    {K ε:ℝ}(kp:0<K)(ep:0<ε):
    ∃B:ℝ,1<B ∧ ∀e:OpenPartialHomeomorph ℂ ℂ,closedBall (0:ℂ) B⊆e.source →
      (∀z∈ball (0:ℂ) B,e z≠0) →
      (∀z:ℂ,0<‖z‖→‖z‖≤B→ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0<‖z‖→‖z‖≤B→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ∀z∈closedBall (0:ℂ) 1,‖e z-e 0‖<ε*‖e 0‖:=by
  obtain ⟨s,C,sp,_,cp,relative⟩:=a_univalent_zero_free_disk_moves_only_by_its_center_norm_times_the_parameter_distance
  let δ:=min s (ε/C)
  have dp:0<δ:=lt_min sp (div_pos ep cp)
  obtain ⟨R,large,tame⟩:=bounded_distortion_large_disk_small_center kp dp
  let B:=R+1
  have rb:R<B:=lt_add_one _
  have bp:0<B:=zero_lt_one.trans (large.trans rb)
  refine ⟨B,large.trans rb,?_⟩
  intro e dom om diff distort
  obtain ⟨h,hs,ht,h0,hhol,inv,inj,nz,back0⟩:=an_injective_puncture_avoiding_disk_has_a_centered_biholomorphic_target_coordinate
    e bp (ball_subset_closedBall.trans dom) om
  let t:=e.trans h
  have subset:closedBall (0:ℂ) R⊆ball 0 B:=closedBall_subset_ball rb
  have imageAt {q:ℂ}(hq:q∈ball (0:ℂ) B):e q∈h.source:=hs.symm ▸ mem_image_of_mem e hq
  have source:closedBall (0:ℂ) R⊆t.source:=fun q hq=>⟨dom (ball_subset_closedBall (subset hq)),imageAt (subset hq)⟩
  have est:=tame t source (fun q hq=>by
    have v:=h.map_source (imageAt (ball_subset_ball rb.le hq))
    rw [ht] at v
    exact (mem_ball_zero_iff.mp v).le) (fun q qp qR=>by
      have loc:=hhol _ (imageAt (subset (mem_closedBall_zero_iff.mpr qR)))
      change ContDiffAt ℝ 1 (⇑h ∘ ⇑e) q
      have hh:ContDiffAt ℂ 1 h (e q):=loc.contDiffAt
      exact (hh.restrict_scalars ℝ).comp q (diff q qp (qR.trans rb.le))) (fun q qp qR=>by
        exact a_holomorphic_target_coordinate_preserves_the_full_planar_distortion_bound (f:=⇑e) (g:=⇑h)
          ((diff q qp (qR.trans rb.le)).differentiableAt (by norm_num))
          (hhol _ (imageAt (subset (mem_closedBall_zero_iff.mpr qR)))).differentiableAt (distort q qp (qR.trans rb.le)))
  intro z hz
  have small:‖t z‖<δ:=by
    simpa only [t,OpenPartialHomeomorph.trans_apply,h0,dist_zero_right] using est z hz 0 (mem_closedBall_self zero_le_one)
  have tz:t z∈closedBall (0:ℂ) s:=mem_closedBall_zero_iff.mpr (small.le.trans (min_le_left _ _))
  have rep:h.symm (t z)=e z:=h.left_inv (imageAt (subset (closedBall_subset_closedBall large.le hz)))
  have first:=relative h.symm inv inj nz (t z) tz
  rw [rep,back0] at first
  have val:0<‖e 0‖:=norm_pos_iff.mpr (om 0 (mem_ball_self bp))
  have sc:C*‖t z‖<ε:=by
    have lt:=((lt_div_iff₀ cp).mp (small.trans_le (min_le_right s (ε/C))))
    simpa only [mul_comm] using lt
  exact first.trans_lt (by nlinarith [mul_lt_mul_of_pos_right sc val])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_bounded_distortion_puncture_avoiding_disk_has_small_relative_central_oscillation
