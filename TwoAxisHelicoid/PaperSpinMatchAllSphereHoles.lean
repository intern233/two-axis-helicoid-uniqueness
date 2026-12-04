import TwoAxisHelicoid.PaperSpinScaleRoundLoci
import TwoAxisHelicoid.PaperSpinExchangeDiskSides
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

structure SpinBlockMatching {I:Type} (A B:SpinHoledSphere I) (F:SpinSphereDiffeomorphism):Prop where
  disks:∀i,F '' (A.disk i).disk (A.cut i)=(B.disk i).disk (B.cut i)
  circles:∀i,F '' A.circle i=B.circle i

namespace SpinBlockMatching
variable {I:Type} {A B:SpinHoledSphere I} {F:SpinSphereDiffeomorphism} (H:SpinBlockMatching A B F)
include H in
theorem opens (i:I):F '' A.openHole i=B.openHole i:=by
  have cut (M:SpinHoledSphere I):M.openHole i=(M.disk i).disk (M.cut i) \ M.circle i:=by
    rw [spin_disk_closed_parts];ext x;constructor
    · intro h;exact ⟨Or.inl h,fun b=>Set.disjoint_left.mp ((M.disk i).interior_boundary_disjoint (M.margin i)) h b⟩
    · rintro ⟨h,n⟩;exact h.resolve_right n
  rw [cut A,cut B,show F '' ((A.disk i).disk (A.cut i) \ A.circle i)=F '' (A.disk i).disk (A.cut i) \ F '' A.circle i from Set.image_sdiff F.injective _ _,H.disks,H.circles]
include H in
theorem core:F '' A.core=B.core:=by
  change F '' (⋃i,A.openHole i)ᶜ=(⋃i,B.openHole i)ᶜ
  rw [show F '' (⋃i,A.openHole i)ᶜ=(F '' (⋃i,A.openHole i))ᶜ from F.toEquiv.image_compl _,image_iUnion]
  exact congrArg (fun V:Set SpinRiemannSphere=>Vᶜ) (iUnion_congr H.opens)
end SpinBlockMatching

theorem spin_match_spherical_blocks {I:Type} [Finite I] (A B:SpinHoledSphere I):∃F:SpinSphereDiffeomorphism,SpinBlockMatching A B F:=by
  classical
  let :=Fintype.ofFinite I
  let D (M:SpinHoledSphere I) (i:I):=(M.disk i).unitAt (M.positive i)
  have room (M:SpinHoledSphere I) (i:I):1<(D M i).radius:=(M.disk i).unitAt_room (M.positive i) (M.margin i)
  have dis (M:SpinHoledSphere I) (i j:I) (ne:i≠j):Disjoint ((D M i).disk (D M i).radius) ((D M j).disk (D M j).radius):=by
    change Disjoint (((M.disk i).unitAt (M.positive i)).disk _) (((M.disk j).unitAt (M.positive j)).disk _)
    rw [SpinParamDisk.unitAt_full_disk,SpinParamDisk.unitAt_full_disk];exact M.apart i j ne
  obtain ⟨F,_,b,_,_,_,margin,act,_,_⟩:=spin_oriented_disk_matching univ isOpen_univ isPreconnected_univ (D A) (D B)
    (fun _=>1) (fun _=>zero_lt_one) (room A) (room B) (fun _=>subset_univ _) (fun _=>subset_univ _) (dis A) (dis B)
  have induced (i:I) (K:Set ℂ) (ss:K⊆closedBall 0 1):F '' (A.disk i).chart.symm '' ((fun z:ℂ=>z*(A.cut i:ℂ)) '' K)=
        (B.disk i).chart.symm '' ((fun z:ℂ=>z*(B.cut i:ℂ)) '' K):=by
    rw [image_image,image_image,image_image]
    apply Set.EqOn.image_eq
    intro z hz;exact act i z ((show ‖z‖≤1 from by simpa only [mem_closedBall,dist_zero_right] using ss hz).trans (margin i).1.le)
  refine ⟨F,⟨?_,?_⟩⟩
  · intro i;have e:=induced i (closedBall 0 1) (Subset.rfl)
    rw [spin_scale_unit_closedBall (A.positive i),spin_scale_unit_closedBall (B.positive i)] at e;exact e
  · intro i;have e:=induced i (sphere 0 1) sphere_subset_closedBall
    rw [spin_scale_unit_sphere (A.positive i),spin_scale_unit_sphere (B.positive i)] at e;exact e

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_match_spherical_blocks
#print axioms TwoAxisHelicoid.Paper.SpinBlockMatching.core
