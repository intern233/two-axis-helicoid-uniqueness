import TwoAxisHelicoid.PaperSpinSphericalCircleTopology
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Manifold ContDiff
variable {X I:Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]

theorem spin_finite_filled_core_preconnected (K:Set X) (D:I→Set X) (kc:IsClosed K) (dc:∀i,IsClosed (D i))
    (apart:∀i j,i≠j→Disjoint (D i) (D j)) (cover:∀x:X,x∈K ∨ ∃i,x∈D i)
    (bd:∀i,IsPreconnected (K∩D i)):IsPreconnected K:=by
  classical
  apply isPreconnected_closed_iff.mpr
  intro U W uc wc both u w
  by_contra gap
  let P (i:I):Prop:=((K∩D i)∩W).Nonempty
  have free (i:I) (p:P i):Disjoint (K∩U) (D i):=by
    apply disjoint_left.mpr
    rintro x ⟨xk,xu⟩ xd
    obtain ⟨y,⟨yk,_⟩,yw⟩:=isPreconnected_closed_iff.mp (bd i) U W uc wc (fun y hy=>both hy.1) ⟨x,⟨xk,xd⟩,xu⟩ p
    exact gap ⟨y,yk,yw⟩
  let left:=(K∩U)∪⋃i:{i:I // ¬P i},D i.1
  let right:=(K∩W)∪⋃i:{i:I // P i},D i.1
  have lc:IsClosed left:=(kc.inter uc).union (isClosed_iUnion_of_finite (fun i=>dc i.1))
  have rc:IsClosed right:=(kc.inter wc).union (isClosed_iUnion_of_finite (fun i=>dc i.1))
  have all:univ⊆left∪right:=by
    intro x _;rcases cover x with m|⟨i,q⟩
    · rcases both m with h|h
      · exact Or.inl (Or.inl ⟨m,h⟩)
      · exact Or.inr (Or.inl ⟨m,h⟩)
    · by_cases hp:P i
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i,hp⟩,q⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hp⟩,q⟩))
  obtain ⟨a,ak,au⟩:=u;obtain ⟨b,bk,bw⟩:=w
  obtain ⟨z,_,zl,zr⟩:=isPreconnected_closed_iff.mp (isPreconnected_univ (α:=X)) left right lc rc all
    ⟨a,mem_univ _,Or.inl ⟨ak,au⟩⟩ ⟨b,mem_univ _,Or.inl ⟨bk,bw⟩⟩
  rcases zl with zu|zi <;> rcases zr with zw|zj
  · exact gap ⟨z,zu.1,zu.2,zw.2⟩
  · obtain ⟨j,hj⟩:=mem_iUnion.mp zj;exact disjoint_left.mp (free j.1 j.2) zu hj
  · obtain ⟨i,hi⟩:=mem_iUnion.mp zi;exact i.2 ⟨z,⟨zw.1,hi⟩,zw.2⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp zi;obtain ⟨j,hj⟩:=mem_iUnion.mp zj
    exact disjoint_left.mp (apart i.1 j.1 (fun e=>i.2 (e.symm ▸ j.2))) hi hj

namespace SpinHoledSphere
variable {J:Type} [Finite J] (B:SpinHoledSphere J)
omit [Finite J] in
theorem core_cut_inter (j:J):B.core∩(B.disk j).disk (B.cut j)=B.circle j:=by
  ext y;constructor
  · rintro ⟨k,⟨z,hz,rfl⟩⟩
    have lo:B.cut j≤‖z‖:=le_of_not_gt (fun lt=>k (mem_iUnion.mpr ⟨j,z,by simpa only [mem_ball,dist_zero_right] using lt,rfl⟩))
    exact ⟨z,by rw [mem_sphere,dist_zero_right];exact (show ‖z‖≤B.cut j from by simpa only [mem_closedBall,dist_zero_right] using hz).antisymm lo,rfl⟩
  · intro m
    exact ⟨B.circle_inside j m,image_mono sphere_subset_closedBall m⟩

theorem core_preconnected:IsPreconnected B.core:=by
  apply spin_finite_filled_core_preconnected B.core (fun j=>(B.disk j).disk (B.cut j)) B.core_closed (fun j=>((B.disk j).disk_compact (B.margin j).le).isClosed)
  · intro i j ne
    exact (B.apart i j ne).mono (image_mono (closedBall_subset_closedBall (B.margin i).le)) (image_mono (closedBall_subset_closedBall (B.margin j).le))
  · intro x;by_cases m:x∈B.core
    · exact Or.inl m
    · change ¬x∉⋃j,B.openHole j at m
      obtain ⟨j,hj⟩:=mem_iUnion.mp (not_not.mp m)
      exact Or.inr ⟨j,image_mono ball_subset_closedBall hj⟩
  · intro j;rw [B.core_cut_inter];exact (B.circle_connected j).isPreconnected
end SpinHoledSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.core_preconnected
