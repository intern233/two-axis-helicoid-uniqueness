import TwoAxisHelicoid.PaperSpinParamDiskSides
import TwoAxisHelicoid.PaperSpinRoundCircleGermExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace SpinParamDisk
variable (C:SpinParamDisk SpinRiemannSphere) {r:ℝ} (rp:0<r) (cr:r<C.radius)

theorem interior_open (cr:r<C.radius):IsOpen (spinDiskInterior C r):=
  C.chart.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall cr.le).trans C.domain))

theorem interior_boundary_disjoint (cr:r<C.radius):Disjoint (spinDiskInterior C r) (spinDiskBoundary C r):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
  have dom:closedBall (0:ℂ) r⊆C.chart.target:=(closedBall_subset_closedBall cr.le).trans C.domain
  have e:w=v:=C.chart.symm.toOpenPartialHomeomorph.injOn (dom (sphere_subset_closedBall hw)) (dom (ball_subset_closedBall hv)) eq
  exact (show dist w 0=r from hw).not_lt (e ▸ (show dist v 0<r from hv))

theorem exterior_point (rp:0<r) (cr:r<C.radius):((C.disk r)ᶜ).Nonempty:=by
  let t:ℝ:=(r+C.radius)/2
  have tr:r<t:=by dsimp [t];linarith
  have tc:t<C.radius:=by dsimp [t];linarith
  have norm:‖(t:ℂ)‖=t:=by rw [Complex.norm_real,Real.norm_of_nonneg (rp.trans tr).le]
  have far:(t:ℂ)∈C.chart.target:=C.domain (by simpa only [mem_closedBall,dist_zero_right,norm] using tc.le)
  refine ⟨C.chart.symm (t:ℂ),?_⟩
  rintro ⟨z,hz,e⟩
  have eq:z=(t:ℂ):=C.chart.symm.toOpenPartialHomeomorph.injOn (C.domain (closedBall_subset_closedBall cr.le hz)) far e
  have b:‖z‖≤r:=by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [eq,norm] at b
  exact tr.not_ge b

theorem outside_boundary {r:ℝ}:(spinDiskBoundary C r)ᶜ⊆spinDiskInterior C r∪(C.disk r)ᶜ:=by
  intro x h
  by_cases q:x∈C.disk r
  · rw [spin_disk_closed_parts] at q;exact Or.inl (q.resolve_right h)
  · exact Or.inr q

theorem connected_side_in_one (cr:r<C.radius) {S:Set SpinRiemannSphere} (pre:IsPreconnected S)
    (avoid:Disjoint S (spinDiskBoundary C r)):S⊆spinDiskInterior C r ∨ S⊆(C.disk r)ᶜ:=by
  have dis:Disjoint (spinDiskInterior C r) (C.disk r)ᶜ:=Set.disjoint_left.mpr (fun x hx out=>out ((image_mono ball_subset_closedBall) hx))
  exact IsPreconnected.subset_or_subset (C.interior_open cr) (C.disk_compact cr.le).isClosed.isOpen_compl dis
    (fun _ h=>C.outside_boundary (fun k=>Set.disjoint_left.mp avoid h k)) pre

end SpinParamDisk

theorem spin_sphere_diffeomorphism_swaps_disks (A B:SpinParamDisk SpinRiemannSphere) {r s:ℝ}
    (rp:0<r) (sp:0<s) (ar:r<A.radius) (bs:s<B.radius) (F:SpinSphereDiffeomorphism)
    (circle:F '' spinDiskBoundary A r=spinDiskBoundary B s)
    (swap:∃x,x∉A.disk r ∧ F x∈spinDiskInterior B s):
    F '' (A.disk r)ᶜ=spinDiskInterior B s ∧ F '' spinDiskInterior A r=(B.disk s)ᶜ:=by
  have mapBound {x:SpinRiemannSphere} (h:x∈spinDiskBoundary A r):F x∈spinDiskBoundary B s:=by rw [←circle];exact mem_image_of_mem F h
  have bdSub:spinDiskBoundary B s⊆B.disk s:=image_mono sphere_subset_closedBall
  have avoid {S:Set SpinRiemannSphere} (h:Disjoint S (spinDiskBoundary A r)):Disjoint (F '' S) (spinDiskBoundary B s):=by
    rw [←circle];exact Set.disjoint_image_of_injective F.injective h
  have dst:Disjoint (A.disk r)ᶜ (spinDiskBoundary A r):=Set.disjoint_left.mpr (fun x out h=>out (image_mono sphere_subset_closedBall h))
  have notin (x) (h:x∈spinDiskInterior B s):x∈B.disk s:=image_mono ball_subset_closedBall h
  obtain ⟨x,extA,inB⟩:=swap
  have eo:=B.connected_side_in_one bs ((A.both_sides_connected rp ar).2.image F F.continuous.continuousOn) (avoid dst)
  have ei:F '' (A.disk r)ᶜ⊆spinDiskInterior B s:=eo.resolve_right (fun bad=>bad ⟨x,extA,rfl⟩ (notin _ inB))
  have inner:=B.connected_side_in_one bs ((A.both_sides_connected rp ar).1.image F F.continuous.continuousOn) (avoid (A.interior_boundary_disjoint ar))
  have io:F '' spinDiskInterior A r⊆(B.disk s)ᶜ:=by
    apply inner.resolve_left
    intro bad
    obtain ⟨z,out⟩:=B.exterior_point sp bs
    obtain ⟨u,rfl⟩:=F.surjective z
    by_cases bd:u∈spinDiskBoundary A r
    · exact out (bdSub (mapBound bd))
    · rcases A.outside_boundary bd with a|a
      · exact out (notin _ (bad ⟨u,a,rfl⟩))
      · exact out (notin _ (ei ⟨u,a,rfl⟩))
  refine ⟨Subset.antisymm ei ?_,Subset.antisymm io ?_⟩
  · intro z hz
    obtain ⟨v,rfl⟩:=F.surjective z
    have bd:v∉spinDiskBoundary A r:=fun b=>Set.disjoint_left.mp (B.interior_boundary_disjoint bs) hz (circle ▸ mem_image_of_mem F b)
    rcases A.outside_boundary bd with i|e
    · exact False.elim (io ⟨v,i,rfl⟩ (notin _ hz))
    · exact ⟨v,e,rfl⟩
  · intro z hz
    obtain ⟨v,rfl⟩:=F.surjective z
    have bd:v∉spinDiskBoundary A r:=fun b=>hz (bdSub (mapBound b))
    rcases A.outside_boundary bd with i|e
    · exact ⟨v,i,rfl⟩
    · exact False.elim (hz (notin _ (ei ⟨v,e,rfl⟩)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_sphere_diffeomorphism_swaps_disks
