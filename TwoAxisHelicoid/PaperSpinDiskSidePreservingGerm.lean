import TwoAxisHelicoid.PaperSpinExchangeDiskSides
import TwoAxisHelicoid.PaperSpinParametrizedCircleGermExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped ContDiff Manifold

theorem spin_exterior_image_into_exterior (A B:SpinParamDisk SpinRiemannSphere) {r s:ℝ} (rp:0<r) (sp:0<s)
    (ar:r<A.radius) (bs:s<B.radius) (F:SpinSphereDiffeomorphism)
    (bd:F '' spinDiskBoundary A r=spinDiskBoundary B s) (same:∃x,x∉A.disk r ∧ F x∉B.disk s):
    MapsTo F (A.disk r)ᶜ (B.disk s)ᶜ:=by
  obtain ⟨p,po,qo⟩:=same
  intro x h fx
  rw [spin_disk_closed_parts] at fx
  rcases fx with inner|circle
  · have flip:=spin_sphere_diffeomorphism_swaps_disks A B rp sp ar bs F bd ⟨x,h,inner⟩
    have k:F p∈spinDiskInterior B s:=flip.1 ▸ mem_image_of_mem F po
    exact qo (image_mono ball_subset_closedBall k)
  · rw [←bd] at circle
    obtain ⟨u,hu,e⟩:=circle
    exact h (image_mono sphere_subset_closedBall (F.injective e ▸ hu))

theorem spin_sphere_diffeomorphism_preserves_disks (A B:SpinParamDisk SpinRiemannSphere) {r s:ℝ} (rp:0<r) (sp:0<s)
    (ar:r<A.radius) (bs:s<B.radius) (F:SpinSphereDiffeomorphism)
    (bd:F '' spinDiskBoundary A r=spinDiskBoundary B s) (same:∃x,x∉A.disk r ∧ F x∉B.disk s):
    F '' A.disk r=B.disk s:=by
  obtain ⟨x,hx,hy⟩:=same
  have fi:=spin_exterior_image_into_exterior A B rp sp ar bs F bd ⟨x,hx,hy⟩
  have rev:F.symm '' spinDiskBoundary B s=spinDiskBoundary A r:=by
    rw [←bd,image_image];exact (Set.EqOn.image_eq (fun p _=>F.symm_apply_apply p)).trans (image_id _)
  have back:=spin_exterior_image_into_exterior B A sp rp bs ar F.symm rev ⟨F x,hy,by simpa only [F.symm_apply_apply] using hx⟩
  ext y;constructor
  · rintro ⟨p,h,rfl⟩
    by_contra no
    exact back no (by simpa only [F.symm_apply_apply] using h)
  · intro h
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    by_contra missing
    exact fi missing (by simpa only [F.apply_symm_apply] using h)

theorem spin_seam_disk_extension (C D:SpinParamDisk SpinRiemannSphere) {r s:ℝ} (rp:0<r) (sp:0<s)
    (cr:r<C.radius) (ds:s<D.radius) (T:SpinSpherePartialDiffeomorphism) (src:spinDiskBoundary C r⊆T.source)
    (image:T '' spinDiskBoundary C r=spinDiskBoundary D s)
    (side:∃p∈spinDiskBoundary C r,p∈closure ((C.disk r)ᶜ ∩ T ⁻¹' (D.disk s)ᶜ)):
    ∃F:SpinSphereDiffeomorphism,F '' C.disk r=D.disk s ∧
      ∀p∈spinDiskBoundary C r,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] T:=by
  obtain ⟨F,eq⟩:=spin_parametrized_circle_extension C D rp sp cr ds T src image
  have bd:F '' spinDiskBoundary C r=spinDiskBoundary D s:=(Set.EqOn.image_eq (fun p hp=>(eq p hp).self_of_nhds)).trans image
  obtain ⟨p,hp,near⟩:=side
  have often:(∃ᶠ x in 𝓝 p,x∈(C.disk r)ᶜ ∩ T ⁻¹' (D.disk s)ᶜ):=mem_closure_iff_frequently.mp near
  obtain ⟨x,h,e⟩:=(often.and_eventually (eq p hp)).exists
  exact ⟨F,spin_sphere_diffeomorphism_preserves_disks C D rp sp cr ds F bd ⟨x,h.1,e.symm ▸ h.2⟩,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_seam_disk_extension
