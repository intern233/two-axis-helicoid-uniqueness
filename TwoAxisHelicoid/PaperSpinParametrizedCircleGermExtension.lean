import TwoAxisHelicoid.PaperSpinRoundCircleGermExtension
import TwoAxisHelicoid.PaperSpinSphereDiskNormalization
import TwoAxisHelicoid.PaperSpinCoreBoundaryDescription
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_parametrized_circle_extension (C D:SpinParamDisk SpinRiemannSphere) {r s:ℝ} (rp:0<r) (sp:0<s)
    (cr:r<C.radius) (dr:s<D.radius) (T:SpinSpherePartialDiffeomorphism)
    (src:spinDiskBoundary C r⊆T.source) (map:T '' spinDiskBoundary C r=spinDiskBoundary D s):
    ∃F:SpinSphereDiffeomorphism,∀p∈spinDiskBoundary C r,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] T:=by
  obtain ⟨N,b,rb,_,_,ne⟩:=C.normalize_on_sphere rp cr
  obtain ⟨M,c,sc,_,_,me⟩:=D.normalize_on_sphere sp dr
  have enc:N '' spinDiskBoundary C r=spinUnitSphereCircle:=C.normalize_boundary rp rb.le N ne
  have dec:M '' spinDiskBoundary D s=spinUnitSphereCircle:=D.normalize_boundary sp sc.le M me
  let S:SpinSpherePartialDiffeomorphism:=N.symm.toPartialDiffeomorph.trans (T.trans M.toPartialDiffeomorph)
  have source {x} (h:x∈spinUnitSphereCircle):N.symm x∈spinDiskBoundary C r:=by
    rw [←enc] at h
    obtain ⟨p,pd,rfl⟩:=h
    rw [N.symm_apply_apply];exact pd
  have target (x:SpinRiemannSphere):S x=M (T (N.symm x)):=rfl
  have srcS:spinUnitSphereCircle⊆S.source:=fun x h=>⟨mem_univ _,src (source h),mem_univ _⟩
  have surj:S '' spinUnitSphereCircle=spinUnitSphereCircle:=by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩
      rw [target,←dec]
      exact mem_image_of_mem M (by rw [←map];exact mem_image_of_mem T (source hx))
    · intro hy
      rw [←dec] at hy
      obtain ⟨v,hv,rfl⟩:=hy
      rw [←map] at hv
      obtain ⟨u,hu,rfl⟩:=hv
      exact ⟨N u,enc ▸ mem_image_of_mem N hu,(target _).trans (congrArg (fun w=>M (T w)) (N.symm_apply_apply u))⟩
  obtain ⟨K,fix⟩:=spin_round_circle_extension S srcS surj
  refine ⟨N.trans (K.trans M.symm),?_⟩
  intro x hx
  have v:N x∈spinUnitSphereCircle:=enc ▸ mem_image_of_mem N hx
  filter_upwards [N.continuous.continuousAt (fix _ v)] with z eq
  change K (N z)=S (N z) at eq
  change M.symm (K (N z))=T z
  rw [eq,target,N.symm_apply_apply,M.symm_apply_apply]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_parametrized_circle_extension
