import TwoAxisHelicoid.PaperSpinHandleEndComparison
import TwoAxisHelicoid.PaperSpinPhysicalMarkedBlock
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
variable (P:SpinSphereHandlePresentation Y H) (Q:SpinSphereHandlePresentation Z H)

theorem physical_arm_compatible (F:SpinSphereDiffeomorphism) (Hf:SpinBlockMatching P.center Q.center F) (h:H)
    (K:SpinSphereDiffeomorphism) (eq:∀b,∀z∈(P.arm h).circle b,(K:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 z] P.armComparison Q F h):
    ∀x∈spinSphericalPiece P.center P.map∩spinSphericalPiece (P.arm h) (P.armMap h),
    (spinPhysicalMarkedBlock P.map Q.map F:Y→Z)=ᶠ[𝓝 x] spinPhysicalMarkedBlock (P.armMap h) (Q.armMap h) K:=by
  intro x hx
  let f:=spinPhysicalMarkedBlock P.map Q.map F
  have sx:x∈f.source:=Hf.physical_source P.map Q.map P.centerTarget Q.centerTarget hx.1
  have ax:x∈(P.armMap h).source:=spinPiece_inside _ _ (P.armTarget h) hx.2
  have one:∃b,x∈spinSphericalPort P.center P.map (h,b):=by
    rw [P.intersection] at hx
    rcases hx with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  obtain ⟨b,xb⟩:=one
  have ap:(P.armMap h) x∈(P.arm h).circle b:=by
    rw [P.rims] at xb
    obtain ⟨z,zh,rfl⟩:=xb
    rw [show (P.armMap h) ((P.armMap h).symm z)=z from (P.armMap h).right_inv (P.armTarget h ((P.arm h).circle_inside b zh))];exact zh
  have fx:f x∈(Q.armMap h).source:=by
    have hit:f x∈spinSphericalPort Q.center Q.map (h,b):=Hf.physical_port P.map Q.map P.centerTarget (h,b) ▸ mem_image_of_mem f xb
    rw [Q.rims] at hit
    exact spinPiece_inside _ _ (Q.armTarget h) (image_mono ((Q.arm h).circle_inside b) hit)
  filter_upwards [(P.armMap h).open_source.mem_nhds ax,(P.armMap h).toOpenPartialHomeomorph.continuousAt ax (eq b _ ap),
    f.toOpenPartialHomeomorph.continuousAt sx ((Q.armMap h).open_source.mem_nhds fx)] with u au ke qu
  have back:(P.armMap h).symm ((P.armMap h) u)=u:=(P.armMap h).left_inv au
  change K ((P.armMap h) u)=Q.armMap h (Q.map.symm (F (P.map ((P.armMap h).symm ((P.armMap h) u))))) at ke
  rw [back] at ke
  change f u=(Q.armMap h).symm (K ((P.armMap h) u))
  rw [ke];exact ((Q.armMap h).left_inv qu).symm

theorem center_maps_intersection (F:SpinSphereDiffeomorphism) (Hf:SpinBlockMatching P.center Q.center F) (h:H):
    spinPhysicalMarkedBlock P.map Q.map F '' (spinSphericalPiece P.center P.map∩spinSphericalPiece (P.arm h) (P.armMap h))
      =spinSphericalPiece Q.center Q.map∩spinSphericalPiece (Q.arm h) (Q.armMap h):=by
  rw [P.intersection,Q.intersection,image_union,Hf.physical_port P.map Q.map P.centerTarget,Hf.physical_port P.map Q.map P.centerTarget]
end TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.physical_arm_compatible
