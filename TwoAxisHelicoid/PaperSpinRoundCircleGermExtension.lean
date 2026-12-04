import TwoAxisHelicoid.PaperSpinCircleGermSphereExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
abbrev SpinSphereDiffeomorphism:=SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere
abbrev SpinSpherePartialDiffeomorphism:=PartialDiffeomorph Rp Rp SpinRiemannSphere SpinRiemannSphere ∞
def spinUnitSphereCircle:Set SpinRiemannSphere:=SpinRiemannSphere.finite '' sphere (0:ℂ) 1

theorem spin_round_circle_extension (T:SpinSpherePartialDiffeomorphism) (src:spinUnitSphereCircle⊆T.source)
    (image:T '' spinUnitSphereCircle=spinUnitSphereCircle):
    ∃D:SpinSphereDiffeomorphism,∀p∈spinUnitSphereCircle,(D:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] T:=by
  let c:=spinUnderlyingRealChart (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal)
  let P:=c.symm.trans (T.trans c)
  have into {z:ℂ} (hz:z∈sphere (0:ℂ) 1):∃u∈sphere (0:ℂ) 1,T (SpinRiemannSphere.finite z)=SpinRiemannSphere.finite u:=by
    have m:T (SpinRiemannSphere.finite z)∈spinUnitSphereCircle:=image ▸ mem_image_of_mem T (show SpinRiemannSphere.finite z∈spinUnitSphereCircle from ⟨z,hz,rfl⟩)
    obtain ⟨v,hv,e⟩:=m;exact ⟨v,hv,e.symm⟩
  have pd:sphere (0:ℂ) 1⊆P.source:=by
    intro z hz
    obtain ⟨u,_,eq⟩:=into hz
    refine ⟨mem_univ _,src ⟨z,hz,rfl⟩,?_⟩
    change T (SpinRiemannSphere.finite z)∈c.source
    rw [eq];exact ⟨u,mem_univ _,rfl⟩
  have reads {z u:ℂ} (e:T (SpinRiemannSphere.finite z)=SpinRiemannSphere.finite u):P z=u:=congrArg c e
  have onto:P '' sphere (0:ℂ) 1=sphere (0:ℂ) 1:=by
    ext u;constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨v,hv,e⟩:=into hz
      exact reads e ▸ hv
    · intro hu
      have rev:SpinRiemannSphere.finite u∈T '' spinUnitSphereCircle:=by rw [image];exact ⟨u,hu,rfl⟩
      obtain ⟨_,⟨z,hz,rfl⟩,e⟩:=rev
      exact ⟨z,hz,reads e⟩
  let E:SpinUnitCircleGerm:=⟨P,pd,onto⟩
  obtain ⟨D,eq⟩:=E.extend_germs
  refine ⟨D,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have finite:SpinRiemannSphere.finite z∈c.source:=⟨z,mem_univ _,rfl⟩
  have target:T (SpinRiemannSphere.finite z)∈c.source:=(pd hz).2.2
  have cc:=T.toOpenPartialHomeomorph.continuousAt (src ⟨z,hz,rfl⟩)
  filter_upwards [c.open_source.mem_nhds finite,c.toOpenPartialHomeomorph.continuousAt finite (eq z hz),
    cc (c.open_source.mem_nhds target)] with x hx he tx
  obtain ⟨v,_,rfl⟩:=hx
  obtain ⟨w,_,tw⟩:=tx
  change D (SpinRiemannSphere.finite v)=SpinRiemannSphere.finite (P v) at he
  exact he.trans ((congrArg SpinRiemannSphere.finite (reads tw.symm)).trans tw)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_round_circle_extension
