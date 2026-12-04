import TwoAxisHelicoid.PaperSpinHoledSphereSeamCollars
import TwoAxisHelicoid.PaperSpinParametrizedCircleGermExtension
import TwoAxisHelicoid.PaperSpinExchangeDiskSides
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable (Y I J:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinTwoSphericalPieces where
  A:SpinHoledSphere I
  B:SpinHoledSphere J
  c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  d:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  i:I
  j:J
  leftTarget:A.core⊆c.target
  rightTarget:B.core⊆d.target
  shared:spinSphericalPort B d j=spinSphericalPort A c i
  onlySeam:spinSphericalPiece A c ∩ spinSphericalPiece B d⊆spinSphericalPort A c i

variable {Y I J}
namespace SpinTwoSphericalPieces
variable (P:SpinTwoSphericalPieces Y I J)
abbrev seamA:Set SpinRiemannSphere:=P.A.circle P.i
abbrev seamB:Set SpinRiemannSphere:=P.B.circle P.j
abbrev leftPart:Set Y:=spinSphericalPiece P.A P.c
abbrev rightPart:Set Y:=spinSphericalPiece P.B P.d
def transition:SpinSpherePartialDiffeomorphism:=P.d.symm.trans P.c

theorem seam_source:P.seamB⊆P.transition.source:=by
  intro u hu
  have du:u∈P.d.target:=P.rightTarget (P.B.circle_inside P.j hu)
  have part:P.d.symm u∈spinSphericalPort P.A P.c P.i:=by rw [←P.shared];exact mem_image_of_mem P.d.symm hu
  obtain ⟨v,cv,eq⟩:=part
  refine ⟨du,?_⟩
  change P.d.symm u∈P.c.source
  rw [←eq];exact P.c.map_target (P.leftTarget (P.A.circle_inside P.i cv))

theorem seam_image:P.transition '' P.seamB=P.seamA:=by
  ext u;constructor
  · rintro ⟨v,vb,rfl⟩
    have q:P.d.symm v∈spinSphericalPort P.A P.c P.i:=by rw [←P.shared];exact mem_image_of_mem P.d.symm vb
    obtain ⟨w,cw,eq⟩:=q
    change P.c (P.d.symm v)∈P.seamA
    rw [←eq,show P.c (P.c.symm w)=w from P.c.right_inv (P.leftTarget (P.A.circle_inside P.i cw))]
    exact cw
  · intro ua
    have q:P.c.symm u∈spinSphericalPort P.B P.d P.j:=by rw [P.shared];exact mem_image_of_mem P.c.symm ua
    obtain ⟨v,vb,eq⟩:=q
    exact ⟨v,vb,(congrArg P.c eq).trans (P.c.right_inv (P.leftTarget (P.A.circle_inside P.i ua)))⟩

theorem extend_transition:∃F:SpinSphereDiffeomorphism,∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition:=
  spin_parametrized_circle_extension (P.B.disk P.j) (P.A.disk P.i) (P.B.positive P.j) (P.A.positive P.i) (P.B.margin P.j) (P.A.margin P.i) P.transition P.seam_source P.seam_image

theorem extended_image {F:SpinSphereDiffeomorphism} (eq:∀p∈P.seamB,(F:SpinRiemannSphere→SpinRiemannSphere)=ᶠ[𝓝 p] P.transition):
    F '' P.seamB=P.seamA:=(Set.EqOn.image_eq (fun x h=>(eq x h).self_of_nhds)).trans P.seam_image

theorem left_src:P.leftPart⊆P.c.source:=by rintro _ ⟨u,h,rfl⟩;exact P.c.map_target (P.leftTarget h)
theorem right_src:P.rightPart⊆P.d.source:=by rintro _ ⟨u,h,rfl⟩;exact P.d.map_target (P.rightTarget h)

theorem image_left:P.c '' P.leftPart=P.A.core:=by
  ext u;constructor
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
    rw [show P.c (P.c.symm x)=x from P.c.right_inv (P.leftTarget h)];exact h
  · intro h;exact ⟨P.c.symm u,mem_image_of_mem P.c.symm h,P.c.right_inv (P.leftTarget h)⟩

theorem image_right:P.d '' P.rightPart=P.B.core:=by
  ext u;constructor
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
    rw [show P.d (P.d.symm x)=x from P.d.right_inv (P.rightTarget h)];exact h
  · intro h;exact ⟨P.d.symm u,mem_image_of_mem P.d.symm h,P.d.right_inv (P.rightTarget h)⟩

end SpinTwoSphericalPieces

namespace SpinSphericalCutAssembly
variable {V:Type} {H:V→Type} (A:SpinSphericalCutAssembly Y V H)

def solePairedPieces (p:(v:V)×H v) (single:∀i:H p.1,(A.pairing ⟨p.1,i⟩).1=(A.pairing p).1→i=p.2):
    SpinTwoSphericalPieces Y (H p.1) (H (A.pairing p).1) where
  A:=A.block p.1
  B:=A.block (A.pairing p).1
  c:=A.chart p.1
  d:=A.chart (A.pairing p).1
  i:=p.2
  j:=(A.pairing p).2
  leftTarget:=A.target _
  rightTarget:=A.target _
  shared:=(A.circles p).symm
  onlySeam:=by
    intro y h
    obtain ⟨i,iw,hit⟩:=A.overlap _ _ (A.distinct p).symm y h.1 h.2
    exact single i iw ▸ hit

end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoSphericalPieces.extend_transition
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.solePairedPieces
