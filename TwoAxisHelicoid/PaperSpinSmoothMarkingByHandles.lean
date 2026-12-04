import TwoAxisHelicoid.PaperSpinPhysicalHandleCompatibility
import TwoAxisHelicoid.PaperSpinFiniteStarDiffeomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
open Set Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
variable [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] [T2Space Y] [T2Space Z] [CompactSpace Y] [Finite H]

theorem smooth_marking (P:SpinSphereHandlePresentation Y H) (Q:SpinSphereHandlePresentation Z H):Nonempty (Y≃ₘ^∞⟮Rp,Rp⟯Z):=by
  classical
  obtain ⟨F,matchF⟩:=spin_match_spherical_blocks P.center Q.center
  choose K mark germs using P.full_arm_endpoint Q F matchF
  have closed {I:Type} (B:SpinHoledSphere I) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (ct:B.core⊆c.target):IsClosed (spinSphericalPiece B c):=
    (B.core_closed.isCompact.image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono ct)).isClosed
  exact spin_mark_finite_star (spinSphericalPiece P.center P.map) (fun h=>spinSphericalPiece (P.arm h) (P.armMap h))
    (spinSphericalPiece Q.center Q.map) (fun h=>spinSphericalPiece (Q.arm h) (Q.armMap h))
    (spinPhysicalMarkedBlock P.map Q.map F) (fun h=>spinPhysicalMarkedBlock (P.armMap h) (Q.armMap h) (K h))
    (closed _ _ P.centerTarget) (fun h=>closed _ _ (P.armTarget h))
    (matchF.physical_source _ _ P.centerTarget Q.centerTarget) (fun h=>(mark h).physical_source _ _ (P.armTarget h) (Q.armTarget h))
    P.cover Q.cover (matchF.physical_image _ _ P.centerTarget) (fun h=>(mark h).physical_image _ _ (P.armTarget h))
    P.armsDisjoint Q.armsDisjoint (fun h=>P.physical_arm_compatible Q F matchF h (K h) (germs h))
    (P.center_maps_intersection Q F matchF)
end TwoAxisHelicoid.Paper.SpinSphereHandlePresentation
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.smooth_marking
