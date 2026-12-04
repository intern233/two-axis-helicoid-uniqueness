import TwoAxisHelicoid.PaperSpinSphereHandlePresentation
import TwoAxisHelicoid.PaperSpinTwoPointChartChain
import TwoAxisHelicoid.PaperSpinFiniteDiskRemovalConnected
import TwoAxisHelicoid.PaperSpinSphericalAssemblyTree

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem spinPiece_inside {J:Type} (B:SpinHoledSphere J) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (ct:B.core⊆c.target):spinSphericalPiece B c⊆c.source:=by
  rintro _ ⟨p,m,rfl⟩;exact c.map_target (ct m)
theorem spinPiece_preconnected {J:Type} [Finite J] (B:SpinHoledSphere J) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞)
    (ct:B.core⊆c.target):IsPreconnected (spinSphericalPiece B c):=
  B.core_preconnected.image _ (c.symm.toOpenPartialHomeomorph.continuousOn.mono ct)

namespace SpinSphereHandlePresentation
variable (A:SpinSphereHandlePresentation Y H)
theorem center_read_on_arm (h:H) (b:Bool) {x:SpinRiemannSphere} (m:x∈(A.arm h).circle b):
    (A.armMap h).symm x∈spinSphericalPiece A.center A.map ∧ A.map ((A.armMap h).symm x)∈A.center.circle (h,b):=by
  have hit:(A.armMap h).symm x∈spinSphericalPort (A.arm h) (A.armMap h) b:=mem_image_of_mem _ m
  obtain ⟨t,tb,eq⟩:(A.armMap h).symm x∈spinSphericalPort A.center A.map (h,b):=(A.rims h b).symm ▸ hit
  exact ⟨⟨t,A.center.circle_inside (h,b) tb,eq⟩,eq ▸ (A.map.right_inv (A.centerTarget (A.center.circle_inside (h,b) tb))).symm ▸ tb⟩

theorem arm_read_on_center (h:H) (b:Bool) {s:SpinRiemannSphere} (m:s∈A.center.circle (h,b)):
    A.map.symm s∈spinSphericalPiece (A.arm h) (A.armMap h):=by
  have hit:A.map.symm s∈spinSphericalPort A.center A.map (h,b):=mem_image_of_mem _ m
  have hit':A.map.symm s∈spinSphericalPort (A.arm h) (A.armMap h) b:=A.rims h b ▸ hit
  exact image_mono ((A.arm h).circle_inside b) hit'

variable (B:SpinSphereHandlePresentation Z H) (F:SpinRiemannSphere ≃ₘ^∞⟮Rp,Rp⟯ SpinRiemannSphere)
def armComparison (h:H):PartialDiffeomorph Rp Rp SpinRiemannSphere SpinRiemannSphere ∞:=
  (A.armMap h).symm.trans (A.map.trans (F.toPartialDiffeomorph.trans (B.map.symm.trans (B.armMap h))))

theorem armComparison_sign [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] [Finite H]
    (h:H) (circle:∀b:Bool,F '' A.center.circle (h,b)=B.center.circle (h,b)):
    ∃x∈(A.arm h).circle false,∃y∈(A.arm h).circle true,
      0<spinPartialJac (A.armComparison B F h) x*spinPartialJac (A.armComparison B F h) y:=by
  obtain ⟨x,xc⟩:=(A.arm h).circle_nonempty false
  obtain ⟨y,yc⟩:=(A.arm h).circle_nonempty true
  obtain ⟨xk,xd⟩:=A.center_read_on_arm h false xc
  obtain ⟨yk,yd⟩:=A.center_read_on_arm h true yc
  have wrap {b:Bool} {w:SpinRiemannSphere} (m:w∈A.center.circle (h,b)): F w∈B.center.circle (h,b):=
    circle b ▸ mem_image_of_mem F m
  have fx:=wrap xd
  have fy:=wrap yd
  have s1:=spinChartSignsInSet (c:=(A.armMap h).symm) (A.arm h).core_preconnected (A.armTarget h) ((A.arm h).circle_inside _ xc) ((A.arm h).circle_inside _ yc)
  have s2:=spinChartSignsInSet (c:=A.map) (spinPiece_preconnected _ _ A.centerTarget) (spinPiece_inside _ _ A.centerTarget) xk yk
  have s3:=spinChartSignsInSet (c:=F.toPartialDiffeomorph) (isPreconnected_univ (α:=SpinRiemannSphere)) (by intro a _;trivial)
    (mem_univ (A.map ((A.armMap h).symm x))) (mem_univ (A.map ((A.armMap h).symm y)))
  have s4:=spinChartSignsInSet (c:=B.map.symm) B.center.core_preconnected B.centerTarget (B.center.circle_inside _ fx) (B.center.circle_inside _ fy)
  have s5:=spinChartSignsInSet (c:=B.armMap h) (spinPiece_preconnected _ _ (B.armTarget h)) (spinPiece_inside _ _ (B.armTarget h)) (B.arm_read_on_center h false fx) (B.arm_read_on_center h true fy)
  exact ⟨x,xc,y,yc,(s1.comp (s2.comp (s3.comp (s4.comp s5)))).product⟩
end SpinSphereHandlePresentation
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphereHandlePresentation.armComparison_sign
