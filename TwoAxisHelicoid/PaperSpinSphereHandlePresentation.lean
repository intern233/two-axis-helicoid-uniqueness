import TwoAxisHelicoid.PaperSpinSphericalCutAssembly

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
structure SpinSphereHandlePresentation (Y H:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  center:SpinHoledSphere (H×Bool)
  map:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  centerTarget:center.core⊆map.target
  arm:H→SpinHoledSphere Bool
  armMap:H→PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  armTarget:∀h,(arm h).core⊆(armMap h).target
  rims:∀h b,spinSphericalPort center map (h,b)=spinSphericalPort (arm h) (armMap h) b
  cover:∀y:Y,y∈spinSphericalPiece center map ∨ ∃h,y∈spinSphericalPiece (arm h) (armMap h)
  armsDisjoint:∀h k,h≠k→Disjoint (spinSphericalPiece (arm h) (armMap h)) (spinSphericalPiece (arm k) (armMap k))
  intersection:∀h,spinSphericalPiece center map∩spinSphericalPiece (arm h) (armMap h)=
    spinSphericalPort center map (h,false) ∪ spinSphericalPort center map (h,true)
end TwoAxisHelicoid.Paper
