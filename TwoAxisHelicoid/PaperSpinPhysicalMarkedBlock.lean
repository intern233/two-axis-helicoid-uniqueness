import TwoAxisHelicoid.PaperSpinMatchAllSphereHoles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z I:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

def spinPhysicalMarkedBlock (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (d:PartialDiffeomorph Rp Rp Z SpinRiemannSphere ∞)
    (F:SpinSphereDiffeomorphism):PartialDiffeomorph Rp Rp Y Z ∞:=c.trans (F.toPartialDiffeomorph.trans d.symm)

namespace SpinBlockMatching
variable {A B:SpinHoledSphere I} {F:SpinSphereDiffeomorphism} (M:SpinBlockMatching A B F)
variable (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (d:PartialDiffeomorph Rp Rp Z SpinRiemannSphere ∞)
variable (ct:A.core⊆c.target) (dt:B.core⊆d.target)
include M ct dt in
theorem physical_source:spinSphericalPiece A c⊆(spinPhysicalMarkedBlock c d F).source:=by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨c.map_target (ct hp),mem_univ _,?_⟩
  change F (c (c.symm p))∈d.target
  rw [show c (c.symm p)=p from c.right_inv (ct hp)]
  exact dt (M.core ▸ mem_image_of_mem F hp)

include ct in
theorem physical_image_of_subset {S T:Set SpinRiemannSphere} (ss:S⊆A.core) (matchSet:F '' S=T):
    spinPhysicalMarkedBlock c d F '' (c.symm '' S)=d.symm '' T:=by
  rw [←matchSet,image_image,image_image]
  apply Set.EqOn.image_eq
  intro p hp
  exact congrArg (fun v=>d.symm (F v)) (c.right_inv (ct (ss hp)))

include M ct in
theorem physical_image:spinPhysicalMarkedBlock c d F '' spinSphericalPiece A c=spinSphericalPiece B d:=
  physical_image_of_subset c d ct Subset.rfl M.core

include M ct in
theorem physical_port (i:I):spinPhysicalMarkedBlock c d F '' spinSphericalPort A c i=spinSphericalPort B d i:=
  physical_image_of_subset c d ct (A.circle_inside i) (M.circles i)
end SpinBlockMatching
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinBlockMatching.physical_image
#print axioms TwoAxisHelicoid.Paper.SpinBlockMatching.physical_port
