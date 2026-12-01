import TwoAxisHelicoid.ProperPreimageRestriction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Topology

/-- A continuous closed-disk map which sends the boundary to the boundary
and the interior to the interior induces an actual proper interior map.
No injectivity of the boundary parametrization is required. -/
theorem closed_disk_interior_map_proper {F : ℂ → ℂ}
    (continuousF : ContinuousOn F (closedBall 0 1))
    (maps : MapsTo F (ball (0:ℂ) 1) (ball 0 1))
    (boundary : ∀ z∈sphere (0:ℂ) 1,‖F z‖=1) :
    IsProperMap (fun z : ball (0:ℂ) 1 => (⟨F z,maps z.property⟩ : ball (0:ℂ) 1)) := by
  let K := closedBall (0:ℂ) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let G : K → ℂ := fun z => F z
  let E := G ⁻¹' ball (0:ℂ) 1
  have continuousG : Continuous G := continuousF.domRestrict
  have inside (z : E) : z.1.1∈ball (0:ℂ) 1 := by
    have bound : ‖z.1.1‖≤1 := mem_closedBall_zero_iff.mp z.1.property
    have image : ‖F z.1.1‖<1 := mem_ball_zero_iff.mp z.property
    apply mem_ball_zero_iff.mpr
    by_contra failure
    have contact : ‖z.1.1‖=1 := le_antisymm bound (le_of_not_gt failure)
    have contradiction := boundary z.1.1 (mem_sphere_zero_iff_norm.mpr contact)
    linarith
  let e : ball (0:ℂ) 1 ≃ₜ E :=
    { toFun := fun z => ⟨⟨z.1,ball_subset_closedBall z.property⟩,maps z.property⟩
      invFun := fun z => ⟨z.1.1,inside z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have proper := proper_map_restrict_preimage continuousG.isProperMap (ball (0:ℂ) 1)
  exact proper.comp e.isProperMap

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.closed_disk_interior_map_proper
