import TwoAxisHelicoid.ClosedDiskInteriorProper
import TwoAxisHelicoid.ProperLocalCover
import TwoAxisHelicoid.SimplyConnectedCovering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Topology Function

/-- Interior full rank and boundary preservation turn a genuine
closed-disk map into a homeomorphism between the open disks. The
global conclusion follows from actual properness and covering lifting. -/
theorem regular_closed_disk_interior_homeomorph {F : ℂ → ℂ}
    (continuousF : ContinuousOn F (closedBall 0 1))
    (maps : MapsTo F (ball (0:ℂ) 1) (ball 0 1))
    (boundary : ∀ z∈sphere (0:ℂ) 1,‖F z‖=1)
    (smooth : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 F z)
    (rank : ∀ z∈ball (0:ℂ) 1,Injective (fderiv ℝ F z)) :
    ∃ e : ball (0:ℂ) 1 ≃ₜ ball (0:ℂ) 1,∀ z,(e z).1=F z := by
  let B := ball (0:ℂ) 1
  let _ : ContractibleSpace B := (convex_ball (0:ℂ) 1).contractibleSpace
    (nonempty_ball.mpr zero_lt_one)
  let _ : LocallyPathConnectedSpace B := isOpen_ball.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let f : B → B := fun z => ⟨F z,maps z.property⟩
  have proper : IsProperMap f := closed_disk_interior_map_proper continuousF maps boundary
  have localF : IsLocalHomeomorphOn F B := by
    intro z hz
    have bijective : Bijective (fderiv ℝ F z) :=
      ⟨rank z hz,LinearMap.injective_iff_surjective.mp (rank z hz)⟩
    let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap bijective).toContinuousLinearEquiv
    have derivative : HasFDerivAt F (A : ℂ →L[ℝ] ℂ) z :=
      ((smooth z hz).differentiableAt (by norm_num)).hasFDerivAt
    refine ⟨(smooth z hz).toOpenPartialHomeomorph F derivative (by norm_num),
      (smooth z hz).mem_toOpenPartialHomeomorph_source derivative (by norm_num),?_⟩
    rfl
  have localComposite : IsLocalHomeomorph (F ∘ (Subtype.val : B → ℂ)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (localF.comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => z.property))
  have through : IsLocalHomeomorph ((Subtype.val : B → ℂ) ∘ f) := localComposite
  have localf : IsLocalHomeomorph f := through.of_comp
    isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph proper.continuous
  have bijective := connected_covering_simply_connected_bijective
    (proper_local_homeomorph_isCoveringMap proper localf) (⟨0,mem_ball_self zero_lt_one⟩ : B)
  let e : B ≃ₜ B := (localf.isOpenEmbedding_of_injective bijective.1).isEmbedding
    |>.toHomeomorphOfSurjective bijective.2
  exact ⟨e,fun _ => rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_closed_disk_interior_homeomorph
