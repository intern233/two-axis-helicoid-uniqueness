import TwoAxisHelicoid.DiskMobiusDistance
import TwoAxisHelicoid.Vendor.Schoenflies.Curve
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace TwoAxisHelicoid
open Complex Set Topology

/-- An actual open disk patch has a global plane parametrization.
Only a topological disk homeomorphism is used; no conformal structure
or graphical immersion is supplied by this parametrization. -/
theorem open_disk_plane_parameter {M : Type*} [TopologicalSpace M]
    {V : Set M} (openV : IsOpen V) (disk : V ≃ₜ complexUnitDisk) :
    ∃ χ : Schoenflies.Plane → M, IsOpenEmbedding χ ∧ range χ=V := by
  let h : Schoenflies.Plane ≃ₜ V :=
    ((Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans
      (Homeomorph.unitBall : ℂ ≃ₜ complexUnitDisk)).trans disk.symm
  let χ := fun q : Schoenflies.Plane => (h q).1
  refine ⟨χ,openV.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding,?_⟩
  ext q
  constructor
  · rintro ⟨w,rfl⟩
    exact (h w).2
  · intro hq
    refine ⟨h.symm ⟨q,hq⟩,?_⟩
    exact congrArg Subtype.val (h.apply_symm_apply ⟨q,hq⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.open_disk_plane_parameter
