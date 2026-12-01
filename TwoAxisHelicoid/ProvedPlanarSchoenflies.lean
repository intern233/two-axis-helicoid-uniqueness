import TwoAxisHelicoid.Vendor.Schoenflies.JordanSchoenflies
import TwoAxisHelicoid.ComplexCircleTraversal
import TwoAxisHelicoid.JordanPatchDisk

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped Topology

/-- A circle embedding supplies the interval-loop definition used by
the independently proved Jordan--Schönflies development. -/
theorem circle_embedding_is_jordan {g : sphere (0:ℂ) 1 → Schoenflies.Plane}
    (embedding : IsEmbedding g) : Schoenflies.IsJordanCurve (range g) := by
  let f := g ∘ complexCircleTraversal
  refine ⟨f,⟨(embedding.continuous.comp complexCircleTraversal_continuous).continuousOn,
    congrArg g complexCircleTraversal_closes,?_⟩,?_⟩
  · intro s hs t ht equal
    exact complexCircleTraversal_injOn hs ht (embedding.injective equal)
  · ext z
    constructor
    · rintro ⟨t,_,rfl⟩
      exact mem_range_self _
    · rintro ⟨u,rfl⟩
      obtain ⟨t,ht,equal⟩ := complexCircleTraversal_covers u
      exact ⟨t,ht,congrArg g equal⟩

/-- Planar Schönflies for the exact complex-plane interface already
used by the physical end-disk reduction. No topological theorem remains
as a parameter of this declaration. -/
theorem proved_planar_schoenflies : PlanarSchoenfliesTheorem := by
  intro γ embedding
  let e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let g : sphere (0:ℂ) 1 → Schoenflies.Plane := e ∘ γ
  let h : sphere (0:ℂ) 1 → Schoenflies.Plane := e ∘ Subtype.val
  have eg : IsEmbedding g := e.isEmbedding.comp embedding
  have eh : IsEmbedding h := e.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let between : range g ≃ₜ range h := eg.toHomeomorph.symm.trans eh.toHomeomorph
  obtain ⟨F,extension⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (circle_embedding_is_jordan eg) (circle_embedding_is_jordan eh) between
  have value (z : sphere (0:ℂ) 1) : F (g z)=h z := by
    have eq := extension (eg.toHomeomorph z)
    simpa only [between,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe] using eq
  let H := e.trans (F.trans e.symm)
  have corrected (z : sphere (0:ℂ) 1) : H (γ z)=(z:ℂ) := by
    change e.symm (F (g z))=(z:ℂ)
    rw [value]
    exact e.symm_apply_apply _
  refine ⟨H,?_⟩
  ext z
  constructor
  · rintro ⟨w,⟨u,rfl⟩,rfl⟩
    rw [corrected]
    exact u.property
  · intro hz
    let u : sphere (0:ℂ) 1 := ⟨z,hz⟩
    exact ⟨γ u,mem_range_self u,corrected u⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.proved_planar_schoenflies
