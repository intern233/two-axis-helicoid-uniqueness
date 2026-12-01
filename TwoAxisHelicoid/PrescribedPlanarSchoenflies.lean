import TwoAxisHelicoid.ProvedPlanarSchoenflies

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Topology

/-- The actual ambient plane homeomorphism respects any prescribed
parametrization of two embedded circles. -/
theorem planar_schoenflies_between_parametrizations
    (g h : sphere (0 : ℂ) 1 → ℂ) (eg : IsEmbedding g) (eh : IsEmbedding h) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z, F (g z)=h z := by
  let e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let G := e ∘ g
  let H := e ∘ h
  have embeddedG : IsEmbedding G := e.isEmbedding.comp eg
  have embeddedH : IsEmbedding H := e.isEmbedding.comp eh
  let between : range G ≃ₜ range H := embeddedG.toHomeomorph.symm.trans embeddedH.toHomeomorph
  obtain ⟨F,extension⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (circle_embedding_is_jordan embeddedG) (circle_embedding_is_jordan embeddedH) between
  have value (z : sphere (0 : ℂ) 1) : F (G z)=H z := by
    have equal := extension (embeddedG.toHomeomorph z)
    simpa only [between,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe] using equal
  refine ⟨e.trans (F.trans e.symm),?_⟩
  intro z
  change e.symm (F (G z))=h z
  rw [value]
  exact e.symm_apply_apply _

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.planar_schoenflies_between_parametrizations
