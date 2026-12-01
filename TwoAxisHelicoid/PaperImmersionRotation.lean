import TwoAxisHelicoid.PaperImmersionComplexStructure
import TwoAxisHelicoid.PaperProperRotation

/-! A proper Euclidean rotation preserves the actual induced complex
structure of an immersion, with its transported normal field. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
open scoped ContDiff Manifold RealInnerProductSpace

theorem immersionComplexStructure_rotation {Y : Type*} [TopologicalSpace Y]
    {F N : Y → E3} {S : ChartedSpace ℂ Y} (hS : IsImmersionComplexStructure F N S)
    (R : E3 ≃ₗᵢ[ℝ] E3) (hR : paperRotationDeterminant R=1) :
    IsImmersionComplexStructure (R ∘ F) (R ∘ N) S := by
  refine ⟨hS.1,?_⟩
  intro φ hφ w hw
  obtain ⟨D,hD,h1,horth,hlen,c,hc,hor⟩ := hS.2 φ hφ w hw
  refine ⟨R.toContinuousLinearEquiv.toContinuousLinearMap.comp D,
    R.toContinuousLinearEquiv.hasFDerivAt.comp w hD,?_,?_,?_,c,hc,?_⟩
  · change R (D 1)≠0
    intro hz
    apply h1
    apply R.injective
    simpa only [map_zero] using hz
  · change ⟪R (D 1),R (D I)⟫=0
    rw [R.inner_map_map,horth]
  · change ‖R (D 1)‖=‖R (D I)‖
    rw [R.norm_map,R.norm_map,hlen]
  · change cross3 (R (D 1)) (R (D I))=c • R (N (φ.symm w))
    rw [paperProperRotation_cross R hR,hor,map_smul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersionComplexStructure_rotation
