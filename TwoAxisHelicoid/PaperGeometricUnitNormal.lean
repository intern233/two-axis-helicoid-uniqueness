import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.PaperStandardPosition

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An actual geometric unit normal of a standard-position surface has
an induced complex atlas. One existing induced orientation is obtained
from the proved standard classification, then the normal's global sign
selects that atlas or its conjugate. This is the acyclic proof order
already used for the full normal-form existence theorem. -/
theorem standard_geometric_unit_normal_has_induced_atlas {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    (normal:IsGeometricUnitNormalField M N) :
    ∃ S:ChartedSpace ℂ M,IsComplexStructureOf M N S := by
  obtain ⟨κ,hκ,eq⟩:=standard_eq_scaled_model standard
  have marking:HasComplexMarking M:=eq.symm ▸ complexMarking_of_modelMarking (model_marking κ hκ)
  obtain ⟨N₀,S,continuous,unit,hS,_⟩:=marking
  rcases geometric_unit_normal_global_sign standard.1.1 hS continuous unit normal with pos|neg
  · exact ⟨S,isComplexStructureOf_congr_normal hS pos⟩
  · exact ⟨paperConjugateAtlas S,isComplexStructureOf_congr_normal (isComplexStructureOf_opposite hS) neg⟩

end TwoAxisHelicoid.Paper
