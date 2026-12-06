import TwoAxisHelicoid.PaperOnEveryOriginalUnmarkedMinimalPuncturedTorusTheMeromorphicGaussLogarithmInAnActualVerticalHeightPoleChartSuppliesTheLiteralPrescribedFillingRotatedFormsAndPositionalHelicoid
import TwoAxisHelicoid.PaperOnAnyGenuinelyFilledUnmarkedOriginalMinimalPuncturedTorusMereMeromorphicityOfTheActualVerticalHeightDifferentialForcesTheActualGaussLogarithmicDoublePole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

/-- Construction-Theorem 2.9(2)–(4) in the normal and induced complex
structure prescribed on the original unmarked surface. -/
theorem paper_construction_2_9_parts_2_3_4
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    PrescribedGenusOneFillingWithRotatedPaperForms s M N S ∧
      ∃H:Set E3,IsHelicoid H ∧ DistTendsToZero M H:=by
  apply the_actual_local_meromorphic_gauss_differential_implication_yields_construction_2_9_parts_2_3_4_on_every_unmarked_surface_in_its_prescribed_complex_structure s hs normal hS
  intro P raw ν field T atlas D compatible Z height
  exact (on_every_actual_filled_unmarked_surface_meromorphicity_of_the_vertical_height_differential_alone_forces_the_actual_gauss_logarithmic_double_pole
    raw field atlas D compatible height).1

/-- In the same genus-one filling and proper spatial rotation, both
literal end forms have second-order poles and the specified principal parts. -/
theorem paper_construction_2_9_part_3
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    PrescribedGenusOneFillingWithRotatedPaperForms s M N S:=
  (paper_construction_2_9_parts_2_3_4 s hs normal hS).1

/-- Construction-Theorem 2.9(4) for each original embedded minimal
punctured torus, with its geometric normal and complex atlas obtained internally. -/
theorem paper_construction_2_9_part_4 : BernsteinBreinerAsymptoticHelicoid:=by
  intro M raw
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal raw
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨s,hs⟩:=raw
  exact (paper_construction_2_9_parts_2_3_4 s hs normal hS).2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_parts_2_3_4
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_3
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_4
