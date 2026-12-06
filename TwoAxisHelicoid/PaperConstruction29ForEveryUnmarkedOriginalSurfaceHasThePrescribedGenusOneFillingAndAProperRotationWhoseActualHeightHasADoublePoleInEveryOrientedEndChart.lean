import TwoAxisHelicoid.PaperEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusHasTheLiteralPrescribedGenusOneHolomorphicFillingAndItsActualFixedHeightHasGenericallyFinitePlaneSections
import TwoAxisHelicoid.PaperFiniteGlobalPlaneComponentCountsAtGenericHighLevelsOfAnyFixedDirectionForceItsActualHeightDifferentialToHaveExactlyADoublePoleInEveryGenuineUnmarkedEndChart
import TwoAxisHelicoid.PaperSparsePhysicalSlabsSelectAProperRotationWithAnActualRotatedHeightDoublePole
import TwoAxisHelicoid.PaperEveryProperSpatialRotationPullsTheLiteralWeierstrassEndFormsBackToTheMeasuredOriginalParameterCoefficients
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The rotation is selected once from the original surface. For every
genuine end chart in its prescribed normal-induced complex structure the
actual pullback of the rotated height form has an exact double pole. -/
theorem paper_construction_2_9_part_3_height_double_pole
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∃R:E3≃ₗᵢ[ℝ]E3,paperRotationDeterminant R=1 ∧
      ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
        MeromorphicAt (rotatedMaterialHeightCoefficient N R E.coord) 0 ∧
        meromorphicOrderAt (rotatedMaterialHeightCoefficient N R E.coord) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  obtain ⟨_,m,mu,_,counts⟩:=every_original_unmarked_embedded_minimal_punctured_torus_has_a_genus_one_holomorphic_filling_in_its_prescribed_complex_structure_and_an_actual_fixed_height_with_finitely_many_global_components_on_all_generic_high_levels s hs normal hS
  obtain ⟨R,proper,align⟩:=paper_proper_rotation_with_prescribed_physical_height_axis m mu
  have nz:m≠0:=by intro z;rw [z,norm_zero] at mu;exact zero_ne_one mu
  refine ⟨R,proper,?_⟩
  intro E he
  have eq:rotatedMaterialHeightCoefficient N R E.coord=paperChartDirectionalHeight N E.coord m:=by
    funext z
    let F:=fun w:ℂ=>(E.coord.symm w:E3)
    change paperHeightDifferentialAmbient (R (N (F z))) (fderiv ℝ (R ∘ F) z 1)=_
    rw [R.comp_fderiv,ContinuousLinearMap.comp_apply]
    exact (paperDirectionalHodgeForm_rotation R proper _ _).trans (by rw [align];rfl)
  rw [eq]
  exact finite_global_physical_plane_component_counts_at_every_generic_high_level_of_one_direction_force_the_actual_directional_height_differential_to_have_a_double_pole_in_every_genuine_oriented_puncture_chart ⟨s,hs⟩ normal hS m nz counts E he
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_3_height_double_pole
