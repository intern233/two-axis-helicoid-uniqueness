import TwoAxisHelicoid.PaperIfTheTrueFarSingleSheetSpiralsAtANonprincipalHeightPhaseHaveTheirActualQuarterPowerBoundsThenEveryNonprincipalWholeSuperlevelComponentOfTheOriginalSurfaceMeetsOneFixedPhysicalProjectionCylinder
import TwoAxisHelicoid.PaperEachActualFarSecondarySuperlevelHasACommonFourthRootBoundForItsContinuousTruePhysicalHeightAndEveryOneOfItsGenuineLogarithmicCoordinateDerivativesOnTheSameMinimalGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex
open scoped RealInnerProductSpace

/-- Every actual secondary superlevel component of the unmarked original
surface, including non-properly-parametrized pieces, meets one fixed
physical cylinder. No conformal filling, axial line, meromorphic height
or conjectural end input is used. -/
theorem at_each_height_of_every_unmarked_original_minimal_punctured_torus_every_nonprincipal_whole_superlevel_component_meets_one_fixed_physical_projection_cylinder
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H(q:s.carrier):=inner ℝ (X q) m
    let V:={q:s.carrier|c<H q}
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖P q‖ → c<H q → q∉connectedComponentIn V o → |H q|<ε*‖P q‖) ∧
    ∃R>0,∀p:s.carrier,c<H p → p∉connectedComponentIn V o → ∃q∈connectedComponentIn V p,‖P q‖≤R:=by
  intro X P H V
  obtain ⟨o,above,thin,L,Lp,all⟩:=on_all_actual_far_secondary_original_superlevel_pieces_the_single_continuous_true_normalized_height_and_its_complete_logarithmic_differential_satisfy_one_uniform_exponential_quarter_rate_on_the_whole_true_graph s normal mu fixed c
  refine ⟨o,above,thin,true_quarter_power_height_and_radial_slope_growth_on_the_actual_far_projected_pieces_of_one_height_phase_force_each_whole_nonprincipal_superlevel_component_to_meet_a_common_finite_physical_cylinder s mu c o thin ?_⟩
  obtain ⟨r,rp,go⟩:=all (1/2) (by norm_num)
  refine ⟨r,rp,?_⟩
  intro T tr p up large secondary C f
  obtain ⟨_,emb,cuts,u,_,measure,_,_,_,graph,_,size⟩:=go T tr p up large secondary
  refine ⟨emb,cuts,u,measure,graph,L,Lp.le,?_⟩
  intro z zin
  exact ⟨(size z zin).1,by simpa only [norm_one,mul_one] using (size z zin).2 1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_height_of_every_unmarked_original_minimal_punctured_torus_every_nonprincipal_whole_superlevel_component_meets_one_fixed_physical_projection_cylinder
