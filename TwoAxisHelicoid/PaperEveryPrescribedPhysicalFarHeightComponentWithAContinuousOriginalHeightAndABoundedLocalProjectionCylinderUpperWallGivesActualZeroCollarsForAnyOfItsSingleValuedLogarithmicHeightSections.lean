import TwoAxisHelicoid.PaperOnEverySingleSheetFarComponentOfANonprincipalOriginalHeightSuperlevelEveryCutStrictlyAboveItsFloorVanishesInANeighborhoodOfEachMissingPhysicalOrLogarithmicProjectionPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- This version takes the actual chosen material component, so that its
chart, its zero collar and its angular estimate refer to the same sheet. -/
theorem on_every_prescribed_far_component_of_an_actual_original_height_superlevel_every_single_valued_section_in_the_true_logarithmic_projection_has_a_zero_collar_at_its_missing_fibers
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(c T d:ℝ)(cd:c<d):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H:=fun q:s.carrier=>inner ℝ (X q) m
    ∀p:s.carrier,c<H p → T<‖P p‖ →
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖P q‖} p
    (∀z:ℂ,T<‖z‖ → ∃B:ℝ,∀q∈C,dist (P q) z<1 → H q≤B) →
    let Ω:=exp ⁻¹' (P '' C)
    ∀h:ℂ→ℝ,(∀z:ℂ,∀q∈C,P q=exp z → h z=H q) →
    ∀z:ℂ,T<‖exp z‖ → z∉Ω → ∀ᶠ w in 𝓝 z,w∈Ω → h w≤d:=by
  intro X P H p above far C caps Ω h data z remote absent
  let V:Set ℂ:={w:ℂ|T<‖w‖}
  let L:Set s.carrier:={q:s.carrier|P q∈V ∧ c<H q}
  have same:C=connectedComponentIn L p:=congrArg (fun W=>connectedComponentIn W p) (Set.ext fun q=>and_comm)
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have pc:Continuous P:=(concentrationPlaneProjection mu).continuous.comp emb.continuous
  have wall:=above_a_raised_height_floor_a_true_original_component_has_no_projected_accumulation_at_any_missing_interior_point_of_its_projection P H pc (on_any_original_material_in_a_unit_plane_frame_the_joint_physical_horizontal_projection_and_true_height_form_a_proper_map s mu) (U:=V) c d cd p ⟨far,above⟩
  have cap(w:ℂ)(wV:w∈V):∃R>0,∃B:ℝ,∀q∈connectedComponentIn L p,P q∈ball w R → H q≤B:=by
    obtain ⟨B,fit⟩:=caps w wV
    exact ⟨1,zero_lt_one,B,same ▸ fit⟩
  have miss:exp z∉P '' connectedComponentIn L p:=same ▸ absent
  filter_upwards [continuous_exp.continuousAt.eventually (wall cap (exp z) remote miss)] with w away withinΩ
  obtain ⟨q,qC,eq⟩:=withinΩ
  exact (data w q qC eq).symm ▸ away q (same ▸ qC) eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_prescribed_far_component_of_an_actual_original_height_superlevel_every_single_valued_section_in_the_true_logarithmic_projection_has_a_zero_collar_at_its_missing_fibers
